import GMIR.MemoryModel

/-!
Complete programs with sequential memory, and their contract (Phase 2.8, A3).

A `MemoryProgram` is a `ChoiceProgram` in which an instruction can also be one `MemoryEffect`. The
registers, the choice sites, the branches and the returns keep their definitions.

**Three different things.**

* An internal memory effect is one execution of `MemoryEffect.run`. It is a part of a step and is not in an event log.
* The final observable memory is a part of the result of a normal return: `MemoryObs.mem`, restricted by the
  `ObservationPolicy` of the contract (`MemoryContract.policy`).
* An externally observable event is an entry of `NMachine.log`. This contract has none (`NMachine Empty`): each
  effect that would need one (volatile, atomic, fence, call) is outside `MemoryEffect.supported`.

So two programs can have different numbers and orders of accesses. They must agree on the result: the
registers and the observable bytes of one execution, together (`MemoryObsRefines`). A choice that a program
both stores and returns is one choice.

**Scope.** One execution context. The claim assumes that no other agent changes the memory between two
steps, and that no other agent sees an intermediate state. It is no claim about concurrent execution.
On AMDGPU the context is one active lane, and the other lanes of the wave are other agents.
-/

namespace GMIR
open Lean RegionCore

inductive MemoryInst where
  | pure (i : ChoiceInst)
  | access (e : MemoryEffect)

/-- One execution with the choice number `n`. `none` is undefined behavior. -/
def MemoryInst.run (x : World) (n : Nat) : MemoryInst → Option World
  | .pure i => (i.run x.regs n).map fun s => ⟨s, x.mem⟩
  | .access e => e.run x

/-- An access of a program has exactly the results that `sequential` permits, and no other semantics exists. -/
theorem MemoryInst.access_sequential {e : MemoryEffect} (h : e.supported = true) (x : World) (n : Nat) (r : Option World) :
    (MemoryInst.access e).run x n = r ↔ sequential.allows e x r :=
  ⟨fun g => ⟨h, g.symm⟩, fun g => g.2.symm⟩

inductive MemoryRuns : List MemoryInst → World → Option World → Prop
  | nil (x : World) : MemoryRuns [] x (some x)
  | trap {i : MemoryInst} {rest : List MemoryInst} {x : World} {n : Nat} :
      i.run x n = none → MemoryRuns (i :: rest) x none
  | cons {i : MemoryInst} {rest : List MemoryInst} {x y : World} {n : Nat} {r : Option World} :
      i.run x n = some y → MemoryRuns rest y r → MemoryRuns (i :: rest) x r

structure MemoryBlock where
  insts : List MemoryInst
  term : Jump

def MemoryInst.ok : MemoryInst → Bool
  | .pure _ => true
  | .access e => e.supported

def MemoryInst.place? : MemoryInst → Option Place
  | .pure _ => none
  | .access e => some e.place

/-- The places of all accesses of a program. -/
def accessPlaces (l : List MemoryBlock) : List Place := l.flatMap fun b => b.insts.filterMap MemoryInst.place?

/-- Each effect has a meaning, and different stores mean different bytes. -/
def memoryBlocksOK (l : List MemoryBlock) : Bool :=
  (l.all fun b => b.insts.all MemoryInst.ok) && coherent (accessPlaces l)

/-- A valid program. The entry block and each jump target exist, and each effect has a meaning. If two accesses of
    the program can name the same byte, they have the same store. So a proof can use "another store" as "no alias".

    The condition is about one program and not about the pair in a claim. If the old program has only accesses to
    space 5 and the new program only to space 0, the claim is also true in the real memory, where the two spaces name
    the same bytes: `MemoryProgram.Refines.aliased` in `FlatMemory.lean`. This depends on two properties of the contract:

    * `MemoryContract.observes` is true for each store below 16. If a contract hides store 3 or 5, for example private
      memory that is dead at the return, a pair with one of these spaces on one side and space 0 on the other side can
      be proved and still be wrong. Such a contract needs a condition on the two programs together.
    * The permissions are given for each address space (`Place.view`) and not for each store. -/
structure MemoryProgram where
  blocks : List MemoryBlock
  closed : closedTerms (blocks.map MemoryBlock.term) = true
  supported : memoryBlocksOK blocks = true

/-- Each access of a program is an effect that `sequential` covers. So no unknown effect is in a program as a pure step. -/
theorem MemoryProgram.covered (p : MemoryProgram) {b : MemoryBlock} {e : MemoryEffect} (hb : b ∈ p.blocks)
    (he : .access e ∈ b.insts) : sequential.covers e :=
  List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 p.supported).1 b hb) _ he

/-- Two accesses of a program that can name the same byte have the same store. -/
theorem MemoryProgram.separate (p : MemoryProgram) {b c : MemoryBlock} {e f : MemoryEffect} {m n : Nat}
    (hb : b ∈ p.blocks) (he : .access e ∈ b.insts) (hc : c ∈ p.blocks) (hf : .access f ∈ c.insts)
    (pe : e.place = .space m) (pf : f.place = .space n) (alias : spacesMayAlias m n = true) :
    e.place.store = f.place.store := by
  have mem : ∀ {b : MemoryBlock} {e : MemoryEffect}, b ∈ p.blocks → .access e ∈ b.insts → e.place ∈ accessPlaces p.blocks :=
    fun hb he => List.mem_flatMap.2 ⟨_, hb, List.mem_filterMap.2 ⟨_, he, rfl⟩⟩
  apply Classical.byContradiction
  intro differ
  have g := coherent.separate (Bool.and_eq_true_iff.1 p.supported).2 (pe ▸ mem hb he) (pf ▸ mem hc hf) (pe ▸ pf ▸ differ)
  rw [alias] at g
  contradiction

/-- A change of the instructions that adds no place keeps a program valid. -/
theorem supported_map {l l' : List MemoryBlock}
    (h : memoryBlocksOK l = true)
    (ok : ∀ b' ∈ l', ∀ i ∈ b'.insts, i.ok = false ∨ i.place? ≠ none → ∃ b ∈ l, i ∈ b.insts) :
    memoryBlocksOK l' = true := by
  rw [memoryBlocksOK, Bool.and_eq_true] at h ⊢
  constructor
  · simp only [List.all_eq_true] at h ⊢
    intro b' hb i hi
    cases e : i.ok with
    | true => rfl
    | false =>
      obtain ⟨b, hb, hi⟩ := ok b' hb i hi (.inl e)
      exact absurd (h.1 b hb i hi) (by simp [e])
  · refine coherent.sublist (fun p hp => ?_) h.2
    obtain ⟨b', hb, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, hp⟩ := List.mem_filterMap.1 hp
    obtain ⟨b, hb, hi⟩ := ok b' hb i hi (.inr (by simp [hp]))
    exact List.mem_flatMap.2 ⟨b, hb, List.mem_filterMap.2 ⟨i, hi, hp⟩⟩

structure MemoryConfig where
  pc : Nat
  world : World

/-- The result of a normal return: the observed registers and the memory of the same execution. -/
structure MemoryObs where
  seen : Obs
  mem : MemoryState

def Jump.close (j : Jump) : Option World → Step MemoryConfig MemoryObs
  | none => .undef
  | some x =>
    match j.exec x.regs with
    | .undef => .undef
    | .done o => .done ⟨o, x.mem⟩
    | .next c => .next ⟨c.pc, c.regs, x.mem⟩

/-- One step runs one block. As in `ChoiceProgram.StepTo`, the first case is for a `pc` that no execution has. -/
def MemoryProgram.StepTo (p : MemoryProgram) (c : MemoryConfig) (r : Step MemoryConfig MemoryObs) : Prop :=
  (p.blocks[c.pc]? = none ∧ r = .undef) ∨
    ∃ b m, p.blocks[c.pc]? = some b ∧ MemoryRuns b.insts c.world m ∧ r = b.term.close m

theorem MemoryRuns.total : ∀ (A : List MemoryInst) (x : World), ∃ r, MemoryRuns A x r
  | [], x => ⟨some x, .nil x⟩
  | i :: A, x => by
    cases e : i.run x 0 with
    | none => exact ⟨none, .trap e⟩
    | some y =>
      obtain ⟨r, h⟩ := MemoryRuns.total A y
      exact ⟨r, .cons e h⟩

theorem MemoryProgram.stepTo_total (p : MemoryProgram) (c : MemoryConfig) : ∃ r, p.StepTo c r := by
  cases e : p.blocks[c.pc]? with
  | none => exact ⟨.undef, Or.inl ⟨e, rfl⟩⟩
  | some b =>
    obtain ⟨m, h⟩ := MemoryRuns.total b.insts c.world
    exact ⟨b.term.close m, Or.inr ⟨b, m, e, h, rfl⟩⟩

/-- The machine has no events. The accesses are internal. -/
def MemoryProgram.machine (p : MemoryProgram) : NMachine Empty where
  State := MemoryConfig
  Obs := MemoryObs
  step := p.StepTo
  progress := p.stepTo_total
  log _ := []
  log_mono _ := List.prefix_refl _

/-! ## Contract -/

/-- One row of the stack table that both functions share. `observed` is false only for an object whose address
    stays in the function: its lifetime ends at the return, so no caller can read it. -/
structure FrameObject where
  size : Nat
  observed : Bool

/-- What the claim fixes about memory. The bytes of each address space are observed, except the bytes of the spaces in
    `hidden`. The lifetime of such a space ends at the return: the private memory (5) of an AMDGPU kernel or shader.
    Loads, permissions and undefined behavior are the same as for the other spaces. -/
structure MemoryContract where
  frames : List FrameObject
  hidden : List Nat := []

/-- The visible stores. The program does not decide it. -/
def MemoryContract.observes (C : MemoryContract) (st : Nat) : Bool :=
  if st < 16 then !C.hidden.contains st else
    match C.frames[st - 16]? with
    | some f => f.observed
    | none => true

/-- **The observation policy of the claim.** -/
def MemoryContract.policy (C : MemoryContract) : ObservationPolicy := ⟨fun st _ => C.observes st⟩

/-- The entry states of the claim. A frame object is live, has its size and is not initialized. The bytes that
    constant pointers can read are not writable while the function runs. Each other state is admissible. -/
structure MemoryContract.Entry (C : MemoryContract) (m : MemoryState) : Prop where
  live : ∀ k f, C.frames[k]? = some f → ∀ a, m.access (16 + k) a = if a < f.size then 2 else 0
  fresh : ∀ k f, C.frames[k]? = some f → ∀ a, m.bytes (16 + k) a = .poison
  constant : ∀ a, 0 < m.access 4 a → m.access 0 a ≤ 1 ∧ m.access 1 a ≤ 1

/-- Joint observation: the registers and each byte of each observed store, from one execution. -/
def MemoryObsRefines (C : MemoryContract) (a b : MemoryObs) : Prop :=
  ObsRefines a.seen b.seen ∧ C.policy.Permits a.mem b.mem

def MemoryProgram.init (z : Regs × MemoryState) : MemoryConfig := ⟨0, z.1, z.2⟩

/-- The behavioral contract of `RegionCore/Behavior.lean` with memory. -/
def MemoryProgram.Refines (C : MemoryContract) (old new : MemoryProgram) : Prop :=
  BehaviorRefines old.machine new.machine init init (fun z => C.Entry z.2) (MemoryObsRefines C)

/-- The memory model and the register premise constrain the same initial world. -/
def MemoryProgram.RefinesOn (C : MemoryContract) (old new : MemoryProgram) (A : Regs → Prop) : Prop :=
  BehaviorRefines old.machine new.machine init init (fun z => A z.1 ∧ C.Entry z.2) (MemoryObsRefines C)

theorem MemoryObsRefines.refl (C : MemoryContract) (a : MemoryObs) : MemoryObsRefines C a a :=
  ⟨.refl _, .refl _ _⟩

theorem MemoryObsRefines.trans {C : MemoryContract} {a b c : MemoryObs} (h : MemoryObsRefines C a b)
    (g : MemoryObsRefines C b c) : MemoryObsRefines C a c :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem MemoryProgram.Refines.refl (C : MemoryContract) (p : MemoryProgram) : p.Refines C p :=
  BehaviorRefines.refl p.machine init (fun z => C.Entry z.2) (MemoryObsRefines.refl C)

theorem MemoryProgram.Refines.trans {C : MemoryContract} {a b c : MemoryProgram} (h : a.Refines C b)
    (g : b.Refines C c) : a.Refines C c :=
  BehaviorRefines.trans (Ma := a.machine) (Mb := b.machine) (Mc := c.machine) (R := MemoryObsRefines C)
    (R' := MemoryObsRefines C) (Q := MemoryObsRefines C) (fun _ _ _ => MemoryObsRefines.trans) h g

/-- A policy that observes more gives a stronger claim. So a contract that treats an escaped object as observed is safe. -/
theorem MemoryProgram.Refines.observe_less {C C' : MemoryContract} {old new : MemoryProgram}
    (sizes : C.frames.map FrameObject.size = C'.frames.map FrameObject.size)
    (less : ∀ st, C'.observes st = true → C.observes st = true) (h : old.Refines C new) : old.Refines C' new := by
  have other : ∀ (k : Nat) (f : FrameObject), C.frames[k]? = some f → ∃ g : FrameObject, C'.frames[k]? = some g ∧ g.size = f.size := by
    intro k f e
    have s := congrArg (·[k]?) sizes
    simp only [List.getElem?_map, e, Option.map_some] at s
    cases g : C'.frames[k]? with
    | none => simp [g] at s
    | some x => exact ⟨x, rfl, by simpa [g] using s.symm⟩
  have entry : ∀ m, C'.Entry m → C.Entry m := by
    refine fun m hz => ⟨fun k f e a => ?_, fun k f e a => ?_, hz.constant⟩
    · obtain ⟨g, eg, sg⟩ := other k f e
      rw [← sg]; exact hz.live k g eg a
    · obtain ⟨g, eg, _⟩ := other k f e
      exact hz.fresh k g eg a
  intro z hz
  refine ⟨(h z (entry _ hz)).1, fun t ht => ?_⟩
  obtain ⟨s, hs, al⟩ := (h z (entry _ hz)).2 t ht
  refine ⟨s, hs, ?_⟩
  cases s <;> cases t <;>
    first | exact al | exact ⟨al.1, al.2.1, fun st i o => al.2.2 st i (less st o)⟩

/-! ## Report -/

def MemoryInst.json : MemoryInst → Json
  | .pure i => i.json
  | .access e => Json.mkObj [("access", e.json)]

def MemoryProgram.json (p : MemoryProgram) : Json :=
  Json.mkObj [("schema", "LeanMemoryProgram/v1"), ("blocks", toJson (p.blocks.map fun b =>
    Json.mkObj [("insts", toJson (b.insts.map MemoryInst.json)), ("term", b.term.json)]))]

/-- The rows of the stack table. The binding of the driver has the hidden spaces. -/
def MemoryContract.json (C : MemoryContract) : Json :=
  toJson (C.frames.map fun f => toJson [toJson f.size, toJson f.observed])

end GMIR
