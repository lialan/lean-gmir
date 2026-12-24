import GMIR.MemoryProgram
import GMIR.Refute

/-!
Refutation of a program pair with sequential memory (Phase 2.8, 28A09, 28A11, 28A12, 28A15, 28A16).

The evidence is one entry state, one execution of the new side, and an enumeration of all executions of the
old side. For each old execution the kernel finds a difference: a register, or one byte of the list `probes` in an
observed store. The registers and the bytes come from one execution, so two results that only separate
choices can explain are a difference.

The entry state (`entryMemory`) is a state that the contract admits:

* The spaces 0, 1 and 4 have one permission for each byte, because their pointers name the same bytes. A byte
  that is only readable is readable in each of them. A writable byte is not readable in space 4.
* Each other byte has no permission. The frame objects are as `MemoryContract.Entry` states them.

The new side must not load a poison byte (`readsDefined`). The model gives poison for a byte that is not
initialized, and LangRef gives undef there. A refutation must not depend on that difference.

A target that diverges is not covered: there is no verdict.
-/

namespace GMIR
open Lean RegionCore

/-! ## Execution -/

def memoryRun : List MemoryInst → List Nat → World → Option World
  | [], _, x => some x
  | i :: rest, ns, x =>
    match i.run x (ns.headD 0) with
    | none => none
    | some y => memoryRun rest ns.tail y

theorem memoryRuns_run (A : List MemoryInst) (ns : List Nat) (x : World) : MemoryRuns A x (memoryRun A ns x) := by
  induction A generalizing ns x with
  | nil => exact .nil x
  | cons i A ih =>
    cases e : i.run x (ns.headD 0) with
    | none => simp only [memoryRun, e]; exact .trap e
    | some y => simp only [memoryRun, e]; exact .cons e (ih _ _)

def MemoryProgram.next (p : MemoryProgram) (ns : List Nat) (c : MemoryConfig) : Step MemoryConfig MemoryObs :=
  match p.blocks[c.pc]? with
  | none => .undef
  | some b => b.term.close (memoryRun b.insts ns c.world)

theorem MemoryProgram.stepTo_next (p : MemoryProgram) (ns : List Nat) (c : MemoryConfig) : p.StepTo c (p.next ns c) := by
  cases e : p.blocks[c.pc]? with
  | none => exact Or.inl ⟨e, by simp only [MemoryProgram.next, e]⟩
  | some b => exact Or.inr ⟨b, _, e, memoryRuns_run b.insts ns c.world, by simp only [MemoryProgram.next, e]⟩

/-- One execution. The list has the choice numbers of each visited block. -/
def MemoryProgram.follow (p : MemoryProgram) : List (List Nat) → MemoryConfig → Step MemoryConfig MemoryObs
  | [], c => .next c
  | ns :: rest, c =>
    match p.next ns c with
    | .next d => MemoryProgram.follow p rest d
    | .done o => .done o
    | .undef => .undef

theorem MemoryProgram.follow_done {p : MemoryProgram} {o : MemoryObs} : ∀ {coins : List (List Nat)} {c : MemoryConfig},
    p.follow coins c = .done o → p.machine.Returns c [] o
  | [], _, h => by cases h
  | ns :: rest, c, h => by
    have st := p.stepTo_next ns c
    cases e : p.next ns c with
    | next d =>
      rw [MemoryProgram.follow, e] at h
      rw [e] at st
      exact NMachine.Returns.of_reaches ⟨1, .cons st (.refl _)⟩ (MemoryProgram.follow_done h)
    | done o' =>
      rw [MemoryProgram.follow, e] at h
      rw [e] at st
      cases h
      exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩
    | undef => rw [MemoryProgram.follow, e] at h; cases h

theorem MemoryProgram.follow_undef {p : MemoryProgram} : ∀ {coins : List (List Nat)} {c : MemoryConfig},
    p.follow coins c = .undef → p.machine.Undefined c []
  | [], _, h => by cases h
  | ns :: rest, c, h => by
    have st := p.stepTo_next ns c
    cases e : p.next ns c with
    | next d =>
      rw [MemoryProgram.follow, e] at h
      rw [e] at st
      exact NMachine.Undefined.of_reaches ⟨1, .cons st (.refl _)⟩ (MemoryProgram.follow_undef h)
    | done o' => rw [MemoryProgram.follow, e] at h; cases h
    | undef =>
      rw [e] at st
      exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩

/-! ## All executions of the old side -/

def MemoryProgram.AllDone (p : MemoryProgram) (P : MemoryObs → Prop) : Nat → MemoryConfig → Prop
  | 0, _ => False
  | n+1, c => ¬ p.StepTo c .undef ∧ (∀ o, p.StepTo c (.done o) → P o) ∧
      ∀ d, p.StepTo c (.next d) → MemoryProgram.AllDone p P n d

theorem MemoryProgram.AllDone.follow {p : MemoryProgram} {P : MemoryObs → Prop} :
    ∀ {k n : Nat} {c t : MemoryConfig}, p.AllDone P n c → p.machine.Steps k c t → ∃ m, p.AllDone P m t ∧ m + k = n
  | 0, n, c, t, h, st => by
    have e : c = t := NMachine.Steps.zero_eq st
    rw [← e]
    exact ⟨n, h, rfl⟩
  | k+1, 0, c, t, h, st => False.elim h
  | k+1, n+1, c, t, h, st => by
    obtain ⟨_, _, later⟩ := h
    obtain ⟨u, hs, rest⟩ := NMachine.Steps.succ_cases st
    obtain ⟨m, a, e⟩ := MemoryProgram.AllDone.follow (later u hs) rest
    exact ⟨m, a, by omega⟩

theorem MemoryProgram.AllDone.returns {p : MemoryProgram} {P : MemoryObs → Prop} {n : Nat} {c : MemoryConfig}
    (h : p.AllDone P n c) : ∀ s : Outcome Empty MemoryObs, p.machine.behaviors c s → ∃ o, s = .ret [] o ∧ P o
  | .ret l o, ⟨t, ⟨k, st⟩, d, e⟩ => by
    obtain ⟨m, a, _⟩ := h.follow st
    cases m with
    | zero => exact False.elim a
    | succ m =>
      obtain ⟨_, result, _⟩ := a
      exact ⟨o, congrArg (fun l => Outcome.ret l o) e.symm, result o d⟩
  | .ub l, ⟨t, ⟨k, st⟩, d, _⟩ => by
    obtain ⟨m, a, _⟩ := h.follow st
    cases m with
    | zero => exact False.elim a
    | succ m =>
      obtain ⟨safe, _⟩ := a
      exact absurd d safe
  | .div d, ⟨f, path, _⟩ => by
    have st := path.steps 0 n
    rw [path.1] at st
    obtain ⟨m, a, e⟩ := h.follow st
    have z : m = 0 := by omega
    subst z
    exact False.elim a

/-- Every result of one instruction. -/
def MemoryInst.outcomes (x : World) : MemoryInst → List (Option World)
  | .pure i => (i.outcomes x.regs).map (Option.map fun s => ⟨s, x.mem⟩)
  | .access e => [e.run x]

theorem MemoryInst.run_mem (i : MemoryInst) (x : World) (n : Nat) : i.run x n ∈ i.outcomes x := by
  cases i with
  | pure i => exact List.mem_map.2 ⟨_, i.run_mem x.regs n, rfl⟩
  | access e => exact List.mem_singleton.2 rfl

def allMemoryRuns : List MemoryInst → World → List (Option World)
  | [], x => [some x]
  | i :: rest, x => (i.outcomes x).flatMap fun r =>
    match r with
    | none => [none]
    | some y => allMemoryRuns rest y

theorem MemoryRuns.mem_all {A : List MemoryInst} {x : World} {r : Option World} (h : MemoryRuns A x r) :
    r ∈ allMemoryRuns A x := by
  induction h with
  | nil x => exact List.mem_singleton.2 rfl
  | @trap i rest x n e =>
    have m := i.run_mem x n
    rw [e] at m
    rw [allMemoryRuns]
    exact List.mem_flatMap.2 ⟨none, m, List.mem_singleton.2 rfl⟩
  | @cons i rest x y n r e _ ih =>
    have m := i.run_mem x n
    rw [e] at m
    rw [allMemoryRuns]
    exact List.mem_flatMap.2 ⟨some y, m, ih⟩

def MemoryProgram.allDoneB (p : MemoryProgram) (P : MemoryObs → Bool) : Nat → MemoryConfig → Bool
  | 0, _ => false
  | n+1, c =>
    match p.blocks[c.pc]? with
    | none => false
    | some b => (allMemoryRuns b.insts c.world).all fun m =>
      match b.term.close m with
      | .undef => false
      | .done o => P o
      | .next d => MemoryProgram.allDoneB p P n d

theorem MemoryProgram.allDoneB_sound {p : MemoryProgram} {P : MemoryObs → Bool} :
    ∀ {n : Nat} {c : MemoryConfig}, p.allDoneB P n c = true → p.AllDone (fun o => P o = true) n c
  | 0, _, h => by cases h
  | n+1, c, h => by
    cases e : p.blocks[c.pc]? with
    | none => rw [MemoryProgram.allDoneB, e] at h; cases h
    | some b =>
      rw [MemoryProgram.allDoneB, e] at h
      have all := List.all_eq_true.1 h
      have step : ∀ r, p.StepTo c r → ∃ m, m ∈ allMemoryRuns b.insts c.world ∧ b.term.close m = r := by
        rintro r (⟨g, _⟩ | ⟨b', m, g, run, z⟩)
        · rw [e] at g; cases g
        · have same : b = b' := Option.some.inj (e.symm.trans g)
          rw [← same] at run z
          exact ⟨m, run.mem_all, z.symm⟩
      refine ⟨fun st => ?_, fun o st => ?_, fun d st => ?_⟩
      · obtain ⟨m, mem, f⟩ := step _ st
        have x := all m mem
        try dsimp only at x
        rw [f] at x
        cases x
      · obtain ⟨m, mem, f⟩ := step _ st
        have x := all m mem
        try dsimp only at x
        rw [f] at x
        exact x
      · obtain ⟨m, mem, f⟩ := step _ st
        have x := all m mem
        try dsimp only at x
        rw [f] at x
        exact MemoryProgram.allDoneB_sound x

/-! ## Entry state -/

/-- The level of the first row (store, first byte, length, level) with the byte. -/
def levelAt (rows : List (Nat × Nat × Nat × Nat)) (st a : Nat) : Nat :=
  match rows.find? fun r => r.1 == st && decide (r.2.1 ≤ a) && decide (a < r.2.1 + r.2.2.1) with
  | some r => r.2.2.2
  | none => 0

/-- `rows` gives the permissions, `cells` the bytes (store, address, value). Each other byte is 0. -/
def entryMemory (C : MemoryContract) (rows : List (Nat × Nat × Nat × Nat)) (cells : List (Nat × Nat × Nat)) :
    MemoryState where
  bytes st a :=
    if 16 ≤ st then .poison else
      match cells.find? fun c => c.1 == st && c.2.1 == a with
      | some c => .val (BitVec.ofNat 8 c.2.2)
      | none => .val 0
  access v a :=
    if 16 ≤ v then
      match C.frames[v - 16]? with
      | some f => if a < f.size then 2 else 0
      | none => 0
    else if v = 4 then if levelAt rows 0 a = 1 then 1 else 0
    else levelAt rows (Place.space v).store a

theorem entryMemory_entry (C : MemoryContract) (rows : List (Nat × Nat × Nat × Nat)) (cells : List (Nat × Nat × Nat)) :
    C.Entry (entryMemory C rows cells) := by
  refine ⟨fun k f e a => ?_, fun k f _ a => ?_, fun a h => ?_⟩
  · have c : 16 ≤ 16 + k := by omega
    simp only [entryMemory, c, ite_true, Nat.add_sub_cancel_left, e]
  · have c : 16 ≤ 16 + k := by omega
    simp only [entryMemory, c, ite_true]
  · have one : levelAt rows 0 a = 1 := by
      by_cases x : levelAt rows 0 a = 1
      · exact x
      · simp [entryMemory, x] at h
    simp [entryMemory, Place.store, one]

/-! ## The kernel test -/

/-- One difference that `MemoryObsRefines` does not allow. -/
def MemoryObs.differs (C : MemoryContract) (probes : List (Nat × Nat)) (o o' : MemoryObs) : Bool :=
  !o.seen.refinesB o'.seen || probes.any fun p => C.observes p.1 && !(o.mem.bytes p.1 p.2).refinesB (o'.mem.bytes p.1 p.2)

theorem MemoryObs.differs_sound {C : MemoryContract} {probes : List (Nat × Nat)} {o o' : MemoryObs}
    (h : o.differs C probes o' = true) : ¬ MemoryObsRefines C o o' := by
  rintro ⟨r, m⟩
  simp only [MemoryObs.differs, Obs.refinesB_of r, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨p, _, seen, no⟩ := h
  rw [Value.refinesB_of (m p.1 p.2 seen)] at no
  cases no

/-- The access reads no poison byte. -/
def MemoryInst.readsDefined (x : World) : MemoryInst → Bool
  | .pure _ => true
  | .access e =>
    match e.kind, e.cell x.regs with
    | .load, some a => !x.mem.allows 1 e.place.view a e.size ||
        (List.range e.size).all fun i => match x.mem.bytes e.place.store (a + i) with
          | .poison => false
          | .val _ => true
    | _, _ => true

def readsDefinedIn : List MemoryInst → List Nat → World → Bool
  | [], _, _ => true
  | i :: rest, ns, x => i.readsDefined x &&
    match i.run x (ns.headD 0) with
    | none => true
    | some y => readsDefinedIn rest ns.tail y

/-- No load of the execution that `follow` runs reads a poison byte. -/
def MemoryProgram.readsDefined (p : MemoryProgram) : List (List Nat) → MemoryConfig → Bool
  | [], _ => true
  | ns :: rest, c =>
    match p.blocks[c.pc]? with
    | none => true
    | some b => readsDefinedIn b.insts ns c.world &&
      match p.next ns c with
      | .next d => MemoryProgram.readsDefined p rest d
      | _ => true

structure MemoryWitness where
  regs : List (Nat × Nat × Nat)
  rows : List (Nat × Nat × Nat × Nat)
  cells : List (Nat × Nat × Nat)
  fuel : Nat
  coins : List (List Nat)
  probes : List (Nat × Nat)

def MemoryWitness.entry (w : MemoryWitness) (C : MemoryContract) : Regs × MemoryState :=
  (entryRegs w.regs, entryMemory C w.rows w.cells)

/-- `coins` gives one execution of the new side. Each execution of the old side returns within `fuel` blocks, and its
    result does not allow the result of the new side. -/
def MemoryProgram.refutes (C : MemoryContract) (old new : MemoryProgram) (w : MemoryWitness) : Bool :=
  new.readsDefined w.coins (init (w.entry C)) &&
  match new.follow w.coins (init (w.entry C)) with
  | .done o' => old.allDoneB (fun o => o.differs C w.probes o') w.fuel (init (w.entry C))
  | .undef => old.allDoneB (fun _ => true) w.fuel (init (w.entry C))
  | .next _ => false

/-- The execution of the new side in the evidence stops with undefined behavior. For the report. -/
def MemoryProgram.traps (C : MemoryContract) (new : MemoryProgram) (w : MemoryWitness) : Bool :=
  match new.follow w.coins (init (w.entry C)) with
  | .undef => true
  | _ => false

theorem MemoryProgram.not_refinesOn_of_refutes {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness}
    {A : Regs → Prop} (legal : A (entryRegs w.regs))
    (h : MemoryProgram.refutes C old new w = true) : ¬ old.RefinesOn C new A := by
  simp only [MemoryProgram.refutes, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  intro r
  have entry : C.Entry (w.entry C).2 := entryMemory_entry C w.rows w.cells
  cases e : new.follow w.coins (init (w.entry C)) with
  | next _ => rw [e] at h; cases h
  | done o' =>
    rw [e] at h
    obtain ⟨s, hs, al⟩ := (r (w.entry C) ⟨legal, entry⟩).2 (.ret [] o') (MemoryProgram.follow_done e)
    obtain ⟨o, eq, no⟩ := (MemoryProgram.allDoneB_sound h).returns s hs
    rw [eq] at al
    obtain ⟨_, rel⟩ : ([] : List Empty) = [] ∧ MemoryObsRefines C o o' := al
    exact MemoryObs.differs_sound no rel
  | undef =>
    rw [e] at h
    obtain ⟨s, hs, al⟩ := (r (w.entry C) ⟨legal, entry⟩).2 (.ub []) (MemoryProgram.follow_undef e)
    obtain ⟨o, eq, _⟩ := (MemoryProgram.allDoneB_sound h).returns s hs
    rw [eq] at al
    exact al

theorem MemoryProgram.not_refines_of_refutes {C : MemoryContract} {old new : MemoryProgram} {w : MemoryWitness}
    (h : MemoryProgram.refutes C old new w = true) : ¬ old.Refines C new :=
  fun r => MemoryProgram.not_refinesOn_of_refutes (A := fun _ => True) trivial h (fun z hz => r z hz.2)

end GMIR
