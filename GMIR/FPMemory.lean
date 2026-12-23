import GMIR.FPBlock
import GMIR.MemoryFlow
import GMIR.MemoryRefute

/-!
Functions with floating-point sites and sequential memory (Phase 2.9, D2).

There is no storage model for floating point. `FPMemoryInst` puts the sites of GMIR/FPProgram.lean and the effects of
GMIR/MemoryEffect.lean in one list, and `at` gives a `MemoryProgram` for each `FPEnv`. So the memory holds bytes, the
contract is `MemoryProgram.Refines`, and one execution gives the registers and the memory together
(`MemoryObsRefines`). A choice that a function both stores and returns is one choice.

`integration/region_float_access.py` writes G_FPEXTLOAD as a load of the bits and a conversion, and G_FPTRUNCSTORE as
a conversion and a store of the bits. `fpextLoad_run` and `fptruncStore_run` state what the two lists compute.

**Scope.** One execution context. No other agent changes the memory between two steps, and none sees an intermediate
state. It is no claim about concurrent execution.

The production path has no rule for a function with a site and a memory effect, so such a function gets no verdict.
-/

namespace GMIR
open Lean RegionCore

inductive FPMemoryInst where
  | fp (i : FPInst)
  | access (e : MemoryEffect)

def FPMemoryInst.compile (env : FPEnv) : FPMemoryInst → MemoryInst
  | .fp i => .pure (i.compile env)
  | .access e => .access e

def compileMemory (env : FPEnv) (A : List FPMemoryInst) : List MemoryInst := A.map (FPMemoryInst.compile env)

/-- The access has a reading, and the site has a meaning, as in an `FPProgram` (`FPInst.direct`). -/
def FPMemoryInst.ok : FPMemoryInst → Bool
  | .fp i => i.direct
  | .access e => e.supported

structure FPMemoryBlock where
  insts : List FPMemoryInst
  term : Jump

structure FPMemoryProgram where
  blocks : List FPMemoryBlock
  closed : closedTerms (blocks.map FPMemoryBlock.term) = true
  supported : (blocks.all fun b => b.insts.all FPMemoryInst.ok) = true

theorem compileMemory_ok {env : FPEnv} {A : List FPMemoryInst} (h : A.all FPMemoryInst.ok = true) :
    (compileMemory env A).all MemoryInst.ok = true := by
  simp only [List.all_eq_true, compileMemory, List.mem_map] at h ⊢
  rintro _ ⟨i, mem, rfl⟩
  cases i with
  | fp i => rfl
  | access e => exact h _ mem

def FPMemoryProgram.at (p : FPMemoryProgram) (env : FPEnv) : MemoryProgram where
  blocks := p.blocks.map fun b => ⟨compileMemory env b.insts, b.term⟩
  closed := by
    have h := p.closed
    rw [List.map_map]
    exact h
  supported := by
    have h := p.supported
    simp only [List.all_eq_true, List.mem_map] at h ⊢
    rintro _ ⟨b, mem, rfl⟩
    exact List.all_eq_true.1 (compileMemory_ok (List.all_eq_true.2 (h b mem)))

/-- The claim about two functions. It holds for each environment. -/
def FPMemoryProgram.Refines (C : MemoryContract) (old new : FPMemoryProgram) : Prop :=
  ∀ env, (old.at env).Refines C (new.at env)

/-- No target can make the claim true. -/
def FPMemoryProgram.Refuted (C : MemoryContract) (old new : FPMemoryProgram) : Prop :=
  ∀ env, ¬ (old.at env).Refines C (new.at env)

theorem FPMemoryProgram.Refuted.not_refines {C : MemoryContract} {old new : FPMemoryProgram}
    (h : old.Refuted C new) : ¬ old.Refines C new :=
  fun r => h .none (r _)

theorem FPMemoryProgram.Refines.refl (C : MemoryContract) (p : FPMemoryProgram) : p.Refines C p :=
  fun env => MemoryProgram.Refines.refl C (p.at env)

theorem FPMemoryProgram.Refines.trans {C : MemoryContract} {a b c : FPMemoryProgram} (h : a.Refines C b)
    (g : b.Refines C c) : a.Refines C c := fun env => (h env).trans (g env)

/-! ## Execution with listed choices -/

def FPMemoryInst.step (env : FPEnv) (x : World) (n : Nat) : FPMemoryInst → Option World
  | .fp i => (i.step env x.regs n).map fun s => ⟨s, x.mem⟩
  | .access e => e.run x

/-- One choice number for each instruction. A missing number is 0. -/
def fpMemoryRun (env : FPEnv) : List FPMemoryInst → List Nat → World → Option World
  | [], _, x => some x
  | i :: rest, ns, x =>
    match i.step env x (ns.headD 0) with
    | none => none
    | some y => fpMemoryRun env rest ns.tail y

theorem FPMemoryInst.step_run (env : FPEnv) (i : FPMemoryInst) (x : World) (n : Nat) :
    i.step env x n = (i.compile env).run x n := by
  cases i with
  | fp i => simp only [FPMemoryInst.step, FPMemoryInst.compile, MemoryInst.run, FPInst.step_run]
  | access e => rfl

/-- The lists of choice numbers give all results of the instructions and no others. -/
theorem memoryRuns_fpMemoryRun {env : FPEnv} : ∀ {A : List FPMemoryInst} {x : World} {r : Option World},
    MemoryRuns (compileMemory env A) x r ↔ ∃ ns, fpMemoryRun env A ns x = r
  | [], x, r => by
    constructor
    · intro h; cases h; exact ⟨[], rfl⟩
    · rintro ⟨_, rfl⟩; exact .nil x
  | i :: A, x, r => by
    have split : compileMemory env (i :: A) = i.compile env :: compileMemory env A := rfl
    rw [split]
    constructor
    · intro h
      cases h with
      | @trap _ _ _ n e =>
        rw [← FPMemoryInst.step_run] at e
        exact ⟨[n], by simp only [fpMemoryRun, List.headD_cons, e]⟩
      | @cons _ _ _ y n _ e rest =>
        rw [← FPMemoryInst.step_run] at e
        obtain ⟨ns, e'⟩ := (memoryRuns_fpMemoryRun (A := A)).1 rest
        exact ⟨n :: ns, by simp only [fpMemoryRun, List.headD_cons, List.tail_cons, e, e']⟩
    · rintro ⟨ns, e⟩
      cases h : i.step env x (ns.headD 0) with
      | none =>
        simp only [fpMemoryRun, h] at e
        subst e
        exact .trap ((FPMemoryInst.step_run env i x _).symm.trans h)
      | some t =>
        simp only [fpMemoryRun, h] at e
        exact .cons ((FPMemoryInst.step_run env i x _).symm.trans h) ((memoryRuns_fpMemoryRun (A := A)).2 ⟨_, e⟩)

/-! ## Proof rules -/

def FPMemorySim (D : Rel) (J : MemRel) (A B : List FPMemoryInst) (D' : Rel) (J' : MemRel) : Prop :=
  ∀ env, MemorySim D J (compileMemory env A) (compileMemory env B) D' J'

theorem compileMemory_append (env : FPEnv) (A B : List FPMemoryInst) :
    compileMemory env (A ++ B) = compileMemory env A ++ compileMemory env B := List.map_append

theorem FPMemorySim.append {D D₁ D₂ : Rel} {J J₁ J₂ : MemRel} {A B A' B' : List FPMemoryInst}
    (h : FPMemorySim D J A B D₁ J₁) (g : FPMemorySim D₁ J₁ A' B' D₂ J₂) :
    FPMemorySim D J (A ++ A') (B ++ B') D₂ J₂ := fun env => by
  rw [compileMemory_append, compileMemory_append]
  exact (h env).append (g env)

theorem compileMemory_fp (env : FPEnv) (A : List FPInst) :
    compileMemory env (A.map .fp) = (compileAll env A).map .pure := by
  simp only [compileMemory, compileAll, List.map_map]
  rfl

/-- Each rule of GMIR/MemorySim.lean holds for accesses. -/
theorem FPMemorySim.accesses {D D' : Rel} {J J' : MemRel} {A B : List MemoryEffect}
    (h : MemorySim D J (A.map .access) (B.map .access) D' J') :
    FPMemorySim D J (A.map .access) (B.map .access) D' J' := by
  have same : ∀ env (l : List MemoryEffect), compileMemory env (l.map .access) = l.map .access := by
    intro env l
    induction l with
    | nil => rfl
    | cons e l ih => exact congrArg (MemoryInst.access e :: ·) ih
  intro env
  rw [same, same]
  exact h

/-- One block, by execution. For each choice of the new side there is a choice of the old side whose complete result,
    the registers and the memory of one execution, allows the new one. -/
theorem FPMemoryProgram.refines_of_run {C : MemoryContract} {A B : List FPMemoryInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPMemoryBlock)].map FPMemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPMemoryBlock)].map FPMemoryBlock.term) = true}
    {ka : ([(⟨A, ja⟩ : FPMemoryBlock)].all fun b => b.insts.all FPMemoryInst.ok) = true}
    {kb : ([(⟨B, jb⟩ : FPMemoryBlock)].all fun b => b.insts.all FPMemoryInst.ok) = true}
    (H : ∀ env (z : World), C.Entry z.mem → ∀ ns, ∃ ms,
      match ja.close (fpMemoryRun env A ms z), jb.close (fpMemoryRun env B ns z) with
      | .undef, _ => True
      | .done o, .done o' => MemoryObsRefines C o o'
      | _, _ => False) :
    (⟨[⟨A, ja⟩], ha, ka⟩ : FPMemoryProgram).Refines C ⟨[⟨B, jb⟩], hb, kb⟩ := by
  intro env
  let old := (⟨[⟨A, ja⟩], ha, ka⟩ : FPMemoryProgram).at env
  let new := (⟨[⟨B, jb⟩], hb, kb⟩ : FPMemoryProgram).at env
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := MemoryProgram.init) (it := MemoryProgram.init) (A := fun z => C.Entry z.2)
    { V := fun c c' => c = c' ∧ c.pc = 0 ∧ C.Entry c.world.mem, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ }
    fun z hz => ⟨rfl, rfl, hz⟩
  rintro ⟨pc, w⟩ c' ⟨rfl, z, entry⟩
  obtain rfl : pc = 0 := z
  by_cases u : old.StepTo ⟨0, w⟩ .undef
  · exact .inl ⟨_, ⟨0, .refl _⟩, u, rfl⟩
  have key : ∀ r', new.StepTo ⟨0, w⟩ r' → ∃ o o', r' = .done o' ∧ old.StepTo ⟨0, w⟩ (.done o) ∧ MemoryObsRefines C o o' := by
    rintro r' (⟨g, _⟩ | ⟨b, m, g, run, e⟩)
    · cases g
    · cases g
      obtain ⟨ns, rfl⟩ := (memoryRuns_fpMemoryRun (A := B)).1 run
      obtain ⟨ms, h⟩ := H env w entry ns
      have so : old.StepTo ⟨0, w⟩ (ja.close (fpMemoryRun env A ms w)) :=
        Or.inr ⟨_, _, rfl, (memoryRuns_fpMemoryRun (A := A)).2 ⟨ms, rfl⟩, rfl⟩
      cases ca : ja.close (fpMemoryRun env A ms w) with
      | undef => rw [ca] at so; exact absurd so u
      | next _ => rw [ca] at h; exact False.elim h
      | done o =>
        cases cb : jb.close (fpMemoryRun env B ns w) with
        | undef => rw [ca, cb] at h; exact False.elim h
        | next _ => rw [ca, cb] at h; exact False.elim h
        | done o' =>
          rw [ca, cb] at h
          rw [ca] at so
          exact ⟨o, o', by rw [e]; exact cb, so, h⟩
  refine .inr ⟨fun st => ?_, fun o' st => ?_, fun t' st => ?_⟩
  · obtain ⟨_, _, e, _⟩ := key _ st; cases e
  · obtain ⟨o, _, e, so, r⟩ := key _ st
    cases e
    exact ⟨o, ⟨_, ⟨0, .refl _⟩, so, rfl⟩, r⟩
  · obtain ⟨_, _, e, _⟩ := key _ st; cases e

/-- One target execution from an admissible entry state, and a proof that no source execution from it allows the
    result. `ns` is arbitrary, so the proof covers each source choice. `none` for the target is undefined behavior. -/
theorem FPMemoryProgram.refuted_of_run {C : MemoryContract} {A B : List FPMemoryInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPMemoryBlock)].map FPMemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPMemoryBlock)].map FPMemoryBlock.term) = true}
    {ka : ([(⟨A, ja⟩ : FPMemoryBlock)].all fun b => b.insts.all FPMemoryInst.ok) = true}
    {kb : ([(⟨B, jb⟩ : FPMemoryBlock)].all fun b => b.insts.all FPMemoryInst.ok) = true}
    (z : Regs × MemoryState) (entry : C.Entry z.2) (ms : List Nat)
    (H : ∀ env ns, ∃ o, ja.close (fpMemoryRun env A ns ⟨z.1, z.2⟩) = .done o ∧
      match jb.close (fpMemoryRun env B ms ⟨z.1, z.2⟩) with
      | .undef => True
      | .done o' => ¬ MemoryObsRefines C o o'
      | .next _ => False) :
    (⟨[⟨A, ja⟩], ha, ka⟩ : FPMemoryProgram).Refuted C ⟨[⟨B, jb⟩], hb, kb⟩ := by
  intro env r
  let old := (⟨[⟨A, ja⟩], ha, ka⟩ : FPMemoryProgram).at env
  let new := (⟨[⟨B, jb⟩], hb, kb⟩ : FPMemoryProgram).at env
  have only : ∀ s, old.StepTo (MemoryProgram.init z) s → ∃ ns, ja.close (fpMemoryRun env A ns ⟨z.1, z.2⟩) = s := by
    rintro s (⟨g, _⟩ | ⟨b, m, g, run, e⟩)
    · cases g
    · cases g
      obtain ⟨ns, rfl⟩ := (memoryRuns_fpMemoryRun (A := A)).1 run
      exact ⟨ns, e.symm⟩
  have st : new.StepTo (MemoryProgram.init z) (jb.close (fpMemoryRun env B ms ⟨z.1, z.2⟩)) :=
    Or.inr ⟨_, _, rfl, (memoryRuns_fpMemoryRun (A := B)).2 ⟨ms, rfl⟩, rfl⟩
  have all : ∀ P : MemoryObs → Prop, (∀ ns o, ja.close (fpMemoryRun env A ns ⟨z.1, z.2⟩) = .done o → P o) →
      old.AllDone P 1 (MemoryProgram.init z) := by
    intro P p
    refine ⟨fun s => ?_, fun o s => ?_, fun d s => ?_⟩
    · obtain ⟨ns, e⟩ := only _ s
      obtain ⟨o, e', _⟩ := H env ns
      rw [e] at e'; cases e'
    · obtain ⟨ns, e⟩ := only _ s
      exact p ns o e
    · obtain ⟨ns, e⟩ := only _ s
      obtain ⟨o, e', _⟩ := H env ns
      rw [e] at e'; cases e'
  cases e : jb.close (fpMemoryRun env B ms ⟨z.1, z.2⟩) with
  | next _ =>
    obtain ⟨_, _, h⟩ := H env []
    rw [e] at h; exact h
  | undef =>
    rw [e] at st
    obtain ⟨s, hs, al⟩ := (r z entry).2 (.ub []) ⟨_, ⟨0, .refl _⟩, st, rfl⟩
    obtain ⟨o, eq, _⟩ := (all (fun _ => True) fun _ _ _ => True.intro).returns s hs
    rw [eq] at al
    exact al
  | done o' =>
    rw [e] at st
    obtain ⟨s, hs, al⟩ := (r z entry).2 (.ret [] o') ⟨_, ⟨0, .refl _⟩, st, rfl⟩
    obtain ⟨o, eq, no⟩ := (all (fun o => ¬ MemoryObsRefines C o o') fun ns o x => by
      obtain ⟨o₁, x', h⟩ := H env ns
      rw [e] at h
      rw [x] at x'
      cases x'
      exact h).returns s hs
    rw [eq] at al
    exact no (al : ([] : List Empty) = [] ∧ MemoryObsRefines C o o').2

/-! ## One block with a return -/

def oneMemoryBlock (tag : String) (obs : List (Nat × Nat)) (A : List FPMemoryInst) (ok : A.all FPMemoryInst.ok = true) :
    FPMemoryProgram := ⟨[⟨A, .ret tag obs⟩], rfl, by rw [List.all_cons, ok]; rfl⟩

/-- Both functions start from one state `z`. The old one can have undefined behavior there. -/
theorem memory_refines_of_entry {tag : String} {obs : List (Nat × Nat)} {A B : List FPMemoryInst} {C : MemoryContract}
    {ka : A.all FPMemoryInst.ok = true} {kb : B.all FPMemoryInst.ok = true}
    (H : ∀ env (z : World) (ns : List Nat), ∃ ms, fpMemoryRun env A ms z = none ∨ ∃ x y, fpMemoryRun env A ms z = some x ∧
      fpMemoryRun env B ns z = some y ∧ (∀ o ∈ obs, GMIR.Refines (x.regs o.1 o.2) (y.regs o.1 o.2)) ∧
      ∀ st i, GMIR.Refines (x.mem.bytes st i) (y.mem.bytes st i)) :
    (oneMemoryBlock tag obs A ka).Refines C (oneMemoryBlock tag obs B kb) := by
  refine FPMemoryProgram.refines_of_run fun env z _ ns => ?_
  obtain ⟨ms, h⟩ := H env z ns
  refine ⟨ms, ?_⟩
  rcases h with h | ⟨x, y, h, g, r, m⟩
  · rw [h]; trivial
  · rw [h, g]
    exact ⟨⟨rfl, related_seen r⟩, fun st i _ => m st i⟩

/-- A place that a caller sees after the return. -/
inductive Probe where
  | reg (w r : Nat)
  | byte (st i : Nat)

def Probe.width : Probe → Nat
  | .reg w _ => w
  | .byte _ _ => 8

def Probe.look (x : World) : (p : Probe) → Value p.width
  | .reg w r => x.regs w r
  | .byte st i => x.mem.bytes st i

def Probe.seen (C : MemoryContract) (obs : List (Nat × Nat)) : Probe → Bool
  | .reg w r => obs.contains (w, r)
  | .byte st _ => C.observes st

/-- The observation of a return allows another one only if each probe does. -/
theorem Probe.refines {C : MemoryContract} {obs : List (Nat × Nat)} {tag : String} {x y : World} {o o' : MemoryObs}
    (hx : (Jump.ret tag obs).close (some x) = .done o) (hy : (Jump.ret tag obs).close (some y) = .done o')
    (h : MemoryObsRefines C o o') : ∀ p : Probe, p.seen C obs = true → GMIR.Refines (p.look x) (p.look y) := by
  cases hx
  cases hy
  rintro (⟨w, r⟩ | ⟨st, i⟩) s
  · exact seen_related h.1.2 (w, r) (List.contains_iff_mem.1 s)
  · exact h.2 st i s

/-- One target execution with a defined result, or with undefined behavior. No source execution allows it. -/
theorem memory_refuted_of_entry {tag : String} {obs : List (Nat × Nat)} {A B : List FPMemoryInst} {C : MemoryContract}
    {ka : A.all FPMemoryInst.ok = true} {kb : B.all FPMemoryInst.ok = true}
    (z : Regs × MemoryState) (entry : C.Entry z.2) (ms : List Nat)
    (H : ∀ env ns, ∃ x, fpMemoryRun env A ns ⟨z.1, z.2⟩ = some x ∧ ∀ y, fpMemoryRun env B ms ⟨z.1, z.2⟩ = some y →
      ∃ p : Probe, p.seen C obs = true ∧ ¬ GMIR.Refines (p.look x) (p.look y)) :
    (oneMemoryBlock tag obs A ka).Refuted C (oneMemoryBlock tag obs B kb) := by
  refine FPMemoryProgram.refuted_of_run z entry ms fun env ns => ?_
  obtain ⟨x, h, g⟩ := H env ns
  rw [h]
  refine ⟨_, rfl, ?_⟩
  cases e : fpMemoryRun env B ms ⟨z.1, z.2⟩ with
  | none => trivial
  | some y =>
    obtain ⟨p, s, no⟩ := g y e
    exact fun r => no (Probe.refines (tag := tag) rfl rfl r p s)

/-! ## An access in a list -/

theorem fpMemoryRun_access {env : FPEnv} {e : MemoryEffect} {A : List FPMemoryInst} {ns : List Nat} {x : World} {r : Option World}
    (h : e.run x = r) : fpMemoryRun env (.access e :: A) ns x = r.bind (fpMemoryRun env A ns.tail) := by
  subst h
  simp only [fpMemoryRun, FPMemoryInst.step]
  cases e.run x <;> rfl

/-- The address of an access that has no undefined behavior. -/
def MemoryEffect.reach (e : MemoryEffect) (v : Value e.aw) (m : MemoryState) : Option Nat :=
  match v with
  | .poison => none
  | .val a => if (a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw) ∧ m.allows e.level e.place.view a.toNat e.size = true
    then some a.toNat else none

theorem MemoryEffect.run_space_load {e : MemoryEffect} {n : Nat} (k : e.kind = .load) (p : e.place = .space n) (x : World) :
    e.run x = (e.reach (x.regs e.aw e.addr) x.mem).map fun a =>
      ⟨x.regs.set e.w e.reg (x.mem.load e.place.store a e.size e.big e.w), x.mem⟩ := by
  unfold MemoryEffect.run MemoryEffect.cell MemoryEffect.reach
  cases x.regs e.aw e.addr with
  | poison => rfl
  | val a =>
    by_cases c : a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw
    · by_cases q : x.mem.allows e.level e.place.view a.toNat e.size = true <;> simp [c, k, p] <;> simp_all
    · simp [c]

theorem MemoryEffect.run_space_store {e : MemoryEffect} {n : Nat} (k : e.kind = .store) (p : e.place = .space n) (x : World) :
    e.run x = (e.reach (x.regs e.aw e.addr) x.mem).map fun a =>
      ⟨x.regs, x.mem.store e.place.store a e.size e.big (x.regs e.w e.reg)⟩ := by
  unfold MemoryEffect.run MemoryEffect.cell MemoryEffect.reach
  cases x.regs e.aw e.addr with
  | poison => rfl
  | val a =>
    by_cases c : a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw
    · by_cases q : x.mem.allows e.level e.place.view a.toNat e.size = true <;> simp [c, k, p] <;> simp_all
    · simp [c]

/-! ## The two accesses with a conversion

`a` is the format of the memory and `b` the format of the register for G_FPEXTLOAD, and the opposite for G_FPTRUNCSTORE. -/

def fpextLoad (a b : FPFormat) (e : MemoryEffect) (dst : Nat) : List FPMemoryInst :=
  [.access e, .fp (.cast a b dst e.reg)]

def fptruncStore (a b : FPFormat) (e : MemoryEffect) (src : Nat) : List FPMemoryInst :=
  [.fp (.cast a b e.reg src), .access e]

/-- 29D06: the access of G_FPEXTLOAD is the access of the narrow load: the same bytes, the same alignment and the same
    undefined behavior. The register gets a permitted conversion of these bytes, and the memory stays. -/
theorem fpextLoad_run {env : FPEnv} {a b : FPFormat} {e : MemoryEffect} {dst : Nat} (k : e.kind = .load)
    {x : World} {ns : List Nat} :
    fpMemoryRun env (fpextLoad a b e dst) ns x = (e.run x).map fun y =>
      ⟨siteRegs a.width b.width (castRun env a b) dst e.reg y.regs (ns.tail.headD 0 % 2 ^ b.coins), x.mem⟩ := by
  cases h : e.run x with
  | none => simp only [fpextLoad, fpMemoryRun, FPMemoryInst.step, h, Option.map_none]
  | some y =>
    obtain ⟨_, _, _, m, _⟩ := MemoryEffect.run_load k h
    simp only [fpextLoad, fpMemoryRun, FPMemoryInst.step, h, FPInst.step, Option.map_some, m]

/-- 29D07: G_FPTRUNCSTORE has the undefined behavior of the narrow store, and changes the bytes of its footprint only. -/
theorem fptruncStore_run {env : FPEnv} {a b : FPFormat} {e : MemoryEffect} {src : Nat} {x : World} {ns : List Nat} :
    fpMemoryRun env (fptruncStore a b e src) ns x =
      e.run ⟨siteRegs a.width b.width (castRun env a b) e.reg src x.regs (ns.headD 0 % 2 ^ b.coins), x.mem⟩ := by
  simp only [fptruncStore, fpMemoryRun, FPMemoryInst.step, FPInst.step, Option.map_some]
  split <;> simp_all

/-! ## Report -/

def FPMemoryInst.json : FPMemoryInst → Json
  | .fp i => i.json
  | .access e => Json.mkObj [("access", e.json)]

/-- `integration/region_float_memory.py` computes the same document from the graph. -/
def FPMemoryProgram.json (p : FPMemoryProgram) : Json :=
  Json.mkObj [("schema", "LeanFPMemoryProgram/v1"), ("blocks", toJson (p.blocks.map fun b =>
    Json.mkObj [("insts", toJson (b.insts.map FPMemoryInst.json)), ("term", b.term.json)]))]

end GMIR
