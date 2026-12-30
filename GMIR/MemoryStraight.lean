import GMIR.MemoryBulk
import GMIR.MemoryFixed

/-!
Programs with one block, whose loads and stores stay at their places.

`mir-infra/gmir/Expand.cpp` writes an indexed access and a block operation (`G_MEMCPY`, `G_MEMMOVE`, `G_MEMSET`, `G_BZERO`)
in this form. A block operation starts with the test of `MemoryBulkSpec.lean`: a division by `k` is undefined exactly if
the ranges are not permitted. The new side of a lowering has no test. `Opens` removes the test from the old side, because
the old side is undefined where the test fails.
-/

namespace GMIR
open RegionCore

/-- `B` is `A` with a copy of the dividend in the place of some tests. -/
inductive Opens : List MemoryInst → List MemoryInst → Prop
  | nil : Opens [] []
  | test (z o k : Nat) {A B : List MemoryInst} (rest : Opens A B) :
      Opens (.pure (.det (testDivision z o k)) :: A) (.pure (.det ⟨1, z, .input o⟩) :: B)
  | same (i : MemoryInst) {A B : List MemoryInst} (rest : Opens A B) : Opens (i :: A) (i :: B)

theorem testDivision_value {z o k : Nat} {s : Regs} (h : (testDivision z o k).e.traps s.env = false) :
    (testDivision z o k).e.eval s.env = s 1 o := by
  have one := testDivision_one h
  simp only [testDivision, Expr.traps, Expr.eval, Regs.env] at h ⊢
  rw [one] at h ⊢
  cases e : s 1 o with
  | poison => rw [e] at h; first | rfl | cases h
  | val v =>
    have all : ∀ v : BitVec 1, v = 0 ∨ v = 1 := by decide
    rcases all v with rfl | rfl <;> rfl

/-- A program with its tests is undefined, or it does the same as without them. -/
theorem Opens.run {A B : List MemoryInst} (h : Opens A B) (j : Jump) :
    ∀ s m, fixedExit j A s m = .undef ∨ fixedExit j A s m = fixedExit j B s m := by
  induction h with
  | nil => exact fun _ _ => .inr rfl
  | @test z o k A B _ ih =>
    intro s m
    rw [fixedExit.det, fixedExit.det]
    cases t : (testDivision z o k).e.traps s.env with
    | true => exact .inl rfl
    | false =>
      rw [testDivision_value t]
      exact ih _ _
  | same i _ ih =>
    intro s m
    simp only [fixedExit, runFixed]
    cases i.run ⟨s, m⟩ 0 with
    | none => exact .inl rfl
    | some x => exact ih x.regs x.mem

/-- The old side is undefined, or both sides have the same exit. -/
theorem MemoryProgram.refines_of_opens {C : MemoryContract} {A A' B : List MemoryInst} {tag : String}
    {obs : List (Nat × Nat)}
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨B, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨B, .ret tag obs⟩ : MemoryBlock)] = true}
    (fa : A.all MemoryInst.fixed = true) (fb : B.all MemoryInst.fixed = true) (opens : Opens A A')
    (eq : ∀ s m, fixedExit (.ret tag obs) A' s m = fixedExit (.ret tag obs) B s m) :
    (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C ⟨[⟨B, .ret tag obs⟩], hb, kb⟩ := by
  let old : MemoryProgram := ⟨[⟨A, .ret tag obs⟩], ha, ka⟩
  let new : MemoryProgram := ⟨[⟨B, .ret tag obs⟩], hb, kb⟩
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := MemoryProgram.init) (it := MemoryProgram.init) (A := fun z => C.Entry z.2)
    { V := fun c c' => c = c' ∧ c.pc = 0, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ }
    fun _ _ => ⟨rfl, rfl⟩
  rintro ⟨pc, r, m⟩ c' ⟨rfl, z⟩
  obtain rfl : pc = 0 := z
  have step : old.StepTo ⟨0, r, m⟩ (fixedExit (.ret tag obs) A r m) :=
    .inr ⟨_, _, rfl, (runFixed_spec fa ⟨r, m⟩ _).2 rfl, rfl⟩
  have key : ∀ x, new.StepTo ⟨0, r, m⟩ x → x = fixedExit (.ret tag obs) B r m := by
    rintro x (⟨g, _⟩ | ⟨b, m', g, run, rfl⟩)
    · cases g
    cases g
    rw [(runFixed_spec fb _ m').1 run]
    rfl
  rcases opens.run (.ret tag obs) r m with bad | same
  · rw [bad] at step
    exact .inl ⟨_, ⟨0, .refl _⟩, step, rfl⟩
  rw [same, eq r m] at step
  cases a : runFixed B ⟨r, m⟩ with
  | none =>
    rw [fixedExit, a] at step
    exact .inl ⟨_, ⟨0, .refl _⟩, step, rfl⟩
  | some x =>
    rw [fixedExit, a] at step
    refine .inr ⟨fun st => ?_, fun o st => ?_, fun t st => ?_⟩ <;> have k := key _ st <;> rw [fixedExit, a] at k
    · cases k
    · cases k
      exact ⟨_, ⟨_, ⟨0, .refl _⟩, step, rfl⟩, MemoryObsRefines.refl _ _⟩
    · cases k

end GMIR
