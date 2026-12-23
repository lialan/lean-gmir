import GMIR

/-!
The range condition of a claim (GMIR/InRange.lean), on whole programs. tests/test_readings.py runs this file.
-/

namespace RegionRange
open GMIR RegionCore

def inputs : List Inst := [⟨32, 0, .input firstLocation⟩, ⟨32, 1, .input (firstLocation + 1)⟩]
def program (rest : List Inst) (r : Nat) : ChoiceProgram :=
  (⟨[⟨inputs ++ rest, .ret "ret" [(32, r)]⟩], rfl⟩ : Program).withChoices
def entry (x y : Nat) : Regs := entryRegs [(32, firstLocation, x), (32, firstLocation + 1, y)]
def x : Expr 32 := .input 0
def y : Expr 32 := .input 1
def low (r m : Nat) : Inst := ⟨32, r, .bin .and y (.lit (BitVec.ofNat 32 m))⟩
def field (o k : Expr 32) : Expr 32 := .field false false x o k
def fix (div : Bool) (scale : Nat) (a b : Expr 32) : Expr 32 := .fix ⟨false, div, false⟩ scale false false a b (.lit 0)

/-- An offset from 0 to 15 and a size of 4. The certificate needs no fact at the entry. -/
theorem bounded : (program [low 2 15, ⟨32, 3, field (.input 2) (.lit 4)⟩] 3).InRange :=
  ChoiceProgram.inRange_of_rangesOK (T := [(32, 2)]) (Γ := [[]]) (by decide +kernel)

/-- Without the bound the condition is false, so the claim of a proof is not vacuous. -/
theorem unbounded : ¬ (program [⟨32, 2, field y (.lit 4)⟩] 2).InRange := by
  intro h
  have run := (h.2 (entry 0 40)) (Program.init (entry 0 40)) ⟨0, .refl _⟩ _ rfl
  have two := (run.2 0 _ rfl).2 0 _ rfl
  exact absurd two.1 (by decide +kernel)

/-- One more bit in the bound is too much: 15 + 18 is more than 32. -/
theorem bound_too_large : (program [low 2 15, ⟨32, 3, field (.input 2) (.lit 18)⟩] 3).rangesOK [(32, 2)] [[]] = false := by
  decide +kernel

/-- A certificate cannot assume a fact at the entry of the function. -/
theorem no_fact_at_the_entry :
    (program [⟨32, 2, field y (.lit 4)⟩] 2).rangesOK [(32, 1)] [[.span 32 1 ⟨0, 15, 0, 15⟩]] = false := by decide +kernel

/-- The complete range of 16 bits fits, and 17 bits do not. -/
theorem product : (program [low 2 65535, ⟨32, 3, fix false 0 (.input 2) (.input 2)⟩] 3).InRange :=
  ChoiceProgram.inRange_of_rangesOK (T := [(32, 2)]) (Γ := [[]]) (by decide +kernel)

theorem product_too_large :
    (program [low 2 131071, ⟨32, 3, fix false 0 (.input 2) (.input 2)⟩] 3).rangesOK [(32, 2)] [[]] = false := by
  decide +kernel

/-- An unsigned quotient with the scale 0 fits for each divisor. A zero divisor is undefined behavior that LLVM states. -/
theorem quotient : (program [⟨32, 2, fix true 0 x y⟩] 2).InRange :=
  ChoiceProgram.inRange_of_rangesOK (T := []) (Γ := [[]]) (by decide +kernel)

theorem quotient_scaled : (program [⟨32, 2, fix true 1 x y⟩] 2).rangesOK [] [[]] = false := by decide +kernel

/-- A counterexample needs defined operands in the range. A poison operand is not sufficient. -/
theorem decided :
    (program [⟨32, 2, field y (.lit 4)⟩] 2).decides (entry 0 28) 9 = true ∧
    (program [⟨32, 2, field y (.lit 4)⟩] 2).decides (entry 0 29) 9 = false ∧
    (program [⟨32, 2, field y (.lit 4)⟩] 2).decides (entryRegs [(32, firstLocation, 0)]) 9 = false ∧
    (program [⟨32, 2, fix false 0 x y⟩] 2).decides (entry 65536 65535) 9 = true ∧
    (program [⟨32, 2, fix false 0 x y⟩] 2).decides (entry 65536 65536) 9 = false ∧
    (program [⟨32, 2, fix true 1 x y⟩] 2).decides (entry 5 0) 9 = true := by decide +kernel

/-- An exact result that is between two integers fits only if both fit: 65535 * 131073 / 2 is 4294967295.5 / 1. -/
theorem both_directions :
    (⟨false, false, false⟩ : FixOp).fitsBoth 4 1 15 2 = true ∧ (⟨false, false, false⟩ : FixOp).fitsBoth 4 2 9 7 = false ∧
    (⟨false, false, false⟩ : FixOp).rounded 2 false 9 7 = 15 := by decide +kernel

end RegionRange

#print axioms GMIR.Op.span_has
#print axioms GMIR.Expr.span_sound
#print axioms GMIR.Expr.rangeOK_sound
#print axioms GMIR.Pred.cut_sound
#print axioms GMIR.ChoiceProgram.inRange_of_rangesOK
#print axioms GMIR.ChoiceProgram.decidedAt_of_decides
#print axioms GMIR.Program.RefinesInRange.refines
#print axioms GMIR.ChoiceProgram.RefinesInRange.refines
#print axioms RegionRange.bounded
#print axioms RegionRange.unbounded
#print axioms RegionRange.bound_too_large
#print axioms RegionRange.no_fact_at_the_entry
#print axioms RegionRange.product
#print axioms RegionRange.product_too_large
#print axioms RegionRange.quotient
#print axioms RegionRange.quotient_scaled
#print axioms RegionRange.decided
#print axioms RegionRange.both_directions
