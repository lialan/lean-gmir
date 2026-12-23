import GMIR

/-!
The scalar parts of Phase 2.7 B: truth values with more than one bit, the range together with facts, another order,
floating-point sites and memory, and the equations of words. tests/test_readings.py runs this file.
-/

namespace RegionScalars
open GMIR

def bounds (high : Nat) : (w i : Nat) → ValueSpan := fun _ _ => ⟨0, high, 0, high⟩
def condition : Expr 1 := .truth (.input 0 : Expr 32)

/-- 0 and 1 have a meaning. 2 and all ones have none, also if bit 0 is set. Poison has a rule of its own. -/
theorem truth_values :
    truthInRange (.val 0#32) = true ∧ truthInRange (.val 1#32) = true ∧ truthInRange (.val 2#32) = false ∧
    truthInRange (.val 0xffffffff#32) = false ∧ truthInRange (.poison : Value 32) = true := by decide

/-- The operation has a range, and a proof needs the bound 1. -/
theorem truth_needs_the_bound :
    condition.ranged = true ∧ condition.rangeOK (bounds 1) = true ∧ condition.rangeOK (bounds 2) = false := by decide

/-- The carry of 0xffffffff + 1 is the bit that the high word needs. -/
theorem carry_of_the_low_word :
    WordFolds.addCarry 0xffffffff#32 1#32 0#1 = 1#1 ∧ WordFolds.addCarry 0xfffffffe#32 1#32 0#1 = 0#1 := by decide

end RegionScalars

#print axioms RegionScalars.truth_values
#print axioms RegionScalars.truth_needs_the_bound
#print axioms RegionScalars.carry_of_the_low_word
#print axioms GMIR.Expr.rangeOK_sound
#print axioms GMIR.EachSimUnder.region
#print axioms GMIR.EachSimUnder.context
#print axioms GMIR.Program.RefinesInEach.reorder
#print axioms GMIR.Program.refinesInEach_of_factBlocks
#print axioms GMIR.ChoiceProgram.RefinesInEach.reorder
#print axioms GMIR.ChoiceProgram.refinesInEach_of_factBlocks
#print axioms GMIR.FPProgram.RefinesInRange.refines
#print axioms GMIR.FPProgram.refinesInEach_of_blocks
#print axioms GMIR.FPProgram.inRange_of_rangesOK
#print axioms GMIR.FPProgram.refutedInRange
#print axioms GMIR.FPProgram.RefutedInRange.not_refinesInRange
#print axioms GMIR.MemoryProgram.RefinesInRange.refines
#print axioms GMIR.MemoryProgram.refinesInEach_of_blocks
#print axioms GMIR.MemoryProgram.inRange_of_rangesOK
#print axioms GMIR.MemoryProgram.refutedInRange
#print axioms GMIR.MemoryProgram.refutedInRange_without
#print axioms GMIR.EachMemoryBlock.cases
#print axioms GMIR.EachMemoryBlock.after
#print axioms GMIR.WordFolds.addSpec
#print axioms GMIR.WordFolds.subSpec
#print axioms GMIR.WordFolds.exactAddLoss
#print axioms GMIR.WordFolds.exactSubLoss
#print axioms GMIR.TruthFolds.umulLoss
#print axioms GMIR.TruthFolds.smulLoss
#print axioms GMIR.TruthFolds.sltSame
#print axioms GMIR.FieldFolds.refines_operands
