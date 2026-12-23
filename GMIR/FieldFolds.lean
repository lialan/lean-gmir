import GMIR.FactFolds

/-!
A bit field with operands from registers in a statement with premises (Phase 2.7, B2 and B4).

A contextual fact can make two extensions of one value equal, for example the two extensions of a byte below 128. A field of
the extended value is then equal too, for each offset and each size. `fieldFold` closes the goals of `divisionCases` for such
a statement: it compares the operands of the two fields and not their results.
-/

namespace GMIR.FieldFolds
open DivisionFolds FactFolds

variable {w v n : Nat} {s : Bool} {a b : Value w} {o o' k k' : Value v}

theorem value_poison : dynamicField s (.poison : Value w) o k = .poison := by
  cases o <;> cases k <;> simp [dynamicField, bitField]

theorem offset_poison : dynamicField s a (.poison : Value v) k = .poison := rfl

theorem size_poison : dynamicField s a o (.poison : Value v) = .poison := by cases o <;> rfl

/-- Fields with equal operands. -/
theorem refines_operands (ha : a = b) (ho : o = o') (hk : k = k') :
    Refines (dynamicField s a o k) (dynamicField s b o' k') := by
  subst ha ho hk
  cases dynamicField s a o k <;> simp [Refines]

/-- The sign bit is clear, so the two extensions are equal. -/
theorem sext_eq_zext {x : BitVec n} (h : 2 * x.toNat < 2 ^ n) : x.signExtend w = x.setWidth w :=
  BitVec.signExtend_eq_setWidth_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.2 h)

/-- The two operands are equal, also with an extension under a bound. -/
macro "operandFold" : tactic => `(tactic| first
  | rfl
  | (refine congrArg Value.val ?_
     first
       | rfl
       | (simp only [ult_iff, ule_iff, BitVec.reduceToNat] at *
          first
            | (exact sext_eq_zext (by omega); done)
            | (exact (sext_eq_zext (by omega)).symm; done))
       | factFold))

macro "fieldFold" : tactic => `(tactic| first
  | done
  | trivial
  | (simp only [value_poison, offset_poison, size_poison, refines_poison, implies_true] at *; done)
  | (refine refines_operands ?_ ?_ ?_ <;> operandFold)
  | factFold)

end GMIR.FieldFolds
