import GMIR.Region

/-!
Tests of a lane index as conditions on natural numbers.

The access of a vector element with an index from a register selects the lane with comparisons of the index. If a program
divides each lane into parts, it compares a multiple of this index again for each part. These lemmas write each test as an
`if` over `BitVec.toNat`. Then `omega` decides the tests of the parts from the tests of the lane, and the proof needs no
case for a test that has only one possible result.
-/

namespace GMIR.LaneIndex

theorem choose_ult {v w : Nat} (a b : BitVec v) (x y : Value w) :
    choose (compareVal .ult (.val a) (.val b)) x y = if a.toNat < b.toNat then x else y := by
  simp only [choose, compareVal, BitVec.ult]
  by_cases h : a.toNat < b.toNat <;> simp [h]

theorem choose_eq {v w : Nat} (a b : BitVec v) (x y : Value w) :
    choose (compareVal .eq (.val a) (.val b)) x y = if a.toNat = b.toNat then x else y := by
  simp only [choose, compareVal, ← BitVec.toNat_inj]
  by_cases h : a.toNat = b.toNat <;> simp [h, ← BitVec.toNat_inj]

theorem require_ult {v w : Nat} (a b : BitVec v) (x : Value w) :
    requireBit (compareVal .ult (.val a) (.val b)) x = if a.toNat < b.toNat then x else .poison :=
  choose_ult a b x .poison

end GMIR.LaneIndex
