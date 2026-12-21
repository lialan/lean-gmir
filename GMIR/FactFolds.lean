import GMIR.DivisionFolds

/-!
Equations for local statements with premises (A01).

`divisionCases` (GMIR/DivisionFolds.lean) turns a statement into equations between bit vectors, under the
premises. The equations of this file use a bound, disjoint masks or a power of two from a premise. They hold
for each width. `factFold` closes one goal with them.

A statement over few bits needs no equation: `integration/proof.py` lets the kernel evaluate each operand.
-/

namespace GMIR.FactFolds
open GMIR.DivisionFolds
variable {w : Nat}

scoped instance (a b : Value w) : Decidable (Refines a b) :=
  match a, b with
  | .poison, _ => .isTrue trivial
  | .val x, .val y => inferInstanceAs (Decidable (x = y))
  | .val _, .poison => .isFalse id

/-- A mask of the low bits does not change a value that is not above it. -/
theorem and_low (x m : BitVec w) (low : m.toNat + 1 = 2 ^ (m.toNat.log2 + 1)) (h : x.toNat ≤ m.toNat) :
    x &&& m = x := by
  apply BitVec.eq_of_toNat_eq
  have : m.toNat = 2 ^ (m.toNat.log2 + 1) - 1 := by omega
  rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem ult_iff (x y : BitVec w) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
theorem ule_iff (x y : BitVec w) : x.ule y = true ↔ x.toNat ≤ y.toNat := by simp [BitVec.ule]

theorem masks_disjoint (x y m n : BitVec w) (h : m &&& n = 0#w) : (x &&& m) &&& (y &&& n) = 0#w := by
  have e : (x &&& m) &&& (y &&& n) = (x &&& y) &&& (m &&& n) := by
    ext i hi
    simp only [BitVec.getElem_and]
    cases x[i] <;> cases y[i] <;> cases m[i] <;> cases n[i] <;> rfl
  rw [e, h, BitVec.and_zero]

theorem masks_add (x y m n : BitVec w) (h : m &&& n = 0#w) :
    (x &&& m) + (y &&& n) = (x &&& m) ||| (y &&& n) :=
  BitVec.add_eq_or_of_and_eq_zero _ _ (masks_disjoint x y m n h)

/-- `y &&& (y - 1) = 0` holds for zero and for each power of two. Zero is not a divisor. -/
theorem umod_power (x y : BitVec w) (zero : y ≠ 0#w) (h : y &&& (y - 1#w) = 0#w) : x % y = x &&& (y - 1#w) := by
  have pos : y.toNat ≠ 0 := fun e => zero (BitVec.eq_of_toNat_eq (by simpa using e))
  have lt := y.isLt
  have one : 1 < 2 ^ w ∨ w = 0 := by
    by_cases z : w = 0
    · exact .inr z
    · exact .inl (Nat.one_lt_two_pow z)
  rcases one with one | rfl
  · have minus : (y - 1#w).toNat = y.toNat - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt one]
      have : 2 ^ w - 1 + y.toNat = 2 ^ w + (y.toNat - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have and_zero : y.toNat &&& (y.toNat - 1) = 0 := by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_and, minus, BitVec.toNat_ofNat, Nat.zero_mod] at this
    obtain ⟨k, power⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo pos).1 and_zero
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_and, minus, power, Nat.and_two_pow_sub_one_eq_mod]
  · exact absurd (BitVec.eq_of_toNat_eq (by omega)) zero

/-- Close one goal of `divisionCases` that needs a premise. -/
macro "factFold" : tactic => `(tactic| first
  | done
  | rfl
  | assumption
  | contradiction
  | exact masks_disjoint _ _ _ _ (by decide)
  | exact masks_add _ _ _ _ (by decide)
  | (exact umod_power _ _ (by assumption) (by assumption); done)
  | (simp only [ult_iff, ule_iff, BitVec.reduceToNat] at *; first
      | omega
      | (simp (disch := first | decide | (simp only [BitVec.reduceToNat]; omega)) only [and_low]; done))
  | divisionFold)

end GMIR.FactFolds
