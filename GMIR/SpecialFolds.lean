import GMIR.Region

/-!
Proof steps for the scalar operations that LLVM lowers to a short sequence of basic operations (Phase 2.7, 27B01):
signed averages, saturating truncations, three-way comparisons, the count of sign bits and carry-less products.

The lemmas rewrite the lowered sequence to the definition of the operation. They are no part of a trusted statement:
the kernel checks each proof that uses them.
-/

namespace GMIR.SpecialFolds

variable {w v : Nat}

/-- A truncation keeps the exact signed value modulo `2 ^ v`. -/
theorem truncInt (h : v ≤ w) (x : BitVec w) : x.setWidth v = BitVec.ofInt v x.toInt := by
  apply BitVec.eq_of_toNat_eq
  have d : ((2 ^ v : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)
  have e : x.toInt % ((2 ^ v : Nat) : Int) = (x.toNat : Int) % ((2 ^ v : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, ← Int.emod_emod_of_dvd _ d, Int.bmod_emod, Int.emod_emod_of_dvd _ d]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, e, ← Int.natCast_emod, Int.toNat_natCast]

/-- The mask of the low `k` bits is a remainder. -/
theorem maskNat (k : Nat) (x m : BitVec w) (h : m.toNat = 2 ^ k - 1) : (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- LLVM complements a negative value with its copied sign bit before it counts the leading zeros. -/
theorem signFold (h : 0 < w) (x : BitVec w) : x ^^^ x.sshiftRight (w - 1) = if x.msb then ~~~x else x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have top : ¬ (i ≠ 0 ∧ w - 1 + i < w) := by omega
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_sshiftRight]
  have sign : (if w - 1 + i < w then x.getLsbD (w - 1 + i) else x.msb) = x.msb := by
    split
    · rw [show w - 1 + i = w - 1 by omega, BitVec.msb_eq_getLsbD_last]
    · rfl
  rw [sign]
  cases x.msb <;> simp [hi, Nat.not_le.mpr hi]

theorem signFold' (h : 0 < w) (x : BitVec w) : x.sshiftRight (w - 1) ^^^ x = if x.msb then ~~~x else x := by
  rw [BitVec.xor_comm, signFold h]

/-- The three orders of two numbers, with each comparison that a lowered three-way comparison can use. -/
theorem signedOrder (x y : BitVec w) :
    (x = y ∧ y.slt y = false ∧ y.sle y = true) ∨
    ((x == y) = false ∧ (y == x) = false ∧ x.slt y = true ∧ y.slt x = false ∧ x.sle y = true ∧ y.sle x = false) ∨
    ((x == y) = false ∧ (y == x) = false ∧ x.slt y = false ∧ y.slt x = true ∧ x.sle y = false ∧ y.sle x = true) := by
  simp only [BitVec.slt, BitVec.sle, beq_eq_false_iff_ne, ne_eq, ← BitVec.toInt_inj, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem unsignedOrder (x y : BitVec w) :
    (x = y ∧ y.ult y = false ∧ y.ule y = true) ∨
    ((x == y) = false ∧ (y == x) = false ∧ x.ult y = true ∧ y.ult x = false ∧ x.ule y = true ∧ y.ule x = false) ∨
    ((x == y) = false ∧ (y == x) = false ∧ x.ult y = false ∧ y.ult x = true ∧ x.ule y = false ∧ y.ule x = true) := by
  simp only [BitVec.ult, BitVec.ule, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

end GMIR.SpecialFolds
