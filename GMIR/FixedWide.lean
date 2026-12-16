import GMIR.FixedDivision

namespace GMIR.FixedDivision

/-- The signed correction uses the sign of the XOR, after a truncating
    division and remainder. The decrement is performed in i64. -/
def floor64 (a b : BitVec 64) :=
  let q := a.sdiv b
  let r := a.srem b
  if r ≠ 0 ∧ (r ^^^ b).toInt < 0 then q - 1 else q

private theorem floor64_eq (a b : BitVec 64) (lo : -2^40 ≤ a.toInt)
    (hi : a.toInt < 2^40) (nz : b.toInt ≠ 0) :
    (floor64 a b).toInt = a.toInt.fdiv b.toInt := by
  have hn : a ≠ BitVec.intMin 64 := by
    intro h
    rw [h, BitVec.toInt_intMin] at lo
    omega
  have hq := BitVec.toInt_sdiv_of_ne_or_ne a b (Or.inl hn)
  have hr : a.srem b ≠ 0 ↔ a.toInt.tmod b.toInt ≠ 0 := by
    rw [← BitVec.toInt_srem, Ne, Ne, ← BitVec.toInt_inj]
    simp
  have habs := Nat.div_le_self a.toInt.natAbs b.toInt.natAbs
  have bound : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by
    rw [Int.natAbs_tdiv]
    exact habs
  rw [← floorAdjust _ _ nz]
  dsimp only [floor64, adjust]
  simp only [hr, xorSign, BitVec.toInt_srem]
  split
  · rw [BitVec.toInt_sub, hq, show (1 : BitVec 64).toInt = 1 by decide]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · exact hq

/-- The scale-eight widening path in the i32 legalizer test. The source
    excludes zero divisors and non-saturating out-of-range quotients. -/
theorem widen32 (s saturate : Bool) (x y : BitVec 32) :
    spec s saturate 8 x y =
      if integer s y = 0 then none else
        finish 32 s saturate (if s then
          (floor64 (x.signExtend 64 <<< 8) (y.signExtend 64)).toInt
        else (((x.setWidth 64 <<< 8) / y.setWidth 64).toNat : Int)) := by
  cases s
  · simp only [spec, integer, Bool.false_eq_true, ite_false, BitVec.toNat_udiv,
      BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show x.toNat * 2^8 < 2^64 by omega)]
    rw [Int.fdiv_eq_tdiv_of_nonneg (by omega) (by omega)]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    simp
  · simp only [spec, integer, ite_true]
    split
    · rfl
    · rename_i h
      have hl := BitVec.le_toInt x
      have hu := BitVec.toInt_lt (x := x)
      have ha : (x.signExtend 64 <<< 8).toInt = x.toInt * 2^8 := by
        rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul,
          BitVec.toInt_signExtend_of_le (by decide), show (BitVec.twoPow 64 8).toInt = 2^8 by decide]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      have hb := BitVec.toInt_signExtend_of_le (x := y) (by decide : 32 ≤ 64)
      rw [floor64_eq _ _ (by omega) (by omega) (by omega), ha, hb]

/-- Only defined source executions constrain the widened result. The
    non-saturating target truncates even for out-of-range quotients. -/
theorem lower32 (s saturate : Bool) (x y z : BitVec 32)
    (defined : spec s saturate 8 x y = some z) :
    let q := if s then (floor64 (x.signExtend 64 <<< 8) (y.signExtend 64)).toInt
             else (((x.setWidth 64 <<< 8) / y.setWidth 64).toNat : Int)
    (if saturate then sat 32 s q else BitVec.ofInt 32 q) = z := by
  rw [widen32] at defined
  unfold finish at defined
  dsimp only
  split at defined
  · contradiction
  · cases saturate <;> simp at defined ⊢ <;> grind

/-- The narrow path splits the scale between an exact left shift and
    an exact right shift. The caller must also ensure the machine
    quotient is representable before using a non-saturating divide. -/
theorem splitScale (a b : Int) (l r : Nat) (exactDiv : (2:Int)^r ∣ b) :
    (a * 2^(l+r)).fdiv b = (a * 2^l).fdiv (b / 2^r) := by
  rw [Int.pow_add, ← Int.mul_assoc]
  conv => lhs; arg 2; rw [← Int.ediv_mul_cancel exactDiv]
  exact Int.mul_fdiv_mul_of_pos_left _ _ (Int.pow_pos (by decide))

theorem truncationWrong :
    floor64 (-256) 3 ≠ (-256 : BitVec 64).sdiv 3 := by decide

end GMIR.FixedDivision
