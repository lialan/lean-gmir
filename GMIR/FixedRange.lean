import GMIR.FixedWide

/-! # The range of a fixed-point quotient in a standalone rewrite

LLVM gives `G_SDIVFIX` and `G_UDIVFIX` a result only if the quotient fits. The lowering theorems of
`GMIR/FixedWide.lean` have this as the premise `defined`. A standalone rewrite has no function that shows it, so
`integration/models.py` accepts only the forms below, for which no operand leaves the range. A zero divisor is
undefined behavior, which LLVM states, so it is not a question of the range. -/

namespace GMIR.FixedDivision

/-- The quotient without saturation has a result, if the divisor is not zero. -/
def Fits {w : Nat} (s : Bool) (scale : Nat) (x y : BitVec w) : Prop :=
  integer s y ≠ 0 → ∃ z, spec s false scale x y = some z

/-- The floor of a quotient of integers is not larger than the dividend, in absolute value. -/
theorem natAbs_fdiv_le (a b : Int) : (a.fdiv b).natAbs ≤ a.natAbs := by
  rcases Int.lt_trichotomy b 0 with h | h | h
  · have e : a.fdiv b = (-a) / (-b) := by
      rw [← Int.fdiv_eq_ediv_of_nonneg (-a) (by omega : 0 ≤ -b), Int.neg_fdiv_neg]
    rw [e]
    have := Int.natAbs_ediv_le_natAbs (-a) (-b)
    omega
  · simp [h]
  · rw [Int.fdiv_eq_ediv_of_nonneg a (by omega)]
    exact Int.natAbs_ediv_le_natAbs _ _

theorem fits_signed {w scale : Nat} {x y : BitVec w} (hw : 0 < w)
    (lo : -2^(w-1) ≤ (x.toInt * 2^scale).fdiv y.toInt) (hi : (x.toInt * 2^scale).fdiv y.toInt < 2^(w-1)) :
    Fits true scale x y := by
  intro nz
  have half : (↑(2^w : Nat) : Int) = 2^(w-1) * 2 := by
    rw [Int.natCast_pow, show (↑(2 : Nat) : Int) = 2 by rfl, ← Int.pow_succ, show (w - 1).succ = w by omega]
  have e : (BitVec.ofInt w ((x.toInt * 2^scale).fdiv y.toInt)).toInt = (x.toInt * 2^scale).fdiv y.toInt := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [integer, ite_true] at nz
  exact ⟨_, by simp only [spec, finish, integer, ite_true, Bool.false_eq_true, ite_false, nz, e]; rfl⟩

theorem fits_unsigned {w scale : Nat} {x y : BitVec w} (h : x.toNat * 2^scale < 2^w) : Fits false scale x y := by
  intro nz
  simp only [integer, Bool.false_eq_true, ite_false] at nz
  have q : ((x.toNat : Int) * 2^scale).fdiv (y.toNat : Int) = ((x.toNat * 2^scale / y.toNat : Nat) : Int) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), Int.natCast_ediv, Int.natCast_mul, Int.natCast_pow]
    rfl
  have small : x.toNat * 2^scale / y.toNat < 2^w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  have e : ((BitVec.ofInt w ((x.toNat * 2^scale / y.toNat : Nat) : Int)).toNat : Int) =
      ((x.toNat * 2^scale / y.toNat : Nat) : Int) := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact ⟨_, by simp only [spec, finish, integer, Bool.false_eq_true, ite_false, nz, q, e, ite_true]; rfl⟩

/-- Without fraction bits an unsigned quotient is not larger than its dividend. -/
theorem unsignedZeroFits (w : Nat) (x y : BitVec w) : Fits false 0 x y :=
  fits_unsigned (by simpa using x.isLt)

/-- Bounds on the scaled dividend, independent of the rounding direction. -/
theorem masked_bound (w scale : Nat) (s : Bool) (m : BitVec w)
    (h : 0 < w ∧ 0 ≤ integer s m ∧ integer s m * 2 ^ scale < 2 ^ (w - (if s then 1 else 0))) (x : BitVec w) :
    if s then ((x &&& m).toInt * 2 ^ scale).natAbs < 2 ^ (w - 1)
    else (x &&& m).toNat * 2 ^ scale < 2 ^ w := by
  obtain ⟨hw, pos, top⟩ := h
  have le : (x &&& m).toNat ≤ m.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  cases s
  · simp only [integer, Bool.false_eq_true, ite_false, Nat.sub_zero] at top
    simp only [Bool.false_eq_true, ite_false]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) ?_
    exact Int.ofNat_lt.mp (by simpa using top)
  · simp only [integer, ite_true] at pos top
    have bound : 2 * m.toNat < 2 ^ w := by
      rw [BitVec.toInt_eq_toNat_cond] at pos
      split at pos
      · assumption
      · have := m.isLt
        omega
    have small : m.toInt = (m.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left bound]
    have value : (x &&& m).toInt = ((x &&& m).toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
    have scaled : (x &&& m).toInt * 2 ^ scale ≤ m.toInt * 2 ^ scale := by
      rw [value, small]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.pow_nonneg (by decide))
    have low : 0 ≤ (x &&& m).toInt * 2 ^ scale := by
      rw [value]
      exact Int.mul_nonneg (by omega) (Int.pow_nonneg (by decide))
    simp only [ite_true]
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow]
    show (((x &&& m).toInt * 2 ^ scale).natAbs : Int) < 2 ^ (w - 1)
    omega

theorem signedExtend_bound (w narrow scale : Nat) (h : 1 < w ∧ 1 < narrow ∧ narrow + scale < w) (x : BitVec w) :
    (((x.setWidth narrow).signExtend w).toInt * 2 ^ scale).natAbs < 2 ^ (w - 1) := by
  have pos : (0 : Int) < 2 ^ scale := Int.pow_pos (by decide)
  have hl := Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt (x.setWidth narrow)) (Int.le_of_lt pos)
  have hu := Int.mul_lt_mul_of_pos_right (BitVec.toInt_lt (x := x.setWidth narrow)) pos
  rw [Int.neg_mul, ← Int.pow_add] at hl
  rw [← Int.pow_add] at hu
  have strict := Int.pow_lt_pow_of_lt (by decide : (1:Int) < 2) (show narrow - 1 + scale < w - 1 by omega)
  have e := BitVec.toInt_signExtend_of_le (x := x.setWidth narrow) (show narrow ≤ w by omega)
  rw [← e] at hl hu
  apply Int.ofNat_lt.mp
  rw [Int.natCast_pow]
  show ((((x.setWidth narrow).signExtend w).toInt * 2 ^ scale).natAbs : Int) < 2 ^ (w - 1)
  omega

private theorem fits_signed_of_bound {w scale : Nat} {x y : BitVec w} (hw : 0 < w)
    (h : (x.toInt * 2 ^ scale).natAbs < 2 ^ (w - 1)) : Fits true scale x y := by
  have bound : ((x.toInt * 2 ^ scale).natAbs : Int) < 2 ^ (w - 1) := by
    have := Int.ofNat_lt.mpr h
    rwa [Int.natCast_pow] at this
  have q := natAbs_fdiv_le (x.toInt * 2 ^ scale) y.toInt
  exact fits_signed hw (by omega) (by omega)

/-- The dividend has no bit outside the mask `m`, and the scaled mask fits. -/
theorem maskedFits (w scale : Nat) (s : Bool) (m : BitVec w)
    (h : 0 < w ∧ 0 ≤ integer s m ∧ integer s m * 2^scale < 2^(w - (if s then 1 else 0))) (x y : BitVec w) :
    Fits s scale (x &&& m) y := by
  have bound := masked_bound w scale s m h x
  cases s
  · exact fits_unsigned bound
  · exact fits_signed_of_bound h.1 bound

/-- A sign-extended dividend with one more free bit than `signedExtend` needs. Without this bit, the smallest dividend
    divided by -1 does not fit. -/
theorem signedExtendFits (w narrow scale : Nat) (h : 1 < w ∧ 1 < narrow ∧ narrow + scale < w) (x y : BitVec w) :
    Fits true scale ((x.setWidth narrow).signExtend w) y :=
  fits_signed_of_bound (by omega) (signedExtend_bound w narrow scale h x)

/-- A constant divisor that is a multiple of the scale, but not -1. -/
theorem signedConstantFits (w scale : Nat) (b d : BitVec w)
    (h : 1 < w ∧ b.toInt = d.toInt * 2^scale ∧ d.toInt ≠ -1) (x : BitVec w) : Fits true scale x b := by
  obtain ⟨hw, hb, one⟩ := h
  have pos : (0 : Int) < 2^scale := Int.pow_pos (by decide)
  have e : (x.toInt * 2^scale).fdiv b.toInt = x.toInt.fdiv d.toInt := by
    rw [hb, Int.mul_fdiv_mul_of_pos_left _ _ pos]
  have q := natAbs_fdiv_le x.toInt d.toInt
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have big : (0 : Int) < 2^(w-1) := Int.pow_pos (by decide)
  have ne : x.toInt.fdiv d.toInt ≠ 2^(w-1) := by
    intro c
    -- Only the smallest dividend has this absolute value, and only the divisor -1 gives it.
    have m : x.toInt = -2^(w-1) := by omega
    rcases Int.lt_trichotomy d.toInt 0 with n | n | n
    · have f : x.toInt.fdiv d.toInt = 2^(w-1) / (-d.toInt) := by
        rw [← Int.fdiv_eq_ediv_of_nonneg _ (by omega : 0 ≤ -d.toInt), ← Int.neg_fdiv_neg, m, Int.neg_neg]
      have := Int.ediv_lt_self_of_pos_of_ne_one big (by omega : -d.toInt ≠ 1)
      omega
    · simp [n] at c
      omega
    · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)] at c
      have := Int.ediv_neg_of_neg_of_pos (by omega : x.toInt < 0) n
      omega
  exact fits_signed (by omega) (by omega) (by omega)

/-- The condition of `signedExtendFits` is exact: with one bit less, this quotient has no result. -/
theorem signedExtendTooWide : spec true false 4 (((0x8#8).setWidth 4).signExtend 8) (-1) = none := by decide

/-- One divided by one at the scale 15 is 32768, which does not fit into 16 bits. -/
theorem halfwordOverflow : spec true false 15 (1#16) 1 = none := by decide

end GMIR.FixedDivision
