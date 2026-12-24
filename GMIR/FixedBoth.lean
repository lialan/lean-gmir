import GMIR.FixedRange
import GMIR.InRange

/-! # The range of a standalone quotient and the range of a function claim

A standalone rewrite uses `FixedDivision.Fits`, which speaks about the floor of the quotient (GMIR/FixedRange.lean). A function
claim uses `FixOp.inRange`, which needs that the floor AND the ceiling fit (GMIR/InRange.lean), because LLVM permits both. The
two are not the same predicate: the floor of 15 / 2 at the scale 0 is 7 and fits into four signed bits, but the ceiling 8 does not.

* `fits_of_inRange`: the condition of a function claim is the stronger one.
* `unsignedZeroBoth`, `maskedBoth`, `signedExtendBoth`, `signedConstantBoth`: each form that `integration/models.py` accepts
  (`quotient_fits`) has a result in both directions. So a standalone claim has no operands that a function claim excludes. -/

namespace GMIR.FixedDivision

theorem readInt_eq (s : Bool) {w : Nat} (x : BitVec w) : readInt s x = integer s x := rfl

theorem fitsIn_iff {w : Nat} {s : Bool} {r : Int} : fitsIn w s r = true ↔ lowest w s ≤ r ∧ r ≤ highest w s := by
  simp [fitsIn]

/-- Each of the two neighbours of a quotient is not larger than the dividend, in absolute value. -/
theorem natAbs_round_le (up : Bool) (a b : Int) : (roundInt up a b).natAbs ≤ a.natAbs := by
  cases up
  · exact natAbs_fdiv_le a b
  · have := natAbs_fdiv_le (-a) b
    simp only [roundInt, ite_true]
    omega

/-- The quotient of a number that is not negative and a positive number is not negative, in each direction. -/
theorem round_nonneg (up : Bool) {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ roundInt up a b := by
  cases up
  · have := round_floor (n := a) hb
    have pos : 0 < (roundInt false a b + 1) * b := by rw [Int.add_mul]; omega
    have := Int.lt_of_mul_lt_mul_right (by simpa using pos : 0 * b < (roundInt false a b + 1) * b) (Int.le_of_lt hb)
    omega
  · have := round_ceil (n := a) hb
    have pos : 0 ≤ roundInt true a b * b := by omega
    exact Int.nonneg_of_mul_nonneg_left pos hb

/-- `Fits` holds if the floor fits. -/
theorem fits_of_floor {w scale : Nat} (hw : 0 < w) {s : Bool} {x y : BitVec w}
    (h : fitsIn w s (roundInt false (integer s x * 2 ^ scale) (integer s y)) = true) : Fits s scale x y := by
  obtain ⟨lo, hi⟩ := fitsIn_iff.1 h
  cases s
  · intro nz
    simp only [roundInt, lowest, highest, Bool.false_eq_true, ite_false] at lo hi
    refine ⟨BitVec.ofInt w ((integer false x * 2 ^ scale).fdiv (integer false y)), ?_⟩
    have e : ((BitVec.ofInt w ((integer false x * 2 ^ scale).fdiv (integer false y))).toNat : Int) =
        (integer false x * 2 ^ scale).fdiv (integer false y) := by
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos w; omega))]
      exact Int.emod_eq_of_lt lo (by rw [Int.natCast_pow]; exact Int.lt_of_le_sub_one hi)
    simp only [spec, finish, Bool.false_eq_true, ite_false, nz, e, ite_true]
  · simp only [roundInt, lowest, highest, integer, Bool.false_eq_true, ite_false, ite_true] at lo hi
    exact fits_signed hw lo (by omega)

/-- A function claim about a quotient without saturation has the condition of a standalone claim. -/
theorem fits_of_inRange {w scale : Nat} (hw : 0 < w) {s : Bool} {x y : BitVec w}
    (h : (⟨s, true, false⟩ : FixOp).inRange scale (.val x) (.val y) = true) : Fits s scale x y := by
  intro nz
  simp only [FixOp.inRange, FixOp.fitsBoth, FixOp.rounded, FixOp.ratio, readInt_eq, Bool.false_or, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ite_true] at h
  rcases h with h | h
  · exact absurd h nz
  · exact fits_of_floor hw h.1 nz

/-- Both directions of a quotient fit. -/
def Both {w : Nat} (s : Bool) (scale : Nat) (x y : BitVec w) : Prop :=
  (⟨s, true, false⟩ : FixOp).inRange scale (.val x) (.val y) = true

theorem both_of {w scale : Nat} {s : Bool} {x y : BitVec w}
    (h : integer s y ≠ 0 → ∀ up, fitsIn w s (roundInt up (integer s x * 2 ^ scale) (integer s y)) = true) : Both s scale x y := by
  simp only [Both, FixOp.inRange, FixOp.fitsBoth, FixOp.rounded, FixOp.ratio, readInt_eq, Bool.false_or, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ite_true]
  by_cases z : integer s y = 0
  · exact .inl z
  · exact .inr ⟨h z false, h z true⟩

theorem both_unsigned {w scale : Nat} {x y : BitVec w} (h : x.toNat * 2 ^ scale < 2 ^ w) : Both false scale x y := by
  apply both_of
  intro nz up
  have cast : ((x.toNat : Int) * 2 ^ scale) = ((x.toNat * 2 ^ scale : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]
    rfl
  have top : ((x.toNat * 2 ^ scale : Nat) : Int) < 2 ^ w := by
    have := Int.ofNat_lt.mpr h
    rwa [Int.natCast_pow] at this
  simp only [integer, Bool.false_eq_true, ite_false] at nz ⊢
  rw [cast]
  have low := round_nonneg up (Int.natCast_nonneg (x.toNat * 2 ^ scale)) (b := (y.toNat : Int)) (by omega)
  have high := natAbs_round_le up ((x.toNat * 2 ^ scale : Nat) : Int) (y.toNat : Int)
  rw [fitsIn_iff]
  simp only [lowest, highest, Bool.false_eq_true, ite_false]
  omega

theorem both_signed {w scale : Nat} {x y : BitVec w} (h : (x.toInt * 2 ^ scale).natAbs < 2 ^ (w - 1)) : Both true scale x y := by
  apply both_of
  intro _ up
  have q := natAbs_round_le up (x.toInt * 2 ^ scale) y.toInt
  have top : (((x.toInt * 2 ^ scale).natAbs : Nat) : Int) < 2 ^ (w - 1) := by
    have := Int.ofNat_lt.mpr h
    rwa [Int.natCast_pow] at this
  rw [fitsIn_iff]
  simp only [integer, lowest, highest, ite_true]
  omega

/-! ## The accepted forms -/

theorem unsignedZeroBoth (w : Nat) (x y : BitVec w) : Both false 0 x y :=
  both_unsigned (by simpa using x.isLt)

theorem maskedBoth (w scale : Nat) (s : Bool) (m : BitVec w)
    (h : 0 < w ∧ 0 ≤ integer s m ∧ integer s m * 2 ^ scale < 2 ^ (w - (if s then 1 else 0))) (x y : BitVec w) :
    Both s scale (x &&& m) y := by
  obtain ⟨hw, pos, top⟩ := h
  have le : (x &&& m).toNat ≤ m.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  cases s
  · simp only [integer, Bool.false_eq_true, ite_false, Nat.sub_zero] at top
    apply both_unsigned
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
    apply both_signed
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow]
    show (((x &&& m).toInt * 2 ^ scale).natAbs : Int) < 2 ^ (w - 1)
    omega

theorem signedExtendBoth (w narrow scale : Nat) (h : 1 < w ∧ 1 < narrow ∧ narrow + scale < w) (x y : BitVec w) :
    Both true scale ((x.setWidth narrow).signExtend w) y := by
  have pos : (0 : Int) < 2 ^ scale := Int.pow_pos (by decide)
  have hl := Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt (x.setWidth narrow)) (Int.le_of_lt pos)
  have hu := Int.mul_lt_mul_of_pos_right (BitVec.toInt_lt (x := x.setWidth narrow)) pos
  rw [Int.neg_mul, ← Int.pow_add] at hl
  rw [← Int.pow_add] at hu
  have strict := Int.pow_lt_pow_of_lt (by decide : (1:Int) < 2) (show narrow - 1 + scale < w - 1 by omega)
  have e := BitVec.toInt_signExtend_of_le (x := x.setWidth narrow) (show narrow ≤ w by omega)
  rw [← e] at hl hu
  apply both_signed
  apply Int.ofNat_lt.mp
  rw [Int.natCast_pow]
  show ((((x.setWidth narrow).signExtend w).toInt * 2 ^ scale).natAbs : Int) < 2 ^ (w - 1)
  omega

theorem signedConstantBoth (w scale : Nat) (b d : BitVec w)
    (h : 1 < w ∧ b.toInt = d.toInt * 2 ^ scale ∧ d.toInt ≠ -1) (x : BitVec w) : Both true scale x b := by
  obtain ⟨hw, hb, one⟩ := h
  have pos : (0 : Int) < 2 ^ scale := Int.pow_pos (by decide)
  apply both_of
  intro nz up
  simp only [integer, ite_true] at nz ⊢
  have e : roundInt up (x.toInt * 2 ^ scale) b.toInt = roundInt up x.toInt d.toInt := by
    cases up <;> simp only [roundInt, Bool.false_eq_true, ite_false, ite_true, hb, ← Int.neg_mul, Int.mul_fdiv_mul_of_pos_left _ _ pos]
  have nd : d.toInt ≠ 0 := by
    intro c
    rw [c, Int.zero_mul] at hb
    exact nz hb
  rw [e, fitsIn_iff]
  simp only [lowest, highest, ite_true]
  have q := natAbs_round_le up x.toInt d.toInt
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  have two : (2 : Int) ≤ 2 ^ (w - 1) := by
    have := Int.pow_lt_pow_of_lt (by decide : (1 : Int) < 2) (show 0 < w - 1 by omega)
    simp only [Int.pow_zero] at this
    omega
  have ne : roundInt up x.toInt d.toInt ≠ 2 ^ (w - 1) := by
    intro c
    generalize (2 : Int) ^ (w - 1) = t at *
    have m : x.toInt = -t := by omega
    -- The result differs from the exact quotient by less than one unit, so `t * |d + 1| < |d|`.
    have near := (within_unit (n := x.toInt) nd t).2 (by cases up <;> simp_all)
    rw [m, show t * d.toInt - -t = t * (d.toInt + 1) by rw [Int.mul_add]; omega, Int.natAbs_mul] at near
    have : 2 * (d.toInt + 1).natAbs ≤ t.natAbs * (d.toInt + 1).natAbs := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

/-- The two predicates differ: the floor 7 fits into four signed bits, and the ceiling 8 does not. -/
theorem fits_is_weaker : fitsIn 4 true (roundInt false 15 2) = true ∧ fitsIn 4 true (roundInt true 15 2) = false := by decide

end GMIR.FixedDivision
