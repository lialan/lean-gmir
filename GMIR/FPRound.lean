import GMIR.FPRoundTrip

/-!
Values that a format has exactly (Phase 2.9, C1: 29C01, 29C06, 29C07).

`FloatingFold` counts a magnitude in least subnormals. `Fits v n` says that `n` of
them have no bit below the significand of the format of width `v`. Then `pack`
does not round (`pack_fits`), and `units` gives `n` back (`units_pattern`). Each
finite value fits its own format (`units_fits`). `resize_trip` follows for each
pair of formats: a conversion that does not round has an inverse.
-/

namespace GMIR.FPRound
open FloatingFold FPBits

/-- The low bits of `n` that the significand does not hold. -/
def drop (v n : Nat) : Nat := n.log2 - fraction v

def Fits (v n : Nat) : Prop := 2 ^ drop v n ∣ n

/-- The magnitude pattern of `n` least subnormals. -/
def pattern (v n : Nat) : Nat := drop v n * hidden v + n / 2 ^ drop v n

theorem hidden_pos (v : Nat) : 0 < hidden v := Nat.two_pow_pos _

theorem pack_fits {v n b : Nat} (neg : Bool) (pos : 0 < b) (fit : Fits v n) (lt : pattern v n < infinity v) :
    (pack v 1 neg (n * b) b).1 = withSign neg (pattern v n) := by
  have q : n * b / b = n := Nat.mul_div_cancel _ pos
  have dv : n * b / (b <<< drop v n) = n / 2 ^ drop v n := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm n b]; exact Nat.mul_div_mul_left _ _ pos
  have md : n * b % (b <<< drop v n) = 0 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm n b, Nat.mul_mod_mul_left, Nat.mod_eq_zero_of_dvd fit, Nat.mul_zero]
  have no : ¬ pattern v n ≥ infinity v := by omega
  unfold pattern at no ⊢
  unfold drop at dv md no ⊢
  simp only [pack, q, roundQuotient, dv, md, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false,
    ite_eq_right no]

theorem log2_scaled {k F : Nat} (j : Nat) (lo : 2 ^ F ≤ k) (hi : k < 2 * 2 ^ F) : (k * 2 ^ j).log2 = F + j := by
  have p := Nat.two_pow_pos j
  have p' := Nat.two_pow_pos F
  rw [Nat.log2_eq_iff (Nat.ne_of_gt (Nat.mul_pos (by omega) p))]
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ lo
  · rw [show 2 ^ (F + j + 1) = 2 * 2 ^ F * 2 ^ j by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right hi p

/-- A significand and an exponent step. -/
theorem pattern_form {v n : Nat} (fit : Fits v n) : ∃ j k, n = k * 2 ^ j ∧ pattern v n = j * hidden v + k ∧
    k < 2 * hidden v ∧ (j = 0 ∨ hidden v ≤ k) := by
  refine ⟨drop v n, n / 2 ^ drop v n, (Nat.div_mul_cancel fit).symm, rfl, ?_, ?_⟩
  · by_cases z : n = 0
    · subst z; simp; exact hidden_pos v
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      refine Nat.lt_of_lt_of_le Nat.lt_log2_self ?_
      rw [hidden, ← Nat.pow_succ', ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold drop; omega)
  · by_cases z : drop v n = 0
    · exact .inl z
    · right
      have nz : n ≠ 0 := by rintro rfl; simp [drop] at z
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), hidden, ← Nat.pow_add]
      refine Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.log2_self_le nz)
      unfold drop at z ⊢; omega

/-- A short significand fits with each exponent step. -/
theorem fits_scaled {v k : Nat} (e : Nat) (lt : k < 2 * hidden v) : Fits v (k * 2 ^ e) := by
  by_cases z : k = 0
  · subst z; exact ⟨0, by simp⟩
  · have l : k.log2 < fraction v + 1 := (Nat.log2_lt z).2 (by rw [Nat.pow_succ']; exact lt)
    have s := log2_scaled e (Nat.log2_self_le z) (by rw [← Nat.pow_succ']; exact Nat.lt_log2_self)
    unfold Fits drop
    rw [s]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)

/-- The size of a pattern, from the bits of the number. -/
theorem pattern_lt {v n b : Nat} (fit : Fits v n) (lt : n < 2 ^ b) : pattern v n < (b - 1 - fraction v + 2) * hidden v := by
  obtain ⟨_, _, _, _, _, _⟩ := pattern_form fit
  have k : n / 2 ^ drop v n < 2 * hidden v := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    refine Nat.lt_of_lt_of_le Nat.lt_log2_self ?_
    rw [hidden, ← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold drop; omega)
  have d : drop v n ≤ b - 1 - fraction v := by
    by_cases z : n = 0
    · subst z; simp [drop]
    · have := (Nat.log2_lt z).2 lt
      unfold drop; omega
  unfold pattern
  have := Nat.mul_le_mul_right (hidden v) d
  rw [Nat.add_mul]
  omega

/-! ## Patterns with a sign -/

theorem infinity_lt (v : Nat) {n : Nat} (lt : n < infinity v) : n < 2 ^ (v - 1) :=
  Nat.lt_of_lt_of_le lt (Nat.sub_le _ _)

theorem two_top {v : Nat} (pos : 0 < v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  rw [← Nat.pow_succ', show (v - 1).succ = v by omega]

theorem withSign_value {v n : Nat} (pos : 0 < v) (neg : Bool) (lt : n < 2 ^ (v - 1)) :
    (withSign neg n : BitVec v).toNat = if neg then n + 2 ^ (v - 1) else n := by
  rw [withSign_nat, Nat.mod_eq_of_lt]
  rw [two_top pos]
  split <;> omega

theorem withSign_magnitude {v n : Nat} (pos : 0 < v) (neg : Bool) (lt : n < 2 ^ (v - 1)) :
    magnitude (withSign neg n : BitVec v) = n := by
  rw [magnitude, withSign_value pos neg lt]
  split
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  · exact Nat.mod_eq_of_lt lt

theorem withSign_msb {v n : Nat} (pos : 0 < v) (neg : Bool) (lt : n < 2 ^ (v - 1)) :
    (withSign neg n : BitVec v).msb = neg := by
  rw [BitVec.msb_eq_decide, withSign_value pos neg lt]
  cases neg <;> simp <;> omega

theorem withSign_self {v : Nat} (pos : 0 < v) (x : BitVec v) : withSign x.msb (magnitude x) = x := by
  apply BitVec.eq_of_toNat_eq
  have lt : magnitude x < 2 ^ (v - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have t := x.isLt
  rw [two_top pos] at t
  rw [withSign_value pos _ lt, BitVec.msb_eq_decide, magnitude]
  by_cases h : 2 ^ (v - 1) ≤ x.toNat
  · simp only [h, decide_true, ite_true]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact Nat.mod_eq_of_lt (by omega)

theorem nan_iff {v : Nat} (x : BitVec v) : nan x = decide (infinity v < magnitude x) := by
  rw [nan, decide_eq_decide]
  show classBit x ≤ 2 ↔ 2 ^ (v - 1) - 2 ^ fraction v < magnitude x
  unfold classBit fraction
  dsimp only
  repeat' split
  all_goals simp_all
  all_goals omega

/-- The value of a pattern of a value that fits. -/
theorem units_pattern {v n : Nat} (pos : 0 < v) (neg : Bool) (fit : Fits v n) (lt : pattern v n < infinity v) :
    units (withSign neg (pattern v n) : BitVec v) = n := by
  have m := withSign_magnitude pos neg (infinity_lt v lt)
  obtain ⟨j, k, e, p, hi, lo⟩ := pattern_form fit
  have hp := hidden_pos v
  rw [p] at m
  rw [units, p]
  simp only [m]
  by_cases s : j * hidden v + k < hidden v
  · have : j = 0 := by
      rcases lo with z | z
      · exact z
      · omega
    subst this
    simp only [s, ite_true]
    simpa using e.symm
  · have ge : hidden v ≤ k := by
      rcases lo with z | z
      · subst z; omega
      · exact z
    have d : (j * hidden v + k) / hidden v = j + 1 := by
      rw [show j * hidden v + k = hidden v * (j + 1) + (k - hidden v) by rw [Nat.mul_succ, Nat.mul_comm j]; omega,
        Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have r : (j * hidden v + k) % hidden v = k - hidden v := by
      rw [show j * hidden v + k = hidden v * (j + 1) + (k - hidden v) by rw [Nat.mul_succ, Nat.mul_comm j]; omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [s, ite_false, d, r, Nat.add_sub_cancel, Nat.shiftLeft_eq]
    rw [e, show hidden v + (k - hidden v) = k by omega]

/-- Each finite pattern has a value that fits its format, and it is the pattern of that value. -/
theorem units_fits {w : Nat} (x : BitVec w) : Fits w (units x) ∧ pattern w (units x) = magnitude x := by
  have hp := hidden_pos w
  by_cases s : magnitude x < hidden w
  · have u : units x = magnitude x := by simp only [units, s, ite_true]
    have d : drop w (magnitude x) = 0 := by
      by_cases z : magnitude x = 0
      · rw [z]; simp [drop]
      · have := (Nat.log2_lt z).2 s
        unfold drop; omega
    rw [u]
    refine ⟨by rw [Fits, d]; exact Nat.one_dvd _, ?_⟩
    rw [pattern, d]; simp
  · have ge : 1 ≤ magnitude x / hidden w := (Nat.one_le_div_iff hp).2 (by omega)
    have lt : magnitude x % hidden w < hidden w := Nat.mod_lt _ hp
    have u : units x = (hidden w + magnitude x % hidden w) * 2 ^ (magnitude x / hidden w - 1) := by
      simp only [units, s, ite_false, Nat.shiftLeft_eq]
    have d : drop w (units x) = magnitude x / hidden w - 1 := by
      have l : ((hidden w + magnitude x % hidden w) * 2 ^ (magnitude x / hidden w - 1)).log2 =
          fraction w + (magnitude x / hidden w - 1) :=
        log2_scaled _ (Nat.le_add_right _ _) (by show _ < 2 * hidden w; omega)
      rw [u, drop, l]
      omega
    refine ⟨by rw [u]; exact fits_scaled _ (by omega), ?_⟩
    rw [pattern, d, u, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.sub_mul, Nat.one_mul]
    have := Nat.div_add_mod (magnitude x) (hidden w)
    have := Nat.mul_le_mul_right (hidden w) ge
    rw [Nat.mul_comm (hidden w)] at *
    omega

/-! ## Two conversions -/

/-- `n` is the value of `x` in least subnormals of the wider format. -/
theorem resize_fits {w v d : Nat} {x : BitVec w} (sc : scale v = 2 ^ d * scale w) (fin : magnitude x < infinity w)
    (fit : Fits v (units x * 2 ^ d)) (lt : pattern v (units x * 2 ^ d) < infinity v) :
    resize v x = withSign x.msb (pattern v (units x * 2 ^ d)) := by
  have n : nan x = false := by rw [nan_iff]; simp; omega
  have i : inf x = false := by rw [inf]; simp; omega
  rw [resize, n, i, sc, ← Nat.mul_assoc]
  exact pack_fits _ (Nat.two_pow_pos _) fit lt

/-- 29C01: a conversion without rounding, then the conversion back. -/
theorem resize_trip {w v d : Nat} {x : BitVec w} (wp : 0 < w) (vp : 0 < v) (sc : scale v = 2 ^ d * scale w)
    (fin : magnitude x < infinity w) (fit : Fits v (units x * 2 ^ d)) (lt : pattern v (units x * 2 ^ d) < infinity v) :
    resize w (resize v x) = x := by
  rw [resize_fits sc fin fit lt]
  have m := withSign_magnitude vp x.msb (infinity_lt v lt)
  have n : nan (withSign x.msb (pattern v (units x * 2 ^ d)) : BitVec v) = false := by rw [nan_iff, m]; simp; omega
  have i : inf (withSign x.msb (pattern v (units x * 2 ^ d)) : BitVec v) = false := by rw [inf, m]; simp; omega
  obtain ⟨own, self⟩ := units_fits x
  rw [resize, n, i, units_pattern vp _ fit lt, withSign_msb vp _ (infinity_lt v lt), Nat.mul_assoc, ← sc]
  show (pack w 1 x.msb (units x * scale v) (scale v)).1 = x
  rw [pack_fits (b := scale v) _ (Nat.two_pow_pos _) own (by rw [self]; exact fin), self, withSign_self wp]

/-- The bits of a finite value, in least subnormals. -/
theorem units_lt {w b : Nat} {x : BitVec w} (fin : magnitude x < infinity w)
    (size : infinity w / hidden w + fraction w ≤ b) : units x < 2 ^ b := by
  have hp := hidden_pos w
  have le : magnitude x / hidden w ≤ infinity w / hidden w := Nat.div_le_div_right (by omega)
  have lt : magnitude x % hidden w < hidden w := Nat.mod_lt _ hp
  by_cases s : magnitude x < hidden w
  · simp only [units, s, ite_true]
    exact Nat.lt_of_lt_of_le s (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_left _ _) size))
  · have ge : 1 ≤ magnitude x / hidden w := (Nat.one_le_div_iff hp).2 (by omega)
    simp only [units, s, ite_false, Nat.shiftLeft_eq]
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show _ < 2 * hidden w by omega) (Nat.two_pow_pos _)) ?_
    rw [hidden, ← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold hidden at *; omega)

/-- Each finite value of the narrow format is a value of the wide one. -/
theorem widen_fits {w v d b : Nat} {x : BitVec w} (fin : magnitude x < infinity w) (frac : fraction w ≤ fraction v)
    (size : infinity w / hidden w + fraction w ≤ b)
    (room : (b + d - 1 - fraction v + 2) * hidden v ≤ infinity v) :
    Fits v (units x * 2 ^ d) ∧ pattern v (units x * 2 ^ d) < infinity v := by
  obtain ⟨j, k, e, _, hi, _⟩ := pattern_form (units_fits x).1
  have fit : Fits v (units x * 2 ^ d) := by
    rw [e, Nat.mul_assoc, ← Nat.pow_add]
    refine fits_scaled _ (Nat.lt_of_lt_of_le hi ?_)
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) frac)
  refine ⟨fit, Nat.lt_of_lt_of_le (pattern_lt fit (b := b + d) ?_) room⟩
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (units_lt fin size) (Nat.two_pow_pos _)

/-- 29C01 for all finite values of a pair of formats. The conditions are numbers. -/
theorem widen_trip {w v : Nat} (d b : Nat) {x : BitVec w} (wp : 0 < w) (vp : 0 < v) (sc : scale v = 2 ^ d * scale w)
    (fin : magnitude x < infinity w) (frac : fraction w ≤ fraction v) (size : infinity w / hidden w + fraction w ≤ b)
    (room : (b + d - 1 - fraction v + 2) * hidden v ≤ infinity v) : resize w (resize v x) = x :=
  resize_trip wp vp sc fin (widen_fits fin frac size room).1 (widen_fits fin frac size room).2

theorem trip_16_32 {x : BitVec 16} (fin : magnitude x < infinity 16) : resize 16 (resize 32 x) = x :=
  widen_trip 125 41 (by decide) (by decide) (by decide +kernel) fin (by decide) (by decide +kernel) (by decide +kernel)
theorem trip_16_64 {x : BitVec 16} (fin : magnitude x < infinity 16) : resize 16 (resize 64 x) = x :=
  widen_trip 1050 41 (by decide) (by decide) (by decide +kernel) fin (by decide) (by decide +kernel) (by decide +kernel)
theorem trip_32_64 {x : BitVec 32} (fin : magnitude x < infinity 32) : resize 32 (resize 64 x) = x :=
  widen_trip 925 278 (by decide) (by decide) (by decide +kernel) fin (by decide) (by decide +kernel) (by decide +kernel)

end GMIR.FPRound
