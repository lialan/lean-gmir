import GMIR.FPArith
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

/-!
Rounding to nearest, ties to even (Phase 2.9, A3, 29A04 and 29A09).

* `round_nearest`: no pattern of the format is nearer to the exact value.
* `round_even`: if two values are equally near, the result has an even pattern.
* `castValue_round`: each conversion of a finite value is exactly one such rounding.

The exact magnitude is `a / b`, in units of the least subnormal of the result format.
`FPFormat.round` limits the result to the infinity. The two theorems are about the
result before that limit, as IEEE 754 defines an overflow.
-/

namespace GMIR
open RegionCore

/-- The distance of two natural numbers. -/
def dist (x y : Nat) : Nat := (x - y) + (y - x)

/-! ## The rounded quotient -/

theorem roundQuotient_spec (neg : Bool) {a d : Nat} (pos : 0 < d) :
    (FloatingFold.roundQuotient 1 neg a d = a / d ∧ 2 * (a % d) ≤ d ∨
      FloatingFold.roundQuotient 1 neg a d = a / d + 1 ∧ d ≤ 2 * (a % d)) ∧
    (2 * (a % d) = d → FloatingFold.roundQuotient 1 neg a d % 2 = 0) := by
  have lt := Nat.mod_lt a pos
  simp only [FloatingFold.roundQuotient]
  generalize a / d = k
  generalize a % d = r at lt
  split
  · next h =>
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.reduceBEq, Bool.false_eq_true, false_or] at h
    omega
  · next h =>
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.reduceBEq, Bool.false_eq_true, false_or] at h
    omega

/-- No multiple of `d` is nearer to `a`. -/
theorem roundQuotient_closest (neg : Bool) {a d : Nat} (pos : 0 < d) (t : Nat) :
    dist (FloatingFold.roundQuotient 1 neg a d * d) a ≤ dist (t * d) a := by
  have s := (roundQuotient_spec neg (a := a) pos).1
  have lt := Nat.mod_lt a pos
  have da : a / d * d + a % d = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a d
  generalize FloatingFold.roundQuotient 1 neg a d = q at s
  generalize a / d = k at s da
  have up : (k + 1) * d = k * d + d := Nat.succ_mul k d
  have side : t * d ≤ k * d ∨ (k + 1) * d ≤ t * d := by
    rcases Nat.lt_or_ge t (k + 1) with h | h
    · exact .inl (Nat.mul_le_mul_right d (Nat.le_of_lt_succ h))
    · exact .inr (Nat.mul_le_mul_right d h)
  simp only [dist]
  rcases s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- Two different multiples of `d` that are equally near. -/
theorem roundQuotient_tie (neg : Bool) {a d t : Nat} (pos : 0 < d)
    (ne : t * d ≠ FloatingFold.roundQuotient 1 neg a d * d)
    (same : dist (t * d) a = dist (FloatingFold.roundQuotient 1 neg a d * d) a) :
    FloatingFold.roundQuotient 1 neg a d % 2 = 0 := by
  obtain ⟨s, even⟩ := roundQuotient_spec neg (a := a) pos
  apply even
  have lt := Nat.mod_lt a pos
  have da : a / d * d + a % d = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a d
  generalize FloatingFold.roundQuotient 1 neg a d = q at s ne same
  generalize a / d = k at s da
  have up : (k + 1) * d = k * d + d := Nat.succ_mul k d
  have side : t * d = k * d ∨ t * d = (k + 1) * d ∨ t * d + d ≤ k * d ∨ (k + 1) * d + d ≤ t * d := by
    rcases Nat.lt_trichotomy t k with h | h | h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      exact .inr (.inr (.inl this))
    · exact .inl (by rw [h])
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with g | g
      · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at this
        exact .inr (.inr (.inr this))
      · exact .inr (.inl (by rw [← g]))
  simp only [dist] at same
  rcases s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

theorem roundQuotient_scale (neg : Bool) (a d : Nat) {c : Nat} (pos : 0 < c) :
    FloatingFold.roundQuotient 1 neg (a * c) (d * c) = FloatingFold.roundQuotient 1 neg a d := by
  have q : a * c / (d * c) = a / d := Nat.mul_div_mul_right a d pos
  have r : a * c % (d * c) = a % d * c := Nat.mul_mod_mul_right c a d
  have zero : a % d * c = 0 ↔ a % d = 0 := by
    rw [Nat.mul_eq_zero]; exact ⟨fun h => h.resolve_right (by omega), .inl⟩
  have gt : 2 * (a % d * c) > d * c ↔ 2 * (a % d) > d := by
    rw [← Nat.mul_assoc]; exact ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h pos⟩
  have eq : 2 * (a % d * c) = d * c ↔ 2 * (a % d) = d := by
    rw [← Nat.mul_assoc]; exact ⟨fun h => Nat.eq_of_mul_eq_mul_right pos h, fun h => by rw [h]⟩
  have zero' : (a % d * c != 0) = (a % d != 0) := by rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, zero]
  have eq' : (2 * (a % d * c) == d * c) = (2 * (a % d) == d) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, eq]
  simp only [FloatingFold.roundQuotient, q, r, zero', eq', gt]

namespace FPFormat

/-! ## The values of the patterns -/

/-- The value of a pattern without its sign, in least subnormals. -/
def magUnits (f : FPFormat) (m : Nat) : Nat :=
  if m < 2 ^ f.frac then m else (2 ^ f.frac + m % 2 ^ f.frac) * 2 ^ (m / 2 ^ f.frac - 1)

theorem units_mag {f : FPFormat} (h : f ∈ all) (x : Nat) : f.units x = f.magUnits (x % 2 ^ (f.width - 1)) := by
  have p : f.exponent x = x % 2 ^ (f.width - 1) / 2 ^ f.frac ∧ f.fraction x = x % 2 ^ (f.width - 1) % 2 ^ f.frac := by
    simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp only [half, bfloat, single, double, exponent, fraction, Nat.reducePow, Nat.reduceSub] <;> omega
  have pos : 0 < 2 ^ f.frac := Nat.two_pow_pos _
  rw [units, magUnits, p.1, p.2]
  generalize x % 2 ^ (f.width - 1) = m
  by_cases c : m < 2 ^ f.frac
  · rw [ite_eq_left (Nat.div_eq_of_lt c), ite_eq_left c, Nat.mod_eq_of_lt c]
  · have : m / 2 ^ f.frac ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_not_lt c) pos
      omega
    rw [ite_eq_right this, ite_eq_right c]

/-- The value of `s * hidden + q`, where `q` can have carried into the exponent. -/
theorem magUnits_bits (f : FPFormat) {s q : Nat} (lo : s = 0 ∨ 2 ^ f.frac ≤ q) (hi : q ≤ 2 * 2 ^ f.frac) :
    f.magUnits (s * 2 ^ f.frac + q) = q * 2 ^ s := by
  have pos : 0 < 2 ^ f.frac := Nat.two_pow_pos _
  rw [magUnits]
  generalize 2 ^ f.frac = h at lo hi pos
  by_cases small : q < h
  · have z : s = 0 := by omega
    subst z
    rw [ite_eq_left (by omega)]
    simp
  · have ge : ¬ s * h + q < h := by omega
    rw [ite_eq_right ge]
    by_cases top : q = 2 * h
    · have e : s * h + q = h * (s + 2) := by rw [top, Nat.mul_add, Nat.mul_comm s h, Nat.mul_comm 2 h]
      rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ pos, top, Nat.add_zero,
        show s + 2 - 1 = s + 1 by omega, Nat.pow_succ]
      ac_rfl
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
      have lt : r < h := by omega
      have e : s * h + (h + r) = h * (s + 1) + r := by rw [Nat.mul_add, Nat.mul_comm s h, Nat.mul_one, Nat.add_assoc]
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.add_zero,
        Nat.add_sub_cancel]

/-- Each value is a multiple of `2^s`, or it is less than each value with a larger exponent. -/
theorem magUnits_step (f : FPFormat) (m s : Nat) :
    (∃ t, f.magUnits m = t * 2 ^ s) ∨ f.magUnits m < 2 ^ f.frac * 2 ^ s := by
  have pos : 0 < 2 ^ f.frac := Nat.two_pow_pos _
  have ps : 0 < 2 ^ s := Nat.two_pow_pos _
  rw [magUnits]
  split
  · next c =>
    exact .inr (Nat.lt_of_lt_of_le c (Nat.le_mul_of_pos_right _ ps))
  · have lt := Nat.mod_lt m pos
    generalize m / 2 ^ f.frac - 1 = e
    by_cases c : s ≤ e
    · refine .inl ⟨(2 ^ f.frac + m % 2 ^ f.frac) * 2 ^ (e - s), ?_⟩
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel c]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le c)
      have a : (2 ^ f.frac + m % 2 ^ f.frac) * 2 ^ e < 2 * 2 ^ f.frac * 2 ^ e :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      have b : 2 * 2 ^ f.frac * 2 ^ e ≤ 2 ^ f.frac * 2 ^ (e + k + 1) := by
        have : 2 * 2 ^ f.frac * 2 ^ e = 2 ^ f.frac * 2 ^ (e + 1) := by rw [Nat.pow_succ]; ac_rfl
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      exact .inr (Nat.lt_of_lt_of_le a b)

/-! ## One rounding -/

/-- The pattern without the sign and before the limit to the infinity. -/
def roundBits (f : FPFormat) (neg : Bool) (a b : Nat) : Nat :=
  ((a / b).log2 - f.frac) * 2 ^ f.frac +
    FloatingFold.roundQuotient 1 neg a (b <<< ((a / b).log2 - f.frac))

theorem round_eq (f : FPFormat) (neg : Bool) (a b : Nat) :
    f.round neg a b = (if neg then 2 ^ (f.width - 1) else 0) + min (f.roundBits neg a b) (f.top * 2 ^ f.frac) := rfl

/-- The parts of a rounding: the exponent step `s` and the rounded significand `q`. -/
theorem roundBits_parts (f : FPFormat) (neg : Bool) {a b : Nat} (pos : 0 < b) :
    ∃ s q, f.roundBits neg a b = s * 2 ^ f.frac + q ∧ 0 < b * 2 ^ s ∧
      q = FloatingFold.roundQuotient 1 neg a (b * 2 ^ s) ∧ f.magUnits (f.roundBits neg a b) = q * 2 ^ s ∧
      (s = 0 ∨ 2 ^ f.frac * (b * 2 ^ s) ≤ a) := by
  let s := (a / b).log2 - f.frac
  have ps : 0 < 2 ^ s := Nat.two_pow_pos _
  have dp : 0 < b * 2 ^ s := Nat.mul_pos pos ps
  have dd : a / (b * 2 ^ s) = a / b / 2 ^ s := (Nat.div_div_eq_div_mul a b (2 ^ s)).symm
  have size : (s = 0 ∨ 2 ^ f.frac ≤ a / (b * 2 ^ s)) ∧ a / (b * 2 ^ s) < 2 * 2 ^ f.frac := by
    rw [dd]
    by_cases z : a / b = 0
    · have : 0 < 2 ^ f.frac := Nat.two_pow_pos _
      refine ⟨.inl ?_, by rw [z, Nat.zero_div]; omega⟩
      show (a / b).log2 - f.frac = 0
      rw [z]; simp
    · have lo : 2 ^ (a / b).log2 ≤ a / b := Nat.log2_self_le z
      have hi : a / b < 2 ^ ((a / b).log2 + 1) := Nat.lt_log2_self
      by_cases c : (a / b).log2 ≤ f.frac
      · have e : s = 0 := by show (a / b).log2 - f.frac = 0; omega
        refine ⟨.inl e, ?_⟩
        rw [e, Nat.pow_zero, Nat.div_one]
        refine Nat.lt_of_lt_of_le hi ?_
        rw [Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · have e : (a / b).log2 = f.frac + s := by show _ = f.frac + ((a / b).log2 - f.frac); omega
        rw [e] at lo hi
        refine ⟨.inr ?_, ?_⟩
        · rw [Nat.le_div_iff_mul_le ps, ← Nat.pow_add]; exact lo
        · rw [Nat.div_lt_iff_lt_mul ps]
          have : 2 ^ (f.frac + s + 1) = 2 * 2 ^ f.frac * 2 ^ s := by
            rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
          omega
  have form : f.roundBits neg a b = s * 2 ^ f.frac + FloatingFold.roundQuotient 1 neg a (b * 2 ^ s) := by
    show s * 2 ^ f.frac + FloatingFold.roundQuotient 1 neg a (b <<< s) = _
    rw [Nat.shiftLeft_eq]
  have q := (roundQuotient_spec neg (a := a) dp).1
  refine ⟨s, _, form, dp, rfl, ?_, ?_⟩
  · rw [form]
    exact f.magUnits_bits (by omega) (by omega)
  · rcases size.1 with h | h
    · exact .inl h
    · exact .inr ((Nat.le_div_iff_mul_le dp).1 h)

/-- 29A09: the result is a nearest value of the format. `m` is any pattern without a sign. -/
theorem round_nearest (f : FPFormat) (neg : Bool) {a b : Nat} (pos : 0 < b) (m : Nat) :
    dist (f.magUnits (f.roundBits neg a b) * b) a ≤ dist (f.magUnits m * b) a := by
  obtain ⟨s, q, _, dp, hq, value, large⟩ := f.roundBits_parts neg (a := a) pos
  have scaled : ∀ t, t * 2 ^ s * b = t * (b * 2 ^ s) := fun t => by ac_rfl
  rw [value, scaled, hq]
  rcases f.magUnits_step m s with ⟨t, e⟩ | lt
  · rw [e, scaled]
    exact roundQuotient_closest neg dp t
  · rcases large with rfl | le
    · exact Nat.pow_zero 2 ▸ (by
        have n := roundQuotient_closest neg (a := a) dp (f.magUnits m)
        simpa using n)
    · refine Nat.le_trans (roundQuotient_closest neg dp (2 ^ f.frac)) ?_
      have below : f.magUnits m * b ≤ 2 ^ f.frac * (b * 2 ^ s) := by
        rw [← scaled]; exact Nat.mul_le_mul_right b (Nat.le_of_lt lt)
      simp only [dist]
      omega

/-- 29A09: if another value is equally near, the result has the even pattern. -/
theorem round_even (f : FPFormat) (frac : 0 < f.frac) (neg : Bool) {a b m : Nat} (pos : 0 < b)
    (ne : f.magUnits m ≠ f.magUnits (f.roundBits neg a b))
    (same : dist (f.magUnits m * b) a = dist (f.magUnits (f.roundBits neg a b) * b) a) :
    f.roundBits neg a b % 2 = 0 := by
  obtain ⟨s, q, bits, dp, hq, value, large⟩ := f.roundBits_parts neg (a := a) pos
  have scaled : ∀ t, t * 2 ^ s * b = t * (b * 2 ^ s) := fun t => by ac_rfl
  have differ : f.magUnits m * b ≠ q * (b * 2 ^ s) := by
    rw [← scaled, ← value]
    exact fun h => ne (Nat.eq_of_mul_eq_mul_right pos h)
  rw [value, scaled] at same
  have even : q % 2 = 0 := by
    have multiple : ∀ t, f.magUnits m * b = t * (b * 2 ^ s) → q % 2 = 0 := by
      intro t e
      rw [hq]
      rw [e, hq] at same differ
      exact roundQuotient_tie neg dp differ same
    rcases f.magUnits_step m s with ⟨t, e⟩ | lt
    · exact multiple t (by rw [e, scaled])
    · rcases large with rfl | le
      · exact multiple (f.magUnits m) (by simp)
      · have near := roundQuotient_closest neg (a := a) dp (2 ^ f.frac)
        rw [← hq] at near
        have below : f.magUnits m * b < 2 ^ f.frac * (b * 2 ^ s) := by
          rw [← scaled]; exact Nat.mul_lt_mul_of_pos_right lt pos
        simp only [dist] at near same
        omega
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ f.frac = 2 * k := ⟨2 ^ (f.frac - 1), by
    rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega⟩
  have : s * 2 ^ f.frac = 2 * (s * k) := by rw [hk]; ac_rfl
  omega

theorem roundBits_scale (f : FPFormat) (neg : Bool) (a b : Nat) {c : Nat} (pos : 0 < c) :
    f.roundBits neg (a * c) (b * c) = f.roundBits neg a b := by
  have shift : ∀ s, (b * c) <<< s = b <<< s * c := fun s => by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ac_rfl
  simp only [roundBits, Nat.mul_div_mul_right a b pos, shift, roundQuotient_scale neg a _ pos]

/-- A value of the format has no rounding. -/
theorem roundBits_exact (f : FPFormat) (neg : Bool) (m : Nat) {b : Nat} (pos : 0 < b) :
    f.roundBits neg (f.magUnits m * b) b = m := by
  have hp : 0 < 2 ^ f.frac := Nat.two_pow_pos _
  rw [roundBits, Nat.mul_div_cancel _ pos]
  by_cases c : m < 2 ^ f.frac
  · have u : f.magUnits m = m := by rw [magUnits, ite_eq_left c]
    have s : m.log2 - f.frac = 0 := by
      by_cases z : m = 0
      · rw [z]; simp
      · have := (Nat.log2_lt z).2 c
        omega
    rw [u, s, Nat.shiftLeft_zero, roundQuotient_exact 1 neg m pos]
    omega
  · have lt := Nat.mod_lt m hp
    have ge : 1 ≤ m / 2 ^ f.frac := Nat.div_pos (Nat.le_of_not_lt c) hp
    have parts := Nat.div_add_mod m (2 ^ f.frac)
    have u : f.magUnits m = (2 ^ f.frac + m % 2 ^ f.frac) * 2 ^ (m / 2 ^ f.frac - 1) := by rw [magUnits, ite_eq_right c]
    obtain ⟨e, he⟩ : ∃ e, m / 2 ^ f.frac = e + 1 := ⟨m / 2 ^ f.frac - 1, by omega⟩
    rw [he, Nat.add_sub_cancel] at u
    have ep : 0 < 2 ^ e := Nat.two_pow_pos _
    have ne : f.magUnits m ≠ 0 := by rw [u]; exact Nat.ne_of_gt (Nat.mul_pos (by omega) ep)
    have log : (f.magUnits m).log2 = f.frac + e := by
      rw [Nat.log2_eq_iff ne, u]
      constructor
      · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · have : 2 ^ (f.frac + e + 1) = (2 ^ f.frac + 2 ^ f.frac) * 2 ^ e := by
          rw [Nat.pow_succ, Nat.pow_add, Nat.mul_two, Nat.add_mul]
        rw [this]
        exact Nat.mul_lt_mul_of_pos_right (by omega) ep
    have d : b <<< e = b * 2 ^ e := Nat.shiftLeft_eq _ _
    have a : f.magUnits m * b = (2 ^ f.frac + m % 2 ^ f.frac) * (b * 2 ^ e) := by rw [u]; ac_rfl
    rw [log, Nat.add_sub_cancel_left, d, a, roundQuotient_exact 1 neg _ (Nat.mul_pos pos ep)]
    rw [he, Nat.mul_comm, Nat.succ_mul] at parts
    omega

end FPFormat

/-! ## The primitives are this rounding -/

/-- The formats that `FloatingFold` selects by their width. -/
def FPFormat.byWidth : List FPFormat := [.half, .single, .double]

theorem pack_round {f : FPFormat} (h : f ∈ FPFormat.byWidth) (neg : Bool) (a b : Nat) :
    (FloatingFold.pack f.width 1 neg a b).1.toNat = f.round neg a b := by
  have c : FloatingFold.fraction f.width = f.frac ∧ FloatingFold.infinity f.width = f.top * 2 ^ f.frac ∧
      f.top * 2 ^ f.frac < 2 ^ (f.width - 1) ∧ 2 ^ f.width = 2 * 2 ^ (f.width - 1) := by
    simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  have bits : ((a / b).log2 - FloatingFold.fraction f.width) * FloatingFold.hidden f.width +
      FloatingFold.roundQuotient 1 neg a (b <<< ((a / b).log2 - FloatingFold.fraction f.width)) = f.roundBits neg a b := by
    rw [FloatingFold.hidden, c.1]; rfl
  rw [f.round_eq]
  simp only [FloatingFold.pack, bits, Nat.reduceBEq, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
  rw [c.2.1]
  split <;> rw [withSign_nat, c.2.2.2] <;> cases neg <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    rw [Nat.mod_eq_of_lt] <;> omega

theorem resize_round {a b : FPFormat} (ha : a ∈ FPFormat.byWidth) (hb : b ∈ FPFormat.byWidth) {x : Nat}
    (lt : x < 2 ^ a.width) (fin : a.exponent x ≠ a.top) :
    (FloatingFold.resize b.width (BitVec.ofNat a.width x)).toNat =
      b.round (a.sign x == 1) (a.units x * b.one) a.one := by
  have t : (BitVec.ofNat a.width x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have scale : ∀ f ∈ FPFormat.byWidth, FloatingFold.scale f.width = f.one ∧
      FloatingFold.hidden f.width = 2 ^ f.frac := by decide +kernel
  have all : a ∈ FPFormat.all := by
    simp only [FPFormat.byWidth, FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with h | h | h <;> simp [h]
  have mag : FPBits.magnitude (BitVec.ofNat a.width x) = x % 2 ^ (a.width - 1) := by rw [FPBits.magnitude, t]
  have units : FloatingFold.units (BitVec.ofNat a.width x) = a.units x := by
    simp only [FloatingFold.units, mag, (scale a ha).2, Nat.shiftLeft_eq, FPFormat.units_mag all, FPFormat.magUnits]
  have msb : (BitVec.ofNat a.width x).msb = (a.sign x == 1) := by
    rw [BitVec.msb_eq_decide, t, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;>
      simp only [FPFormat.sign, FPFormat.half, FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub] at lt ⊢ <;>
      omega
  have n : FloatingFold.nan (BitVec.ofNat a.width x) = false := by
    have no : a.isNaN x = false := by simp [FPFormat.isNaN, fin]
    simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine (nan_half _).trans ?_
      show FPFormat.half.isNaN (BitVec.ofNat FPFormat.half.width x).toNat = false
      rw [t]; exact no
    · refine (nan_single _).trans ?_
      show FPFormat.single.isNaN (BitVec.ofNat FPFormat.single.width x).toNat = false
      rw [t]; exact no
    · refine (nan_double _).trans ?_
      show FPFormat.double.isNaN (BitVec.ofNat FPFormat.double.width x).toNat = false
      rw [t]; exact no
  have i : FloatingFold.inf (BitVec.ofNat a.width x) = false := by
    rw [FloatingFold.inf, mag, beq_eq_false_iff_ne]
    simp only [FPFormat.byWidth, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;>
      simp only [FPFormat.exponent, FPFormat.top, FPFormat.half, FPFormat.single, FPFormat.double,
        FloatingFold.infinity, FloatingFold.hidden, FloatingFold.fraction, Nat.reducePow, Nat.reduceSub,
        Nat.reduceBEq, Bool.false_eq_true, ite_true, ite_false] at fin ⊢ <;> omega
  rw [FloatingFold.resize, n, i]
  simp only [Bool.false_eq_true, ite_false]
  rw [units, msb, (scale a ha).1, (scale b hb).1]
  exact pack_round hb _ _ _

/-! ## `bf16` -/

/-- A `bf16` pattern is the upper half of the `f32` pattern with the same value. -/
theorem units_bfloat (x : Nat) : FPFormat.single.units (x * 65536) = FPFormat.bfloat.units x * 65536 := by
  have e : FPFormat.single.exponent (x * 65536) = FPFormat.bfloat.exponent x := by
    simp only [FPFormat.exponent, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub]; omega
  have m : FPFormat.single.fraction (x * 65536) = FPFormat.bfloat.fraction x * 65536 := by
    simp only [FPFormat.fraction, FPFormat.single, FPFormat.bfloat, Nat.reducePow]; omega
  have h : 2 ^ FPFormat.single.frac + FPFormat.bfloat.fraction x * 65536 =
      (2 ^ FPFormat.bfloat.frac + FPFormat.bfloat.fraction x) * 65536 := by
    simp only [FPFormat.single, FPFormat.bfloat, Nat.reducePow]; omega
  simp only [FPFormat.units, e, m]
  split
  · rfl
  · rw [h]; ac_rfl

theorem one_bfloat : FPFormat.single.one = FPFormat.bfloat.one * 65536 := by decide +kernel

theorem sign_bfloat (x : Nat) : FPFormat.single.sign (x * 65536) = FPFormat.bfloat.sign x := by
  simp only [FPFormat.sign, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub]; omega

theorem round_scale (f : FPFormat) (neg : Bool) (a b : Nat) {c : Nat} (pos : 0 < c) :
    f.round neg (a * c) (b * c) = f.round neg a b := by
  rw [f.round_eq, f.round_eq, f.roundBits_scale neg a b pos]

/-- The integer form of a rounding by 65536. -/
theorem roundQuotient_upper (neg : Bool) (z : Nat) :
    FloatingFold.roundQuotient 1 neg z 65536 = (z + 0x7fff + z / 65536 % 2) / 65536 := by
  have s := roundQuotient_spec neg (a := z) (d := 65536) (by decide)
  omega

theorem upper_pow (e : Nat) : 2 ^ (7 + e) * 65536 = 8388608 * 2 ^ e ∧ 2 ^ (7 + e + 1) * 65536 = 16777216 * 2 ^ e := by
  rw [Nat.pow_succ, Nat.pow_add]
  omega

theorem round_upper (neg : Bool) (m : Nat) :
    FPFormat.bfloat.roundBits neg (FPFormat.single.magUnits m) 65536 = (m + 0x7fff + m / 65536 % 2) / 65536 := by
  have hs : 2 ^ FPFormat.single.frac = 8388608 := rfl
  have hb : FPFormat.bfloat.frac = 7 := rfl
  rw [FPFormat.roundBits, FPFormat.magUnits, hs, hb]
  by_cases c : m < 16777216
  · have u : (if m < 8388608 then m else (8388608 + m % 8388608) * 2 ^ (m / 8388608 - 1)) = m := by
      split
      · rfl
      · have : m / 8388608 - 1 = 0 := by omega
        rw [this]; omega
    have s : (m / 65536).log2 - 7 = 0 := by
      by_cases z : m / 65536 = 0
      · rw [z]; simp
      · have := (Nat.log2_lt z (k := 8)).2 (by omega)
        omega
    rw [u, s, Nat.shiftLeft_zero, roundQuotient_upper]
    omega
  · obtain ⟨e, he⟩ : ∃ e, m / 8388608 = e + 1 := ⟨m / 8388608 - 1, by omega⟩
    have ep : 0 < 2 ^ e := Nat.two_pow_pos _
    rw [ite_eq_right (by omega), he, Nat.add_sub_cancel]
    obtain ⟨z, hz⟩ : ∃ z, z = 8388608 + m % 8388608 := ⟨_, rfl⟩
    rw [← hz]
    have ne : z * 2 ^ e / 65536 ≠ 0 := by
      have : 65536 ≤ z * 2 ^ e := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right z ep)
      omega
    have log : (z * 2 ^ e / 65536).log2 = 7 + e := by
      obtain ⟨a, b⟩ := upper_pow e
      rw [Nat.log2_eq_iff ne]
      constructor
      · rw [Nat.le_div_iff_mul_le (by decide), a]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [Nat.div_lt_iff_lt_mul (by decide), b]
        exact Nat.mul_lt_mul_of_pos_right (by omega) ep
    rw [log, Nat.add_sub_cancel_left, Nat.shiftLeft_eq, roundQuotient_scale neg z 65536 ep, roundQuotient_upper]
    omega

/-- 29A04: the primitive for `f32` to `bf16` is one rounding. -/
theorem bfloat_round_eq {x : Nat} (lt : x < 2 ^ 32) (fin : FPFormat.single.exponent x ≠ FPFormat.single.top) :
    (BFloat.round (BitVec.ofNat 32 x)).toNat = FPFormat.bfloat.round (FPFormat.single.sign x == 1)
      (FPFormat.single.units x * FPFormat.bfloat.one) FPFormat.single.one := by
  have c : FPFormat.single.units x * FPFormat.bfloat.one = FPFormat.single.units x * 1 * FPFormat.bfloat.one := by
    rw [Nat.mul_one]
  have d : FPFormat.single.one = 65536 * FPFormat.bfloat.one := by rw [one_bfloat, Nat.mul_comm]
  have op : 0 < FPFormat.bfloat.one := Nat.two_pow_pos _
  rw [d, round_scale _ _ _ _ op, FPFormat.units_mag (by simp [FPFormat.all]), FPFormat.round_eq, round_upper]
  simp only [FPFormat.exponent, FPFormat.top, FPFormat.sign, FPFormat.single, FPFormat.bfloat, Nat.reducePow,
    Nat.reduceSub, Nat.reduceMul, beq_iff_eq] at lt fin ⊢
  rw [BFloat.round, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ 32 = 4294967296 from rfl,
    show 2 ^ 16 = 65536 from rfl, Nat.mod_eq_of_lt lt]
  obtain ⟨m, hm⟩ : ∃ m, m = x % 2147483648 := ⟨_, rfl⟩
  have bound : m < 2139095040 := by omega
  rw [← hm]
  have two : x = m ∨ x = 2147483648 + m := by omega
  clear hm fin lt c d op
  rcases two with rfl | rfl
  · rw [ite_eq_right (by omega)]
    generalize hp : x / 65536 % 2 = p
    omega
  · have parity : (2147483648 + m) / 65536 % 2 = m / 65536 % 2 := by omega
    rw [ite_eq_left (by omega), parity]
    generalize hp : m / 65536 % 2 = p
    omega

/-! ## Each conversion -/

/-- 29A04 and 29A09: a conversion of a finite value rounds the exact value one time, for each
    pair of formats. `x` is any pattern of `a` that is not a NaN or an infinity. -/
theorem castValue_round {a b : FPFormat} (ha : a ∈ FPFormat.all) (hb : b ∈ FPFormat.all)
    (m : castModeled a b = true) {x : Nat} (lt : x < 2 ^ a.width) (fin : a.exponent x ≠ a.top) :
    castValue a b x = b.round (a.sign x == 1) (a.units x * b.one) a.one := by
  have resized : ∀ {a b : FPFormat}, a ∈ FPFormat.byWidth → b ∈ FPFormat.byWidth → a ≠ .bfloat → b ≠ .bfloat →
      ∀ {x : Nat}, x < 2 ^ a.width → a.exponent x ≠ a.top →
      castValue a b x = b.round (a.sign x == 1) (a.units x * b.one) a.one := by
    intro a b ha hb na nb x lt fin
    rw [castValue, ite_eq_right na, ite_eq_right nb]
    exact resize_round ha hb lt fin
  -- `bf16` to `f32` is exact, and to `f64` it is the conversion of the `f32` pattern.
  have upper : ∀ {x : Nat}, x < 65536 → FPFormat.bfloat.exponent x ≠ FPFormat.bfloat.top →
      x * 65536 < 2 ^ FPFormat.single.width ∧ FPFormat.single.exponent (x * 65536) ≠ FPFormat.single.top := by
    intro x lt fin
    simp only [FPFormat.exponent, FPFormat.top, FPFormat.single, FPFormat.bfloat, Nat.reducePow, Nat.reduceSub] at fin ⊢
    omega
  have pos : 0 < 65536 := by decide
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd m (by decide)
    | exact resized (by simp [FPFormat.byWidth]) (by simp [FPFormat.byWidth]) (by decide) (by decide) lt fin
    | skip
  · -- bf16 to f32
    have u := upper lt fin
    have e := FPFormat.roundBits_exact .single (FPFormat.bfloat.sign x == 1)
      (x * 65536 % 2 ^ (FPFormat.single.width - 1)) (b := 1) (by decide)
    rw [← FPFormat.units_mag (by simp [FPFormat.all]), units_bfloat] at e
    have op : 0 < FPFormat.bfloat.one := Nat.two_pow_pos _
    have c : FPFormat.bfloat.units x * FPFormat.single.one =
        FPFormat.bfloat.units x * 65536 * 1 * FPFormat.bfloat.one := by rw [one_bfloat]; ac_rfl
    have d : FPFormat.bfloat.one = 1 * FPFormat.bfloat.one := (Nat.one_mul _).symm
    rw [castValue, ite_eq_left rfl, ite_eq_left rfl, c]
    conv => rhs; rw [d]
    rw [← d, show FPFormat.bfloat.one = 1 * FPFormat.bfloat.one from d]
    rw [Nat.one_mul]
    rw [show FPFormat.single.round (FPFormat.bfloat.sign x == 1)
      (FPFormat.bfloat.units x * 65536 * 1 * FPFormat.bfloat.one) FPFormat.bfloat.one =
      FPFormat.single.round (FPFormat.bfloat.sign x == 1) (FPFormat.bfloat.units x * 65536 * 1) 1 by
        conv => lhs; arg 4; rw [d]
        exact round_scale _ _ _ _ op]
    rw [FPFormat.round_eq, e]
    simp only [FPFormat.exponent, FPFormat.top, FPFormat.sign, FPFormat.single, FPFormat.bfloat, Nat.reducePow,
      Nat.reduceSub, Nat.reduceMul, beq_iff_eq] at lt fin ⊢
    split <;> omega
  · -- bf16 to f64
    have u := upper lt fin
    have r := resize_round (a := .single) (b := .double) (by simp [FPFormat.byWidth]) (by simp [FPFormat.byWidth]) u.1 u.2
    rw [castValue, ite_eq_left rfl, ite_eq_right (by decide)]
    refine r.trans ?_
    rw [sign_bfloat, units_bfloat, one_bfloat, Nat.mul_right_comm]
    exact round_scale _ _ _ _ pos
  · -- f32 to bf16
    rw [castValue, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl]
    exact bfloat_round_eq lt fin
  · -- f64 to bf16
    rw [castValue, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right fin]

/-! ## 29A09: examples in each narrow format -/

/-- `f32` to `f16`. The values are 1 and 1 + 2^-10 with their middle, then the next middle, and
    the two `f32` neighbors of each middle. Truncation gives a different result for four of them. -/
theorem half_ties : [0x3f801000, 0xbf801000, 0x3f803000, 0xbf803000, 0x3f800fff, 0x3f801001, 0x3f802fff,
    0x3f803001].map (castValue .single .half) =
    [0x3c00, 0xbc00, 0x3c02, 0xbc02, 0x3c00, 0x3c01, 0x3c01, 0x3c02] := by decide +kernel

theorem bfloat_ties : [0x3f808000, 0xbf808000, 0x3f818000, 0xbf818000, 0x3f807fff, 0x3f808001, 0x3f817fff,
    0x3f818001].map (castValue .single .bfloat) =
    [0x3f80, 0xbf80, 0x3f82, 0xbf82, 0x3f80, 0x3f81, 0x3f81, 0x3f82] := by decide +kernel

/-- `f64` to `f32`. -/
theorem single_ties : [0x3ff0000010000000, 0xbff0000010000000, 0x3ff0000030000000, 0xbff0000030000000,
    0x3ff000000fffffff, 0x3ff0000010000001].map (castValue .double .single) =
    [0x3f800000, 0xbf800000, 0x3f800002, 0xbf800002, 0x3f800000, 0x3f800001] := by decide +kernel

/-- The number of roundings is visible: `f64` to `f16` or `bf16`, directly and through `f32`. -/
theorem two_roundings : castValue .double .half 0x3ff0020000000001 = 0x3c01 ∧
    castValue .single .half (castValue .double .single 0x3ff0020000000001) = 0x3c00 ∧
    castValue .double .bfloat 0x3ff0100000000001 = 0x3f81 ∧
    castValue .single .bfloat (castValue .double .single 0x3ff0100000000001) = 0x3f80 := by decide +kernel

end GMIR
