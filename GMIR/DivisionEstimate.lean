import GMIR.DivisionBound
import GMIR.FPWideRules
import GMIR.FPFlag
import GMIR.Division

/-!
The AMDGPU lowering of an integer division of 32 bits (`legalizeUnsignedDIV_REM32Impl` and `legalizeSignedDIV_REM` in
AMDGPULegalizerInfo.cpp).

The theorems are true if the divisor has at most 24 bits. A larger divisor can have a float that is smaller than it. Then one
permitted result of the reciprocal gives an estimate above `2^32 / y`, the Newton step wraps, and the quotient is wrong. So a
division of 32 bits has no theorem here: the limit of 1 ulp does not make the lowering right. `GMIR/DeviceDivision.lean` has
the theorem for the reciprocal of two devices.
-/

namespace GMIR
namespace DivisionEstimate
open FloatingFold FPBits
set_option exponentiation.threshold 400

/-! ## Integers and their numbers -/

theorem number_finite {r : BitVec 32} (fin : r.toNat < 255 * 2 ^ 23) : nan r = false ∧ inf r = false ∧ r.msb = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FPRound.nan_iff, magnitude, infinity_single, decide_eq_false_iff_not]; omega
  · rw [inf, magnitude, infinity_single, beq_eq_false_iff_ne]; omega
  · rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega

/-- G_FPTOUI of a number without a sign. -/
theorem truncate_floor {w : Nat} (pos : 0 < w) {r : BitVec 32} (fin : r.toNat < 255 * 2 ^ 23) (lt : units r / 2 ^ 149 < 2 ^ w) :
    truncateFP (w := w) false (.val r) = .val (BitVec.ofNat w (units r / 2 ^ 149)) := by
  obtain ⟨n, i, s⟩ := number_finite fin
  rw [FPConvert.truncate_eq, FPConvert.integer_eq, n]
  have t : toInt w 0 r = ((units r / 2 ^ 149 : Nat) : Int) := by
    simp only [toInt, i, s, signed, roundQuotient, scale_single, Bool.and_false, Bool.false_eq_true, ite_false]
  have e : sat w false ((units r / 2 ^ 149 : Nat) : Int) = BitVec.ofNat w (units r / 2 ^ 149) := by
    simp only [sat, Bool.false_eq_true, ite_false]
    generalize units r / 2 ^ 149 = k at *
    rw [← BitVec.ofInt_natCast]
    have two : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have cast : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp
    rw [← cast]
    generalize 2 ^ (w - 1) = d at *
    congr 1
    omega
  rw [t, e]
  have k : FPConvert.number false (BitVec.ofNat w (units r / 2 ^ 149)) = ((units r / 2 ^ 149 : Nat) : Int) := by
    simp only [FPConvert.number, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  rw [k]
  simp

/-- The rounded number of an integer. -/
theorem integer_round {i : Nat} (lt : i < 2 ^ 120) : fromInteger 32 (i : Int) = BitVec.ofNat 32 (FPFormat.single.roundBits false (i * 2 ^ 149) 1) ∧
    FPFormat.single.roundBits false (i * 2 ^ 149) 1 < 255 * 2 ^ 23 := by
  have fin := round_finite (a := i * 2 ^ 149) (b := 1) (by decide) (by
    have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt lt)
    rw [← Nat.pow_add] at this
    rw [Nat.mul_one]
    exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by decide)))
  refine ⟨?_, fin.2⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), FPConvert.fromInteger_eq (.inr (.inl rfl)), Int.natAbs_natCast, scale_single,
    show decide ((i : Int) < 0) = false by simp]
  have p := pack_round (f := .single) (by decide) false (i * 2 ^ 149) 1
  refine p.trans ?_
  rw [← fin.1, FPFormat.roundSign_eq _ (by decide)]
  rfl

/-- An integer with 24 bits has a number. -/
theorem integer_exact {i : Nat} (le : i ≤ 2 ^ 24) : (fromInteger 32 (i : Int)).toNat < 255 * 2 ^ 23 ∧ units (fromInteger 32 (i : Int)) = i * 2 ^ 149 := by
  obtain ⟨e, fin⟩ := integer_round (i := i) (by omega)
  have t : (fromInteger 32 (i : Int)).toNat = FPFormat.single.roundBits false (i * 2 ^ 149) 1 := by
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [t]; exact fin, ?_⟩
  rw [units_mag, Nat.mod_eq_of_lt (by omega), t]
  obtain ⟨m, hm⟩ := exists_mag .single 149 (t := i) le
  rw [← hm, ← Nat.mul_one (FPFormat.single.magUnits m), FPFormat.single.roundBits_exact false m (by decide), Nat.mul_one]

/-- The fields of a number from 1 to `2^64`. -/
theorem number_normal {x : BitVec 32} (fin : x.toNat < 255 * 2 ^ 23) (lo : 2 ^ 149 ≤ units x) (hi : units x ≤ 2 ^ 149 * 2 ^ 64) :
    ∃ V e, Normal x V e ∧ units x = V * 2 ^ e ∧ 126 ≤ e ∧ e ≤ 190 := by
  have big : 2 ^ 23 ≤ x.toNat := by
    refine Nat.le_of_not_lt fun h => ?_
    have : units x = x.toNat := by rw [units_mag, Nat.mod_eq_of_lt (by omega)]; exact ite_eq_left h
    rw [this] at lo
    have := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 23 ≤ 149 by decide))
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this lo)
  have h : Normal x (2 ^ 23 + x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 - 1) := ⟨by omega, by omega, by omega⟩
  have u := h.units (by omega)
  refine ⟨_, _, h, u, ?_, ?_⟩
  all_goals
    have hv := h.hi
    have lv := h.lo
    generalize 2 ^ 23 + x.toNat % 2 ^ 23 = V at *
    generalize x.toNat / 2 ^ 23 - 1 = e at *
    refine Nat.le_of_not_lt fun no => ?_
  · have a := Nat.mul_lt_mul_of_lt_of_le hv (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt_succ no)) (Nat.two_pow_pos _)
    rw [← u, ← Nat.pow_add] at a
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a lo)
  · have a := Nat.mul_le_mul lv (Nat.pow_le_pow_right (show 0 < 2 by decide) no)
    rw [← u, ← Nat.pow_add] at a
    rw [← Nat.pow_add] at hi
    exact absurd (Nat.le_trans a hi) (Nat.not_le.2 (Nat.pow_lt_pow_right (by decide) (by decide)))

/-- The first estimate of a division of 32 bits, for each permitted reciprocal. The divisor has a number. -/
theorem estimate32 {y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) (env : FPEnv) (n m : Nat) :
    ∃ z : BitVec 32, truncateFP false (siteValue₂ 32 (arithRun env .mul .single) m
        (siteValue 32 Reciprocal.run n (convert (v := 32) (w := 32) false (.val y))) (.val 0x4f7ffffe#32)) = .val z ∧
      z.toNat * y.toNat ≤ 2 ^ 32 ∧ 2 ^ 32 ≤ z.toNat * y.toNat + y.toNat + 2560 := by
  have y1 : 1 ≤ y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  have k : (0x4f7ffffe#32).toNat < 255 * 2 ^ 23 ∧ units 0x4f7ffffe#32 = (2 ^ 24 - 2) * 2 ^ 8 * 2 ^ 149 := by decide +kernel
  simp only [convert, Bool.false_eq_true, ite_false]
  obtain ⟨fx, ux⟩ := integer_exact small
  by_cases one : y.toNat = 1
  · have e : fromInteger 32 (y.toNat : Int) = Reciprocal.one := by rw [one]; decide +kernel
    have o : Reciprocal.one.toNat < 255 * 2 ^ 23 ∧ units Reciprocal.one * units 0x4f7ffffe#32 ≤ 2 ^ 270 * 2 ^ 149 ∧
        FPFormat.single.roundBits false (units Reciprocal.one * units 0x4f7ffffe#32) (2 ^ 149) = 0x4f7ffffe := by decide +kernel
    rw [e, Reciprocal.exact_site rfl]
    obtain ⟨r, er, fr, br⟩ := product_site env o.1 k.1 m o.2.1
    have r' : r = 0x4f7ffffe#32 := BitVec.eq_of_toNat_eq (br.trans o.2.2)
    subst r'
    rw [er, truncate_floor (by decide) fr (by decide +kernel)]
    refine ⟨_, rfl, ?_⟩
    rw [one]
    decide +kernel
  · generalize fromInteger 32 (y.toNat : Int) = x at *
    obtain ⟨V, e, nx, u, bot, top⟩ := number_normal fx (by rw [ux]; exact Nat.le_mul_of_pos_left _ y1)
      (by rw [ux, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    obtain ⟨r, er, fr, up, down⟩ := scaled nx bot (by omega) (.inl rfl) k.1 k.2 (by decide) env n m
    simp only [ite_true, Nat.add_zero] at up
    rw [← u, ux] at up down
    have w : 2 ^ 149 * 2 ^ 149 * 2 ^ (24 + 8) = 2 ^ 32 * 2 ^ 149 * 2 ^ 149 := by decide +kernel
    have w' : 2 ^ 149 * 2 ^ (150 + 8) = 512 * 2 ^ 149 * 2 ^ 149 := by decide +kernel
    rw [w, ← Nat.mul_assoc] at up down
    rw [w', show (2 + 3) * (512 * 2 ^ 149 * 2 ^ 149) = 2560 * 2 ^ 149 * 2 ^ 149 by decide +kernel, ← Nat.add_mul] at down
    have up := Nat.le_of_mul_le_mul_right up (Nat.two_pow_pos 149)
    have down := Nat.le_of_mul_le_mul_right down (Nat.two_pow_pos 149)
    have fl := Nat.div_add_mod (units r) (2 ^ 149)
    have ml := Nat.mod_lt (units r) (Nat.two_pow_pos 149)
    have q1 : units r / 2 ^ 149 * y.toNat ≤ 2 ^ 32 := by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ 149 ≤ _ * 2 ^ 149) (Nat.two_pow_pos 149)
      refine Nat.le_trans ?_ up
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have q2 : 2 ^ 32 ≤ units r / 2 ^ 149 * y.toNat + y.toNat + 2560 := by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ 149 ≤ _ * 2 ^ 149) (Nat.two_pow_pos 149)
      refine Nat.le_trans down ?_
      rw [Nat.add_mul (_ + _)]
      refine Nat.add_le_add_right ?_ _
      rw [← Nat.succ_mul, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.two_pow_pos 149)))
    have lt : units r / 2 ^ 149 < 2 ^ 32 := by
      have := Nat.mul_le_mul_left (units r / 2 ^ 149) (show 2 ≤ y.toNat by omega)
      omega
    rw [er, truncate_floor (by decide) fr lt]
    refine ⟨_, rfl, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact ⟨q1, q2⟩

/-! ## The integer part

`z` is a lower bound of `B / y` with the error `e = B - z * y`. One Newton step squares the error and adds at most `y`. -/

theorem newton {B z y e : Nat} (b : z * y + e = B) (zb : z < B) (pos : 0 < y) :
    (z + z * e / B) * y ≤ B ∧ z + z * e / B < B ∧ B * B ≤ (z + z * e / B) * y * B + e * e + y * B := by
  have pB : 0 < B := by omega
  have eB : e ≤ B := by omega
  have d := Nat.div_add_mod (z * e) B
  have m := Nat.mod_lt (z * e) pB
  generalize z * e / B = t at *
  generalize z * e % B = r at *
  -- t * B + r = z * e, so t * B * y + r * y = (B - e) * e
  have k : t * y * B + r * y + e * e = B * e := by
    have : (B * t + r) * y + e * e = z * y * e + e * e := by rw [d]; ac_rfl
    rw [← Nat.add_mul, b] at this
    rw [← this, Nat.add_mul]
    ac_rfl
  have top : (z + t) * y * B + r * y + e * e = B * B := by
    have : (z + t) * y * B = z * y * B + t * y * B := by rw [Nat.add_mul, Nat.add_mul]
    rw [this, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (t * y * B), k, Nat.mul_comm B e, ← Nat.add_mul, b]
  have le : (z + t) * y * B ≤ B * B := by omega
  have le := Nat.le_of_mul_le_mul_right le pB
  refine ⟨le, ?_, ?_⟩
  · refine Nat.lt_of_not_le fun no => ?_
    -- `z + t ≥ B` needs `y = 1` and `e = 0`
    have a := Nat.mul_le_mul no (show 1 ≤ y from pos)
    have q : (z + t) * y = B := by omega
    rw [q] at top
    have e0 : e = 0 := by
      have : e * e = 0 := by omega
      exact (Nat.mul_eq_zero.1 this).elim id id
    subst e0
    rw [Nat.mul_zero] at d
    have : t = 0 := by
      have : B * t = 0 := by omega
      exact (Nat.mul_eq_zero.1 this).elim (fun h => absurd h (by omega)) id
    omega
  · have := Nat.mul_le_mul_right y (Nat.le_of_lt m)
    rw [Nat.mul_comm B y] at this
    omega

/-- The quotient from an estimate of the reciprocal is at most two too small. -/
theorem estimate {B v x y : Nat} (pB : 0 < B) (xB : x < B) (pos : 0 < y) (up : v * y ≤ B) (down : B ≤ v * y + 2 * y ∨ v = 0 ∧ B < 2 * y) :
    x * v / B * y ≤ x ∧ x < x * v / B * y + 3 * y := by
  have d := Nat.div_add_mod (x * v) B
  have m := Nat.mod_lt (x * v) pB
  generalize x * v / B = q at *
  generalize x * v % B = r at *
  have k : q * y * B + r * y = x * (v * y) := by
    rw [← Nat.mul_assoc, ← d, Nat.add_mul]; ac_rfl
  refine ⟨Nat.le_of_mul_le_mul_right (?_ : _ * B ≤ _ * B) pB, ?_⟩
  · have := Nat.mul_le_mul_left x up
    omega
  · rcases down with down | ⟨rfl, small⟩
    · refine Nat.lt_of_mul_lt_mul_right (a := B) ?_
      have a := Nat.mul_le_mul_left x down
      rw [Nat.mul_add] at a
      have b := Nat.mul_le_mul_right (2 * y) (Nat.le_of_lt xB)
      have c := Nat.mul_lt_mul_of_pos_right m pos
      rw [Nat.add_mul (q * y)]
      have e : B * y = y * B := Nat.mul_comm _ _
      have f : 3 * y * B = 3 * (y * B) := Nat.mul_assoc _ _ _
      have g : B * (2 * y) = 2 * (y * B) := by ac_rfl
      omega
    · omega

/-- Two corrections give the quotient and the remainder. -/
theorem corrections {x y q : Nat} (pos : 0 < y) (lo : q * y ≤ x) (hi : x < q * y + 3 * y) :
    (if y ≤ x - q * y then if y ≤ x - q * y - y then q + 2 else q + 1 else q) = x / y ∧
      (if y ≤ x - q * y then if y ≤ x - q * y - y then x - q * y - y - y else x - q * y - y else x - q * y) = x % y := by
  have part : ∀ k r, x = k * y + r → r < y → x / y = k ∧ x % y = r := by
    intro k r e l
    subst e
    exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt l, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l]⟩
  split
  · split
    · have p := part (q + 2) (x - q * y - y - y) (by rw [Nat.add_mul]; omega) (by omega); exact ⟨p.1.symm, p.2.symm⟩
    · have p := part (q + 1) (x - q * y - y) (by rw [Nat.add_mul]; omega) (by omega); exact ⟨p.1.symm, p.2.symm⟩
  · have p := part q (x - q * y) (by omega) (by omega); exact ⟨p.1.symm, p.2.symm⟩

/-! ## The expansion of 32 bits -/

/-- The high half of a product, as in `Op.eval .umulh`. -/
abbrev high (a b : BitVec 32) : BitVec 32 := BitVec.ofNat 32 ((a.toNat * b.toNat) >>> 32)

theorem high_nat (a b : BitVec 32) : (high a b).toNat = a.toNat * b.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have := Nat.mul_lt_mul'' a.isLt b.isLt
  exact Nat.div_lt_of_lt_mul this

/-- The estimate of the quotient. -/
abbrev first32 (x y z : BitVec 32) : BitVec 32 := high x (z + high z ((0#32 - y) * z))

theorem square (a b : Nat) : (a + b) * (a + b) = (a + 2 * b) * a + b * b := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm b a]; omega

/-- What the Newton step needs: `z` is a lower bound of `2^32 / y`, and the square of its error is small. If `y` is larger than
`2^31`, the estimate 0 is correct too. -/
def Estimate (z y : Nat) : Prop := z * y ≤ 2 ^ 32 ∧ (z = 0 ∧ 2 ^ 32 < 2 * y ∨ (2 ^ 32 - z * y) * (2 ^ 32 - z * y) ≤ y * 2 ^ 32)

theorem estimate_near {z y : Nat} (pos : 0 < y) (small : y ≤ 2 ^ 24) (up : z * y ≤ 2 ^ 32) (down : 2 ^ 32 ≤ z * y + y + 2560) : Estimate z y := by
  refine ⟨up, .inr ?_⟩
  have es : 2 ^ 32 - z * y ≤ y + 2560 := by omega
  refine Nat.le_trans (Nat.mul_le_mul es es) ?_
  rw [square y 2560]
  have b := Nat.mul_le_mul_right y (show y + 2 * 2560 ≤ 2 ^ 25 by omega)
  omega

theorem first32_bounds {x y z : BitVec 32} (pos : y ≠ 0) (est : Estimate z.toNat y.toNat) :
    (first32 x y z).toNat * y.toNat ≤ x.toNat ∧ x.toNat < (first32 x y z).toNat * y.toNat + 3 * y.toNat := by
  have y1 : 0 < y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)
  obtain ⟨up, sq⟩ := est
  rcases Nat.eq_zero_or_pos z.toNat with z0 | z1
  · -- the estimate 0 gives the quotient 0
    have yl := y.isLt
    have xl := x.isLt
    obtain rfl : z = 0#32 := BitVec.eq_of_toNat_eq z0
    have q : first32 x y 0#32 = 0#32 := by simp [first32, high]
    rw [q]
    rcases sq with ⟨_, big⟩ | sq
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul]; omega
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul] at sq
      omega
  replace sq := sq.resolve_left (fun h => by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le up
  rw [show 2 ^ 32 - z.toNat * y.toNat = e by omega] at sq
  have small : e < 2 ^ 32 := by
    have := Nat.mul_le_mul z1 y1
    omega
  have neg : ((0#32 - y) * z).toNat = e := by
    rw [BitVec.toNat_mul, BitVec.toNat_sub]
    have yl := y.isLt
    have c : (2 ^ 32 - y.toNat) * z.toNat = e + 2 ^ 32 * (z.toNat - 1) := by
      rw [Nat.sub_mul, Nat.mul_comm y.toNat, show 2 ^ 32 * z.toNat = 2 ^ 32 + 2 ^ 32 * (z.toNat - 1) by omega]
      omega
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mul_mod, c, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt small
  have step := newton (B := 2 ^ 32) he.symm z.isLt y1
  have v : (z + high z ((0#32 - y) * z)).toNat = z.toNat + z.toNat * e / 2 ^ 32 := by
    rw [BitVec.toNat_add, high_nat, neg, Nat.mod_eq_of_lt step.2.1]
  have near : 2 ^ 32 ≤ (z.toNat + z.toNat * e / 2 ^ 32) * y.toNat + 2 * y.toNat := by
    have := step.2.2
    generalize (z.toNat + z.toNat * e / 2 ^ 32) * y.toNat = p at *
    clear neg v step he up
    omega
  have est := estimate (x := x.toNat) (Nat.two_pow_pos 32) x.isLt y1 step.1 (.inl near)
  rw [show (first32 x y z).toNat = x.toNat * (z.toNat + z.toNat * e / 2 ^ 32) / 2 ^ 32 by rw [first32, high_nat, v]]
  exact est

/-- The value of the estimate in the lowering. -/
abbrev site32 (env : FPEnv) (n m : Nat) (y : BitVec 32) : Value 32 :=
  truncateFP false (siteValue₂ 32 (arithRun env .mul .single) m (siteValue 32 Reciprocal.run n (convert (v := 32) (w := 32) false (.val y)))
    (.val 0x4f7ffffe#32))

def approx32 (env : FPEnv) (n m : Nat) (y : BitVec 32) : BitVec 32 :=
  match site32 env n m y with
  | .val z => z
  | .poison => 0

theorem approx32_site {env : FPEnv} {n m : Nat} {y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) :
    site32 env n m y = .val (approx32 env n m y) := by
  obtain ⟨z, e, _⟩ := estimate32 pos small env n m
  rw [approx32, site32, e]

theorem approx32_first {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) :
    (first32 x y (approx32 env n m y)).toNat * y.toNat ≤ x.toNat ∧
      x.toNat < (first32 x y (approx32 env n m y)).toNat * y.toNat + 3 * y.toNat := by
  obtain ⟨z, e, lo, hi⟩ := estimate32 pos small env n m
  rw [show approx32 env n m y = z by rw [approx32, site32, e]]
  exact first32_bounds pos (estimate_near (Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq h)) small lo hi)

/-- The corrections of the lowering, for each width. -/
theorem corrected {w : Nat} {x y q : BitVec w} (pos : y ≠ 0) (lo : q.toNat * y.toNat ≤ x.toNat)
    (hi : x.toNat < q.toNat * y.toNat + 3 * y.toNat) :
    (if y ≤ (if y ≤ x - q * y then x - q * y - y else x - q * y) then (if y ≤ x - q * y then q + 1#w else q) + 1#w
        else if y ≤ x - q * y then q + 1#w else q) = x / y ∧
      (if y ≤ (if y ≤ x - q * y then x - q * y - y else x - q * y) then (if y ≤ x - q * y then x - q * y - y else x - q * y) - y
        else if y ≤ x - q * y then x - q * y - y else x - q * y) = x % y := by
  have y1 : 0 < y.toNat := Nat.pos_of_ne_zero fun h => pos (BitVec.eq_of_toNat_eq (by simpa using h))
  have xl := x.isLt
  have r : (x - q * y).toNat = x.toNat - q.toNat * y.toNat := by
    have m : (q * y).toNat = q.toNat * y.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, m]; exact lo), m]
  obtain ⟨cq, cr⟩ := corrections y1 lo hi
  generalize x - q * y = a at *
  have ql : x.toNat / y.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) xl
  rw [← r] at cq cr
  by_cases one : y ≤ a
  · have one' := BitVec.le_def.1 one
    have s := BitVec.toNat_sub_of_le one
    simp only [one, one', ite_true] at cq cr ⊢
    by_cases two : y ≤ a - y
    · have two' := BitVec.le_def.1 two
      have s2 := BitVec.toNat_sub_of_le two
      rw [s] at two' s2
      simp only [two, two', ite_true] at cq cr ⊢
      refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
      · rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc, cq,
          Nat.mod_eq_of_lt ql]
      · rw [BitVec.toNat_umod, s2, cr]
    · have two' : ¬ y.toNat ≤ a.toNat - y.toNat := fun h => two (BitVec.le_def.2 (by rw [s]; exact h))
      simp only [two, two', ite_false] at cq cr ⊢
      refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
      · rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, cq, Nat.mod_eq_of_lt ql]
      · rw [BitVec.toNat_umod, s, cr]
  · have one' : ¬ y.toNat ≤ a.toNat := fun h => one (BitVec.le_def.2 h)
    simp only [one, one', ite_false] at cq cr ⊢
    exact ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_udiv, cq]), BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod, cr])⟩

/-! ## The values of the instructions for operands that are not poison -/

theorem choose_uge {v w : Nat} (a b : BitVec v) (c d : BitVec w) :
    choose (compareVal .uge (.val a) (.val b)) (.val c) (.val d) = .val (if b ≤ a then c else d) := by
  simp only [compareVal, choose]
  by_cases h : b ≤ a
  · rw [ite_eq_left h, show b.ule a = true from BitVec.ule_iff_le.2 h]; rfl
  · rw [ite_eq_right h, show b.ule a = false from by rw [Bool.eq_false_iff]; exact fun t => h (BitVec.ule_iff_le.1 t)]; rfl

/-- The lowering of an unsigned division of 32 bits. The divisor has at most 24 bits. -/
theorem quotient32 {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) :
    (if y ≤ (if y ≤ x - first32 x y (approx32 env n m y) * y then x - first32 x y (approx32 env n m y) * y - y
          else x - first32 x y (approx32 env n m y) * y) then
        (if y ≤ x - first32 x y (approx32 env n m y) * y then first32 x y (approx32 env n m y) + 1#32
          else first32 x y (approx32 env n m y)) + 1#32
      else if y ≤ x - first32 x y (approx32 env n m y) * y then first32 x y (approx32 env n m y) + 1#32
        else first32 x y (approx32 env n m y)) = x / y :=
  (corrected pos (approx32_first pos small).1 (approx32_first pos small).2).1

theorem remainder32 {env : FPEnv} {n m : Nat} {x y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) :
    (if y ≤ (if y ≤ x - first32 x y (approx32 env n m y) * y then x - first32 x y (approx32 env n m y) * y - y
          else x - first32 x y (approx32 env n m y) * y) then
        (if y ≤ x - first32 x y (approx32 env n m y) * y then x - first32 x y (approx32 env n m y) * y - y
          else x - first32 x y (approx32 env n m y) * y) - y
      else if y ≤ x - first32 x y (approx32 env n m y) * y then x - first32 x y (approx32 env n m y) * y - y
        else x - first32 x y (approx32 env n m y) * y) = x % y :=
  (corrected pos (approx32_first pos small).1 (approx32_first pos small).2).2

/-! ## Signs -/

/-- The sign mask. -/
def mask {w : Nat} (b : Bool) : BitVec w := if b then BitVec.allOnes w else 0#w

def mag {w : Nat} (x : BitVec w) : BitVec w := if x.msb then -x else x

theorem shift_mask {w : Nat} (x : BitVec w) : x.sshiftRight (w - 1) = mask x.msb := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have top : x.msb = x.getLsbD (w - 1) := BitVec.msb_eq_getLsbD_last x
  rcases Nat.eq_zero_or_pos i with z | p
  · subst z
    rw [Nat.add_zero, ← top]
    cases m : x.msb <;> simp [hi, mask] <;> omega
  · cases m : x.msb <;> simp [show ¬ w - 1 + i < w by omega, hi, mask]

theorem shift_mask32 (x : BitVec 32) : x.sshiftRight 31 = mask x.msb := shift_mask x
theorem shift_mask64 (x : BitVec 64) : x.sshiftRight 63 = mask x.msb := shift_mask x

theorem allOnes_eq {w : Nat} : BitVec.allOnes w = -1#w := by rw [BitVec.neg_one_eq_allOnes]

theorem mask_mag {w : Nat} (x : BitVec w) : (x + mask x.msb) ^^^ mask x.msb = mag x := by
  rw [mask, mag]
  cases x.msb
  · simp
  · simp only [ite_true]
    rw [BitVec.xor_allOnes, allOnes_eq, ← BitVec.sub_eq_add_neg, BitVec.not_sub_one_eq_not_add_one, ← BitVec.neg_eq_not_add]

/-- The sign correction of the lowering. -/
theorem mask_sign {w : Nat} (q : BitVec w) (n : Bool) : (q ^^^ mask n) - mask n = if n then -q else q := by
  rw [mask]
  cases n
  · simp
  · simp only [ite_true]
    rw [BitVec.xor_allOnes, allOnes_eq, BitVec.sub_neg, ← BitVec.neg_eq_not_add]

theorem mask_xor {w : Nat} (a b : Bool) : (mask a ^^^ mask b : BitVec w) = mask (a ^^ b) := by
  cases a <;> cases b <;> simp [mask]

theorem signed_quotient {w : Nat} (x y : BitVec w) : (if x.msb ^^ y.msb then -(mag x / mag y) else mag x / mag y) = x.sdiv y := by
  rw [BitVec.sdiv_eq, mag, mag]
  cases x.msb <;> cases y.msb <;> simp [BitVec.udiv_eq]

theorem signed_remainder {w : Nat} (x y : BitVec w) : (if x.msb then -(mag x % mag y) else mag x % mag y) = x.srem y := by
  rw [BitVec.srem_eq, mag, mag]
  cases x.msb <;> cases y.msb <;> simp

theorem mag_zero {w : Nat} {x : BitVec w} (h : x ≠ 0) : mag x ≠ 0 := by
  rw [mag]
  split
  · exact fun z => h (by simpa using z)
  · exact h

theorem mag_nat {w : Nat} (x : BitVec w) : (mag x).toNat = x.toInt.natAbs := by
  rw [show mag x = x.abs from rfl, BitVec.toNat_abs, BitVec.toInt_eq_msb_cond]
  have := x.isLt
  split <;> omega

/-! ## Narrow operands in wide registers -/

section
variable {v w : Nat}

theorem mask_and (k : Nat) (x : BitVec w) (m : BitVec w) (h : m = (BitVec.allOnes k).setWidth w) : x &&& m = (x.setWidth k).setWidth w := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

theorem wide_zero (le : v ≤ w) {y : BitVec v} (h : y ≠ 0) : y.setWidth w ≠ 0 := fun z =>
  h (BitVec.eq_of_toNat_eq (by have := congrArg BitVec.toNat z; rw [BitVec.toNat_setWidth_of_le le] at this; simpa using this))

theorem wide_small (le : v ≤ w) (k : v ≤ 24) (y : BitVec v) : (y.setWidth w).toNat ≤ 2 ^ 24 := by
  rw [BitVec.toNat_setWidth_of_le le]
  exact Nat.le_trans (Nat.le_of_lt y.isLt) (Nat.pow_le_pow_right (by decide) k)

theorem wide_udiv (le : v ≤ w) (x y : BitVec v) : x.setWidth w / y.setWidth w = (x / y).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_setWidth_of_le le, BitVec.toNat_setWidth_of_le le, BitVec.toNat_setWidth_of_le le, BitVec.toNat_udiv]

theorem wide_umod (le : v ≤ w) (x y : BitVec v) : x.setWidth w % y.setWidth w = (x % y).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_setWidth_of_le le, BitVec.toNat_setWidth_of_le le, BitVec.toNat_setWidth_of_le le, BitVec.toNat_umod]

theorem sext_zero (le : v ≤ w) {y : BitVec v} (h : y ≠ 0) : mag (y.signExtend w) ≠ 0 := mag_zero fun z =>
  h (BitVec.eq_of_toInt_eq (by have := congrArg BitVec.toInt z; rw [BitVec.toInt_signExtend_of_le le] at this; simpa using this))

theorem sext_small (le : v ≤ w) (k : v ≤ 24) (y : BitVec v) : (mag (y.signExtend w)).toNat ≤ 2 ^ 24 := by
  rw [mag_nat, BitVec.toInt_signExtend_of_le le]
  have a := BitVec.le_two_mul_toInt (x := y)
  have b := BitVec.two_mul_toInt_lt (x := y)
  have c : 2 ^ v ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) k
  have e : ((2 ^ v : Nat) : Int) = 2 ^ v := by simp
  rw [← e] at a b
  generalize 2 ^ v = p at *
  omega

theorem narrow_int (le : v ≤ w) (z : BitVec w) : (z.setWidth v).toInt = z.toInt.bmod (2 ^ v) := by
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 le)]

theorem sext_sdiv (le : v ≤ w) (x y : BitVec v) : ((x.signExtend w).sdiv (y.signExtend w)).setWidth v = x.sdiv y := by
  apply BitVec.eq_of_toInt_eq
  rw [narrow_int le, BitVec.toInt_sdiv, BitVec.toInt_sdiv, BitVec.toInt_signExtend_of_le le, BitVec.toInt_signExtend_of_le le,
    Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 le)]

theorem sext_srem (le : v ≤ w) (x y : BitVec v) : ((x.signExtend w).srem (y.signExtend w)).setWidth v = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  rw [narrow_int le, BitVec.toInt_srem, BitVec.toInt_signExtend_of_le le, BitVec.toInt_signExtend_of_le le, ← BitVec.toInt_srem]
  exact BitVec.toInt_bmod_cancel _
end

/-- The choice number that makes `G_ANYEXT` give a wider value with the same low part. -/
theorem anyext_pick {v w : Nat} {q : BitVec v} {n : BitVec w} (h : n.setWidth v = q) : anyext (.val q) (BitVec.ofNat w n.toNat) = .val n := by
  subst h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, anyext]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

theorem anyext_low {v w : Nat} {q : BitVec v} {n : BitVec w} (h : n.setWidth v = q) : anyext (.val q) n = .val n := by
  have := anyext_pick h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- Reads the last state of a list of instructions and computes each value. -/
macro "division_reads" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := decide) only [FPFormat.half, FPFormat.single, FPFormat.double, siteRegs, siteRegs₂, siteRegs₃, FPWide.format, FPMark.format,
    Expr.eval, Regs.env, ↓Regs.set_same, ↓Regs.set_other, Pieces.eval_more, Pieces.eval_last, resizeVal, Bool.false_eq_true, ite_true, ite_false,
    BitVec.ofNat_eq_ofNat, $facts,*])

/-- The instructions of a block that does not trap. -/
macro "division_runs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [fpRun, FPInst.step, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, Regs.set, resizeVal, $facts,*])

theorem strict_val {w : Nat} (f : BitVec w → BitVec w → BitVec w) (a b : BitVec w) : strict f (.val a) (.val b) = .val (f a b) := rfl

theorem shift_val {v w : Nat} (f : BitVec w → Nat → BitVec w) (a : BitVec w) (b : BitVec v) (h : b.toNat < w) :
    shift f (.val a) (.val b) = .val (f a b.toNat) := ite_eq_left h

theorem single_site {env : FPEnv} {n m : Nat} {y : BitVec 32} (pos : y ≠ 0) (small : y.toNat ≤ 2 ^ 24) :
    truncateFP false (siteValue₂ 32 (arithRun env .mul ⟨"f32", 32, 23⟩) m (siteValue 32 Reciprocal.run n (convert (v := 32) (w := 32) false (.val y)))
      (.val 0x4f7ffffe#32)) = .val (approx32 env n m y) := approx32_site pos small

/-! A register of 32 bits with two halves -/

theorem pack_low (x y : BitVec 16) : (x.setWidth 32 ||| y.setWidth 32 <<< 16).setWidth 16 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem pack_high (x y : BitVec 16) : (x.setWidth 32 ||| y.setWidth 32 <<< 16) >>> 16 = y.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp
  grind

theorem narrow_wide {v w : Nat} (le : v ≤ w) (x : BitVec v) : (x.setWidth w).setWidth v = x := by
  rw [BitVec.setWidth_setWidth_of_le _ le, BitVec.setWidth_eq]

/-- Computes the values of the instructions. The facts say that each divisor is small and not zero. -/
macro "division_values" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (disch := first | assumption | decide) only [Op.eval, band, bxor, bor, sub, add, strict_val, shift_val, choose_uge, BitVec.reduceToNat, Nat.reduceMul, resizeVal,
    Bool.false_eq_true, ite_true, ite_false, BitVec.ofNat_eq_ofNat, shift_mask32, shift_mask64, mask_mag, mask_xor, mask_sign,
    single_site, quotient32, remainder32, signed_quotient, signed_remainder,
    mergeStep_val, extractBits_val, BitVec.ushiftRight_zero, pack_low, pack_high, $facts,*])

/-- The results of a division that does not trap. -/
theorem div_val {w : Nat} (s r : Bool) (a b : BitVec w) :
    strict (fun x y => let qr := divRem s x y; if r then qr.2 else qr.1) (.val a) (.val b) =
      .val (if r then (divRem s a b).2 else (divRem s a b).1) := rfl

end DivisionEstimate
end GMIR
