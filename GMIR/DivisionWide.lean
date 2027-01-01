import GMIR.DivisionEstimate
import GMIR.FPIntegral

/-!
The estimate in the AMDGPU lowering of an integer division of 64 bits (`emitReciprocalU64` in AMDGPULegalizerInfo.cpp).

The float of the divisor comes from two words, and the scaled reciprocal is divided into two words. The theorems are true for
each divisor and for each permitted result of the reciprocal.
-/

namespace GMIR
namespace DivisionEstimate
open FloatingFold FPBits
set_option exponentiation.threshold 400

/-! ## Numbers of binary32 without a sign, in units of the smallest denormal number -/

/-- `A` is the magnitude of a number of binary32. The exponent has no limit here. -/
def Rep (A : Nat) : Prop := ∃ m, FPFormat.single.magUnits m = A

theorem Rep.mul {t : Nat} (g : Nat) (le : t ≤ 2 ^ 24) : Rep (t * 2 ^ g) := exists_mag .single g le

theorem Rep.form {A g : Nat} (h : Rep A) (lo : 2 ^ (23 + g) ≤ A) : ∃ V e, 2 ^ 23 ≤ V ∧ V < 2 ^ 24 ∧ g ≤ e ∧ A = V * 2 ^ e := by
  obtain ⟨m, rfl⟩ := h
  by_cases c : m < 2 ^ 23
  · have e : FPFormat.single.magUnits m = m := ite_eq_left c
    rw [e, Nat.pow_add] at lo
    have g0 : g = 0 := by
      refine Nat.eq_zero_of_not_pos fun p => ?_
      have := Nat.mul_le_mul_left (2 ^ 23) (Nat.one_le_two_pow (n := g))
      omega
    subst g0
    omega
  · have e : FPFormat.single.magUnits m = (2 ^ 23 + m % 2 ^ 23) * 2 ^ (m / 2 ^ 23 - 1) := ite_eq_right c
    rw [e] at lo ⊢
    refine ⟨_, _, by omega, by omega, ?_, rfl⟩
    refine Nat.le_of_not_lt fun no => ?_
    have a := Nat.mul_lt_mul_of_lt_of_le (show 2 ^ 23 + m % 2 ^ 23 < 2 ^ 24 by omega) (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_sub_one_of_lt no))
      (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at a
    have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 24 + (g - 1) ≤ 23 + g by omega)
    omega

/-- The rounded magnitude. -/
def fl (A : Nat) : Nat := FPFormat.single.magUnits (FPFormat.single.roundBits false A 1)

theorem fl_rep (A : Nat) : Rep (fl A) := ⟨_, rfl⟩

theorem fl_near {A B : Nat} (h : Rep B) : dist (fl A) A ≤ dist B A := by
  obtain ⟨m, rfl⟩ := h
  have := FPFormat.single.round_nearest false (a := A) (b := 1) (by decide) m
  rwa [Nat.mul_one, Nat.mul_one] at this

theorem fl_exact {A : Nat} (h : Rep A) : fl A = A := by
  have := fl_near (A := A) h
  simp only [dist] at this
  omega

theorem fl_ge {A B : Nat} (h : Rep B) (le : B ≤ A) : B ≤ fl A := by
  have := fl_near (A := A) h
  simp only [dist] at this
  omega

theorem fl_le {A B : Nat} (h : Rep B) (le : A ≤ B) : fl A ≤ B := by
  have := fl_near (A := A) h
  simp only [dist] at this
  omega

theorem rep_pow (g : Nat) : Rep (2 ^ g) := by simpa using Rep.mul (t := 1) g (by decide)

/-- The error is at most half a step. -/
theorem fl_error {A g : Nat} (hi : A ≤ 2 ^ (24 + g)) : 2 * dist (fl A) A ≤ 2 ^ g := by
  have p := Nat.two_pow_pos g
  have d := Nat.div_add_mod A (2 ^ g)
  have m := Nat.mod_lt A p
  have q : A / 2 ^ g ≤ 2 ^ 24 := Nat.div_le_of_le_mul (by rwa [← Nat.pow_add, Nat.add_comm])
  have lo := fl_near (A := A) (Rep.mul g q)
  rw [Nat.mul_comm] at lo
  by_cases c : 2 * (A % 2 ^ g) ≤ 2 ^ g
  · simp only [dist] at lo ⊢; omega
  · have q' : A / 2 ^ g + 1 ≤ 2 ^ 24 := by
      refine Nat.lt_of_le_of_ne q fun e => ?_
      rw [e, ← Nat.pow_add, Nat.add_comm g] at d
      omega
    have up := fl_near (A := A) (Rep.mul g q')
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at up
    simp only [dist] at up ⊢
    omega

/-- The binade of a magnitude that is not too small. -/
theorem binade {A k : Nat} (lo : 2 ^ (23 + k) ≤ A) : ∃ g, k ≤ g ∧ 2 ^ (23 + g) ≤ A ∧ A < 2 ^ (24 + g) := by
  have nz : A ≠ 0 := by have := Nat.two_pow_pos (23 + k); omega
  have l : 23 + k ≤ A.log2 := (Nat.le_log2 nz).2 lo
  refine ⟨A.log2 - 23, by omega, ?_, ?_⟩
  · rw [show 23 + (A.log2 - 23) = A.log2 by omega]; exact Nat.log2_self_le nz
  · rw [show 24 + (A.log2 - 23) = A.log2 + 1 by omega]; exact Nat.lt_log2_self

/-! ## The values of the operations -/

structure Num (v : Value 32) (A : Nat) : Prop where
  value : ∃ x : BitVec 32, v = .val x ∧ x.toNat < 255 * 2 ^ 23 ∧ units x = A

theorem Num.rep {v : Value 32} {A : Nat} (h : Num v A) : Rep A := by
  obtain ⟨x, _, lt, rfl⟩ := h
  exact ⟨_, (units_mag (x := x)).symm⟩

theorem num_lit (x : BitVec 32) {A : Nat} (h : x.toNat < 255 * 2 ^ 23 ∧ units x = A) : Num (.val x) A := ⟨x, rfl, h⟩

theorem number_facts {x : BitVec 32} (hx : x.toNat < 255 * 2 ^ 23) : FPFormat.single.isNaN x.toNat = false ∧
    FPFormat.single.isInf x.toNat = false ∧ FPFormat.single.sign x.toNat = 0 ∧ FPFormat.single.units x.toNat = units x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← nan_single, FPRound.nan_iff, magnitude, infinity_single, decide_eq_false_iff_not]; omega
  · simp only [FPFormat.isInf, FPFormat.exponent, FPFormat.top, FPFormat.single, Nat.reducePow, Nat.reduceSub]
    rw [Bool.and_eq_false_iff]
    left
    rw [beq_eq_false_iff_ne]
    omega
  · simp only [FPFormat.sign, FPFormat.single, Nat.reducePow, Nat.reduceSub]; omega
  · rw [units_mag]; exact FPFormat.units_mag (by decide) _

/-- A rounded magnitude in the range gives a number. -/
theorem rounded_num {A : Nat} (le : A ≤ 2 ^ 270) : Num (.val (BitVec.ofNat 32 (FPFormat.single.roundSign 0 A 1))) (fl A) := by
  have fin := round_finite (a := A) (b := 1) (by decide) (by rwa [Nat.mul_one])
  refine ⟨_, rfl, ?_⟩
  rw [fin.1]
  have t : (BitVec.ofNat 32 (FPFormat.single.roundBits false A 1)).toNat = FPFormat.single.roundBits false A 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [units_mag, t, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fin.2, rfl⟩

theorem num_convert (i : BitVec 32) : Num (convert (w := 32) false (.val i)) (fl (i.toNat * 2 ^ 149)) := by
  have lt := i.isLt
  have fin := integer_round (i := i.toNat) (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by decide)))
  refine ⟨_, rfl, ?_⟩
  simp only [Bool.false_eq_true, ite_false]
  have t : (BitVec.ofNat 32 (FPFormat.single.roundBits false (i.toNat * 2 ^ 149) 1)).toNat = FPFormat.single.roundBits false (i.toNat * 2 ^ 149) 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [fin.1, units_mag, t, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fin.2, rfl⟩

theorem num_add {a b : Value 32} {A B : Nat} (ha : Num a A) (hb : Num b B) (le : A + B ≤ 2 ^ 270) (env : FPEnv) (n : Nat) :
    Num (siteValue₂ 32 (arithRun env .add .single) n a b) (fl (A + B)) := by
  obtain ⟨x, rfl, hx, rfl⟩ := ha
  obtain ⟨y, rfl, hy, rfl⟩ := hb
  obtain ⟨n1, i1, s1, u1⟩ := number_facts hx
  obtain ⟨n2, i2, s2, u2⟩ := number_facts hy
  have := rounded_num le
  simpa only [siteValue₂, arithRun, n1, n2, i1, i2, s1, s2, u1, u2, FPFormat.arith, FPFormat.sum, Bool.or_false, Bool.false_eq_true, ite_false, ite_true] using this

theorem num_mul_exact {a b : Value 32} {A B M : Nat} (ha : Num a A) (hb : Num b B) (eq : A * B = M * 2 ^ 149) (rep : Rep M) (le : M ≤ 2 ^ 270)
    (env : FPEnv) (n : Nat) : Num (siteValue₂ 32 (arithRun env .mul .single) n a b) M := by
  obtain ⟨x, rfl, hx, rfl⟩ := ha
  obtain ⟨y, rfl, hy, rfl⟩ := hb
  obtain ⟨r, er, fr, br⟩ := product_site env hx hy n (by rw [eq]; exact Nat.mul_le_mul_right _ le)
  refine ⟨r, er, fr, ?_⟩
  obtain ⟨m, rfl⟩ := rep
  rw [units_mag, Nat.mod_eq_of_lt (by omega), br, eq, FPFormat.single.roundBits_exact false m (Nat.two_pow_pos _)]

theorem num_trunc {a : Value 32} {A : Nat} (ha : Num a A) (rep : Rep (A / 2 ^ 149 * 2 ^ 149)) (le : A ≤ 2 ^ 270) (env : FPEnv) (n : Nat) :
    Num (siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc .single)) n a a a) (A / 2 ^ 149 * 2 ^ 149) := by
  obtain ⟨x, rfl, hx, rfl⟩ := ha
  obtain ⟨n1, i1, s1, u1⟩ := number_facts hx
  have one : FPFormat.single.one = 2 ^ 149 := by decide +kernel
  have inp : ∀ p, Flush.ieee.input .single p = p := fun p => by simp [Flush.input]
  have up : ∀ p q : Nat, roundQuotient 0 false p q = p / q := fun p q => by simp [roundQuotient]
  have := rounded_num (A := units x / 2 ^ 149 * 2 ^ 149) (Nat.le_trans (Nat.div_mul_le_self _ _) le)
  have zn : (0 == 1) = false := rfl
  rw [fl_exact rep, FPFormat.roundSign_eq _ (by decide), zn] at this
  simpa only [siteValue₃, FPWide.run, FPIntegral.run, FPIntegral.value, inp, FPIntegral.integral, n1, i1, s1, u1, zn, up, one, Bool.false_eq_true, ite_false] using this

theorem num_fptoui {a : Value 32} {A : Nat} (ha : Num a A) (lt : A / 2 ^ 149 < 2 ^ 32) :
    truncateFP (w := 32) false a = .val (BitVec.ofNat 32 (A / 2 ^ 149)) := by
  obtain ⟨x, rfl, hx, rfl⟩ := ha
  exact truncate_floor (by decide) hx lt

/-- `a * -2^32 + b` without a rounding. -/
theorem num_rest {a b : Value 32} {A B : Nat} (ha : Num a A) (hb : Num b B) (le : A * 2 ^ 32 ≤ B) (fin : B ≤ 2 ^ 270) (rep : Rep (A * 2 ^ 32))
    (rest : Rep (B - A * 2 ^ 32)) (env : FPEnv) (n m : Nat) :
    Num (siteValue₂ 32 (arithRun env .add .single) n (siteValue₂ 32 (arithRun env .mul .single) m a (.val 0xcf800000#32)) b) (B - A * 2 ^ 32) := by
  obtain ⟨x, rfl, hx, rfl⟩ := ha
  obtain ⟨y, rfl, hy, rfl⟩ := hb
  obtain ⟨n1, i1, s1, u1⟩ := number_facts hx
  obtain ⟨n2, i2, s2, u2⟩ := number_facts hy
  have one : FPFormat.single.one = 2 ^ 149 := by decide +kernel
  have k : FPFormat.single.isNaN (0xcf800000#32).toNat = false ∧ FPFormat.single.isInf (0xcf800000#32).toNat = false ∧
      FPFormat.single.sign (0xcf800000#32).toNat = 1 ∧ FPFormat.single.units (0xcf800000#32).toNat = 2 ^ 32 * 2 ^ 149 := by decide +kernel
  have finP : units x * 2 ^ 32 ≤ 2 ^ 270 := Nat.le_trans le fin
  obtain ⟨p, hp⟩ := rep
  -- the product
  have bits : FPFormat.single.roundBits false (units x * (2 ^ 32 * 2 ^ 149)) (2 ^ 149) = p := by
    rw [← Nat.mul_assoc, ← hp, FPFormat.single.roundBits_exact false p (Nat.two_pow_pos _)]
  have small : p < 255 * 2 ^ 23 := mag_small (by rw [hp]; exact Nat.lt_of_le_of_lt finP (Nat.pow_lt_pow_right (by decide) (by decide)))
  have prod : siteValue₂ 32 (arithRun env .mul .single) m (.val x) (.val 0xcf800000#32) = .val (BitVec.ofNat 32 (2 ^ 31 + p)) := by
    simp only [siteValue₂, arithRun, n1, k, i1, s1, u1, FPFormat.arith, Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, one,
      Nat.zero_add]
    rw [show 1 % 2 = 1 from rfl, FPFormat.roundSign_eq _ (by decide), FPFormat.round_eq, show (1 == 1) = true from rfl]
    have tp : FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 := by decide
    rw [tp, show FPFormat.single.roundBits true (units x * (2 ^ 32 * 2 ^ 149)) (2 ^ 149) = p from bits, Nat.min_eq_left (Nat.le_of_lt small)]
    rfl
  have t : (BitVec.ofNat 32 (2 ^ 31 + p)).toNat = 2 ^ 31 + p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have f : FPFormat.single.isNaN (2 ^ 31 + p) = false ∧ FPFormat.single.isInf (2 ^ 31 + p) = false ∧ FPFormat.single.sign (2 ^ 31 + p) = 1 ∧
      FPFormat.single.units (2 ^ 31 + p) = units x * 2 ^ 32 := by
    have u : units (BitVec.ofNat 32 (2 ^ 31 + p)) = units x * 2 ^ 32 := by rw [units_mag, t, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hp]
    rw [← t, ← u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← nan_single, FPRound.nan_iff, magnitude, infinity_single, t, decide_eq_false_iff_not]; omega
    · rw [t]
      simp only [FPFormat.isInf, FPFormat.exponent, FPFormat.top, FPFormat.single, Nat.reducePow, Nat.reduceSub]
      rw [Bool.and_eq_false_iff]
      left
      rw [beq_eq_false_iff_ne]
      omega
    · rw [t]; simp only [FPFormat.sign, FPFormat.single, Nat.reducePow, Nat.reduceSub]; omega
    · rw [units_mag]; exact FPFormat.units_mag (by decide) _
  rw [prod]
  simp only [siteValue₂, arithRun, t, f, n2, i2, s2, u2, FPFormat.arith, FPFormat.sum, Bool.or_false, Bool.false_eq_true, ite_false, show ¬ 1 = 0 by decide]
  by_cases z : units x * 2 ^ 32 = units y
  · rw [z]
    simp only [ite_true, Nat.sub_self]
    exact num_lit 0#32 (by decide +kernel)
  · simp only [z, show ¬ units y < units x * 2 ^ 32 by omega, ite_false]
    have := rounded_num (A := units y - units x * 2 ^ 32) (by omega)
    rwa [fl_exact rest] at this

theorem exponent_ge {V e k : Nat} (hi : V < 2 ^ 24) (le : 2 ^ (23 + k) ≤ V * 2 ^ e) : k ≤ e := by
  refine Nat.le_of_not_lt fun no => ?_
  have a := Nat.mul_lt_mul_of_lt_of_le hi (Nat.le_refl (2 ^ e)) (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at a
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 24 + e ≤ 23 + k by omega)
  omega

private theorem twice (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]

private theorem close_small {x Q g e : Nat} (er : 2 * dist x Q ≤ g) (h : g ≤ e) : 0 * 2 ^ 32 + Q ≤ x + e ∧ x ≤ 0 * 2 ^ 32 + Q + 2 * e := by
  simp only [dist] at er
  omega

private theorem close_sum {a b p q r : Nat} (h1 : a ≤ p) (h2 : b ≤ q) (h3 : q ≤ p) (h4 : r = p + p) : a + b ≤ r := by omega

private theorem close_exact {x P Q Q' g e b : Nat} (er : 2 * dist x (P + Q') ≤ g) (el : 2 * dist Q' Q ≤ b) (h1 : g ≤ e) (h2 : 2 * b ≤ g) :
    P + Q ≤ x + e ∧ x ≤ P + Q + 2 * e := by
  simp only [dist] at er el
  omega

private theorem close_round {x P P' Q Q' k g e b L : Nat} (er : 2 * dist x (P' * 2 ^ 32 + Q') ≤ g) (el : 2 * dist Q' Q ≤ b) (eh : 2 * dist P' P ≤ k)
    (ge : P' * 2 ^ 32 ≤ x) (h1 : g ≤ e) (h2 : k * 2 ^ 32 ≤ e) (h3 : Q < L) (h4 : 2 * L ≤ k * 2 ^ 32) (h5 : b ≤ L) :
    P * 2 ^ 32 + Q ≤ x + e ∧ x ≤ P * 2 ^ 32 + Q + 2 * e := by
  simp only [dist] at er el eh
  omega

/-- The sum of the two converted words has an error of at most one step below the divisor and two steps above it. -/
theorem wide_number {hi lo : Nat} (hh : hi < 2 ^ 32) (hl : lo < 2 ^ 32) (pos : 0 < hi * 2 ^ 32 + lo) :
    let x := fl (fl (hi * 2 ^ 149) * 2 ^ 32 + fl (lo * 2 ^ 149))
    ∃ V e, 2 ^ 23 ≤ V ∧ V < 2 ^ 24 ∧ 126 ≤ e ∧ x = V * 2 ^ e ∧ x ≤ 2 ^ 214 ∧
      (hi * 2 ^ 32 + lo) * 2 ^ 149 ≤ x + 2 ^ e ∧ x ≤ (hi * 2 ^ 32 + lo) * 2 ^ 149 + 2 * 2 ^ e := by
  intro x
  have lW : lo * 2 ^ 149 < 2 ^ 181 := by
    have := (Nat.mul_lt_mul_right (Nat.two_pow_pos 149)).2 hl
    rwa [← Nat.pow_add] at this
  have hW : hi * 2 ^ 149 < 2 ^ 181 := by
    have := (Nat.mul_lt_mul_right (Nat.two_pow_pos 149)).2 hh
    rwa [← Nat.pow_add] at this
  have el := fl_error (A := lo * 2 ^ 149) (g := 157) (Nat.le_of_lt lW)
  have top : fl (lo * 2 ^ 149) ≤ 2 ^ 181 := fl_le (rep_pow 181) (Nat.le_of_lt lW)
  have topH : fl (hi * 2 ^ 149) ≤ 2 ^ 181 := fl_le (rep_pow 181) (Nat.le_of_lt hW)
  have yW : (hi * 2 ^ 32 + lo) * 2 ^ 149 = hi * 2 ^ 149 * 2 ^ 32 + lo * 2 ^ 149 := by rw [Nat.add_mul, Nat.mul_right_comm]
  rw [yW]
  have xt : x ≤ 2 ^ 214 := by
    refine fl_le (rep_pow 214) ?_
    have := Nat.mul_le_mul_right (2 ^ 32) topH
    rw [← Nat.pow_add] at this
    have t : 2 ^ 214 = 2 ^ (181 + 32) + 2 ^ (181 + 32) := by rw [show 214 = (181 + 32) + 1 from rfl, twice]
    have m : 2 ^ 181 ≤ 2 ^ (181 + 32) := Nat.pow_le_pow_right (by decide) (by decide)
    rw [t]
    generalize 2 ^ (181 + 32) = p at *
    generalize 2 ^ 181 = q at *
    exact close_sum this top m rfl
  rcases Nat.eq_zero_or_pos hi with z | hp
  · subst z
    have f0 : fl 0 = 0 := fl_exact ⟨0, by decide⟩
    have sx : x = fl (lo * 2 ^ 149) := by
      show fl (fl (0 * 2 ^ 149) * 2 ^ 32 + fl (lo * 2 ^ 149)) = _
      rw [Nat.zero_mul, f0, Nat.zero_mul, Nat.zero_add, fl_exact (fl_rep _)]
    have l1 : 2 ^ (23 + 126) ≤ lo * 2 ^ 149 := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨g, g1, g2, g3⟩ := binade l1
    have er := fl_error (Nat.le_of_lt g3)
    obtain ⟨V, e, v1, v2, v3, v4⟩ := (fl_rep (lo * 2 ^ 149)).form (fl_ge (rep_pow _) g2)
    rw [← sx] at er v4
    have mono := Nat.pow_le_pow_right (show 0 < 2 by decide) v3
    rw [Nat.zero_mul]
    exact ⟨V, e, v1, v2, Nat.le_trans g1 v3, v4, xt, close_small er mono⟩
  · have l1 : 2 ^ (23 + 158) ≤ fl (hi * 2 ^ 149) * 2 ^ 32 + fl (lo * 2 ^ 149) := by
      have a : 2 ^ 149 ≤ fl (hi * 2 ^ 149) := fl_ge (rep_pow _) (Nat.le_mul_of_pos_left _ hp)
      have b := Nat.mul_le_mul_right (2 ^ 32) a
      rw [← Nat.pow_add] at b
      exact Nat.le_trans b (Nat.le_add_right _ _)
    obtain ⟨g, g1, g2, g3⟩ := binade l1
    have er := fl_error (Nat.le_of_lt g3)
    obtain ⟨V, e, v1, v2, v3, v4⟩ := (fl_rep _).form (fl_ge (rep_pow _) g2)
    have mono := Nat.pow_le_pow_right (show 0 < 2 by decide) v3
    have base := Nat.pow_le_pow_right (show 0 < 2 by decide) g1
    have two : 2 * 2 ^ 157 ≤ 2 ^ g := by rw [← Nat.pow_succ']; exact base
    by_cases c : hi ≤ 2 ^ 24
    · have ex : fl (hi * 2 ^ 149) = hi * 2 ^ 149 := fl_exact (Rep.mul _ c)
      have er' : 2 * dist x (hi * 2 ^ 149 * 2 ^ 32 + fl (lo * 2 ^ 149)) ≤ 2 ^ g := by
        change 2 * dist x _ ≤ _ at er
        rwa [ex] at er
      exact ⟨V, e, v1, v2, Nat.le_trans (by decide) (Nat.le_trans g1 v3), v4, xt, close_exact er' el mono two⟩
    · have h1 : 2 ^ (23 + 150) ≤ hi * 2 ^ 149 := by
        have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt (Nat.lt_of_not_le c))
        rwa [← Nat.pow_add] at this
      obtain ⟨k, k1, k2, k3⟩ := binade h1
      have eh := fl_error (Nat.le_of_lt k3)
      have lowH : 2 ^ (23 + k) ≤ fl (hi * 2 ^ 149) := fl_ge (rep_pow _) k2
      have repA : Rep (fl (hi * 2 ^ 149) * 2 ^ 32) := by
        obtain ⟨V', e', _, w2, _, w4⟩ := (fl_rep (hi * 2 ^ 149)).form lowH
        rw [w4, Nat.mul_assoc, ← Nat.pow_add]
        exact Rep.mul _ (Nat.le_of_lt w2)
      have geA : fl (hi * 2 ^ 149) * 2 ^ 32 ≤ x := fl_ge repA (Nat.le_add_right _ _)
      have ek : k + 32 ≤ e := by
        refine exponent_ge v2 ?_
        rw [← v4]
        refine Nat.le_trans ?_ geA
        have := Nat.mul_le_mul_right (2 ^ 32) lowH
        rwa [← Nat.pow_add] at this
      have mono2 := Nat.pow_le_pow_right (show 0 < 2 by decide) ek
      rw [Nat.pow_add] at mono2
      have base2 := Nat.mul_le_mul_right (2 ^ 32) (Nat.pow_le_pow_right (show 0 < 2 by decide) k1)
      have num2 : 2 ^ 150 * 2 ^ 32 = 2 * 2 ^ 181 ∧ 2 ^ 181 = 2 ^ 24 * 2 ^ 157 := by decide +kernel
      exact ⟨V, e, v1, v2, Nat.le_trans (by decide) (Nat.le_trans g1 v3), v4, xt,
        close_round er el eh geA mono mono2 lW (by rw [← num2.1]; exact base2) (Nat.pow_le_pow_right (by decide) (by decide))⟩

theorem Rep.cases {A : Nat} (h : Rep A) : ∃ t g, t < 2 ^ 24 ∧ A = t * 2 ^ g := by
  obtain ⟨m, rfl⟩ := h
  by_cases c : m < 2 ^ 23
  · exact ⟨m, 0, by omega, (ite_eq_left c).trans (Nat.mul_one _).symm⟩
  · exact ⟨2 ^ 23 + m % 2 ^ 23, m / 2 ^ 23 - 1, by omega, ite_eq_right c⟩

theorem Rep.shift {A : Nat} (h : Rep A) (k : Nat) : Rep (A * 2 ^ k) := by
  obtain ⟨t, g, lt, rfl⟩ := h.cases
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Rep.mul _ (Nat.le_of_lt lt)

theorem Rep.parts {A : Nat} (h : Rep A) (k : Nat) : Rep (A / 2 ^ k * 2 ^ k) ∧ Rep (A % 2 ^ k) := by
  obtain ⟨t, g, lt, rfl⟩ := h.cases
  rcases Nat.le_total k g with le | le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.mul_mod_left, Nat.mul_assoc, ← Nat.pow_add]
    exact ⟨Rep.mul _ (Nat.le_of_lt lt), ⟨0, by decide⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have p := Nat.two_pow_pos g
    have q : t * 2 ^ g / 2 ^ (g + d) = t / 2 ^ d := by rw [Nat.pow_add, Nat.mul_comm (2 ^ g), Nat.mul_div_mul_right _ _ p]
    have r : t * 2 ^ g % 2 ^ (g + d) = t % 2 ^ d * 2 ^ g := by rw [Nat.pow_add, Nat.mul_comm (2 ^ g), Nat.mul_mod_mul_right]
    rw [q, r]
    exact ⟨Rep.mul _ (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt lt)), Rep.mul _ (Nat.le_trans (Nat.mod_le _ _) (Nat.le_of_lt lt))⟩

theorem normal_of {b : BitVec 32} {V e : Nat} (fin : b.toNat < 255 * 2 ^ 23) (u : units b = V * 2 ^ e) (lo : 2 ^ 23 ≤ V) (hi : V < 2 ^ 24) : Normal b V e := by
  rw [units_mag, Nat.mod_eq_of_lt (by omega), ← FPFormat.single.magUnits_bits (s := e) (q := V) (.inr lo) (Nat.le_of_lt hi)] at u
  have a := FPFormat.single.roundBits_exact false b.toNat (b := 1) (by decide)
  have c := FPFormat.single.roundBits_exact false (e * 2 ^ FPFormat.single.frac + V) (b := 1) (by decide)
  rw [u, c] at a
  have f : 2 ^ FPFormat.single.frac = 2 ^ 23 := rfl
  rw [f] at a
  exact ⟨by omega, lo, hi⟩

private theorem split_floor (M a b : Nat) (pb : 0 < b) : M / (a * b) * a + M % (a * b) / b = M / b := by
  have d := Nat.div_add_mod M (a * b)
  generalize M / (a * b) = q at *
  generalize M % (a * b) = r at *
  subst d
  rw [show a * b * q + r = r + b * (q * a) by rw [Nat.add_comm]; congr 1; ac_rfl, Nat.add_mul_div_left _ _ pb, Nat.add_comm]

/-- The bounds of the magnitude `M` of the scaled reciprocal. -/
private theorem scaled_bounds {M V E x y W : Nat} (pW : 0 < W) (v1 : 2 ^ 23 ≤ V) (hx : x = V * E) (lo : y * W ≤ x + E) (hi : x ≤ y * W + 2 * E)
    (up : M * ((V + 1) * E) ≤ W * W * 2 ^ 64) (down : W * W * 2 ^ 64 ≤ M * x + 7 * (W * W * 2 ^ 41)) :
    M / W * y ≤ 2 ^ 64 ∧ 2 ^ 64 ≤ M / W * y + y + 9 * 2 ^ 41 := by
  have pWW := Nat.mul_pos pW pW
  have f := Nat.div_add_mod M W
  have m := Nat.mod_lt M pW
  have a : M * (y * W) ≤ W * W * 2 ^ 64 := by
    refine Nat.le_trans (Nat.mul_le_mul_left M ?_) up
    rw [Nat.add_mul, Nat.one_mul, ← hx]
    exact lo
  constructor
  · refine Nat.le_of_mul_le_mul_right (?_ : _ * (W * W) ≤ _ * (W * W)) pWW
    rw [Nat.mul_comm (2 ^ 64)]
    refine Nat.le_trans ?_ a
    have := Nat.mul_le_mul_right (y * W) (Nat.div_mul_le_self M W)
    rwa [show M / W * y * (W * W) = M / W * W * (y * W) by ac_rfl]
  · have b : M * E ≤ W * W * 2 ^ 41 := by
      refine Nat.le_of_mul_le_mul_right (?_ : _ * 2 ^ 23 ≤ _ * 2 ^ 23) (by decide)
      rw [Nat.mul_assoc (W * W), show 2 ^ 41 * 2 ^ 23 = 2 ^ 64 by decide]
      refine Nat.le_trans ?_ up
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left M ?_
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right E (by omega)
    have c := Nat.mul_le_mul_left M hi
    rw [Nat.mul_add, show M * (2 * E) = 2 * (M * E) by ac_rfl] at c
    have d : M * (y * W) ≤ (M / W + 1) * y * (W * W) := by
      have := Nat.mul_le_mul_right (y * W) (show M ≤ (M / W + 1) * W by rw [Nat.add_mul, Nat.mul_comm]; omega)
      rwa [show (M / W + 1) * y * (W * W) = (M / W + 1) * W * (y * W) by ac_rfl]
    refine Nat.le_of_mul_le_mul_right (?_ : _ * (W * W) ≤ _ * (W * W)) pWW
    rw [Nat.add_mul, Nat.mul_assoc 9, Nat.mul_comm (2 ^ 41), Nat.mul_comm (2 ^ 64)]
    rw [Nat.add_mul, Nat.one_mul] at d
    omega

/-- The operations of the lowering on the two words of the divisor: the scaled reciprocal. -/
abbrev scaled64 (env : FPEnv) (n1 n2 n3 n4 : Nat) (hi lo : BitVec 32) : Value 32 :=
  siteValue₂ 32 (arithRun env .mul .single) n4 (siteValue 32 Reciprocal.run n3
    (siteValue₂ 32 (arithRun env .add .single) n2 (siteValue₂ 32 (arithRun env .mul .single) n1 (convert (w := 32) false (.val hi)) (.val 0x4f800000#32))
      (convert (w := 32) false (.val lo)))) (.val 0x5f7ffffc#32)

/-- Its high word. -/
abbrev upper64 (env : FPEnv) (n5 n6 : Nat) (a : Value 32) : Value 32 :=
  siteValue₃ 32 (FPWide.run env (.integral .ieee .ieee .trunc .single)) n6 (siteValue₂ 32 (arithRun env .mul .single) n5 a (.val 0x2f800000#32))
    (siteValue₂ 32 (arithRun env .mul .single) n5 a (.val 0x2f800000#32)) (siteValue₂ 32 (arithRun env .mul .single) n5 a (.val 0x2f800000#32))

abbrev lower64 (env : FPEnv) (n7 n8 : Nat) (a t : Value 32) : Value 32 :=
  siteValue₂ 32 (arithRun env .add .single) n8 (siteValue₂ 32 (arithRun env .mul .single) n7 t (.val 0xcf800000#32)) a

theorem scaled64_number (env : FPEnv) (n1 n2 n3 n4 : Nat) {hi lo : BitVec 32} (pos : 0 < hi.toNat * 2 ^ 32 + lo.toNat) :
    ∃ M, Num (scaled64 env n1 n2 n3 n4 hi lo) M ∧ M < 2 ^ 213 ∧ 2 ^ 147 ≤ M ∧
      M / 2 ^ 149 * (hi.toNat * 2 ^ 32 + lo.toNat) ≤ 2 ^ 64 ∧
      2 ^ 64 ≤ M / 2 ^ 149 * (hi.toNat * 2 ^ 32 + lo.toNat) + (hi.toNat * 2 ^ 32 + lo.toNat) + 9 * 2 ^ 41 := by
  have hH := num_convert hi
  have hL := num_convert lo
  have k1 : Num (.val 0x4f800000#32) (2 ^ 32 * 2 ^ 149) := num_lit _ (by decide +kernel)
  have tH : fl (hi.toNat * 2 ^ 149) ≤ 2 ^ 181 := fl_le (rep_pow 181) (by
    have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt hi.isLt)
    rwa [← Nat.pow_add] at this)
  have tL : fl (lo.toNat * 2 ^ 149) ≤ 2 ^ 181 := fl_le (rep_pow 181) (by
    have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt lo.isLt)
    rwa [← Nat.pow_add] at this)
  have tP : fl (hi.toNat * 2 ^ 149) * 2 ^ 32 ≤ 2 ^ 213 := by
    have := Nat.mul_le_mul_right (2 ^ 32) tH
    rwa [← Nat.pow_add] at this
  have hP := num_mul_exact hH k1 (M := fl (hi.toNat * 2 ^ 149) * 2 ^ 32) (Nat.mul_assoc _ _ _).symm ((fl_rep _).shift 32)
    (Nat.le_trans tP (Nat.pow_le_pow_right (by decide) (by decide))) env n1
  have hS := num_add hP hL (by
    refine Nat.le_trans (Nat.add_le_add tP (Nat.le_trans tL (Nat.pow_le_pow_right (by decide) (show 181 ≤ 213 by decide)))) ?_
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by decide)) env n2
  obtain ⟨V, e, v1, v2, e1, xe, xt, yl, yh⟩ := wide_number hi.isLt lo.isLt pos
  obtain ⟨b, hb, bf, bu⟩ := hS
  generalize fl (fl (hi.toNat * 2 ^ 149) * 2 ^ 32 + fl (lo.toNat * 2 ^ 149)) = x at xe xt yl yh bu
  have nb := normal_of bf (bu.trans xe) v1 v2
  have top : e < 251 := by
    have a := Nat.mul_le_mul_right (2 ^ e) v1
    rw [← xe, ← Nat.pow_add] at a
    have := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).1 (Nat.le_trans a xt)
    omega
  have k2 : (0x5f7ffffc#32).toNat < 255 * 2 ^ 23 ∧ units 0x5f7ffffc#32 = (2 ^ 24 - 4) * 2 ^ 40 * 2 ^ 149 := by decide +kernel
  obtain ⟨r, er, fr, up, down⟩ := scaled nb e1 top (.inr rfl) k2.1 k2.2 (by decide) env n3 n4
  rw [← xe] at down
  have up : units r * ((V + 1) * 2 ^ e) ≤ 2 ^ 149 * 2 ^ 149 * 2 ^ 64 := up
  have down : 2 ^ 149 * 2 ^ 149 * 2 ^ 64 ≤ units r * x + 7 * (2 ^ 149 * 2 ^ 149 * 2 ^ 41) := by
    have t : 2 ^ 149 * 2 ^ (150 + 40) = 2 ^ 149 * 2 ^ 149 * 2 ^ 41 := by decide +kernel
    rw [← t]
    exact down
  refine ⟨units r, ⟨r, ?_, fr, rfl⟩, ?_, ?_, scaled_bounds (Nat.two_pow_pos 149) v1 xe yl yh up down⟩
  · rw [scaled64, hb]; exact er
  · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ 149) ?_
    have big : 2 ^ 149 < (V + 1) * 2 ^ e := by
      have a := Nat.mul_le_mul v1 (Nat.pow_le_pow_right (show 0 < 2 by decide) e1)
      rw [← Nat.pow_add] at a
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_of_le_of_lt a (Nat.lt_add_of_pos_right (Nat.two_pow_pos e))
    rcases Nat.eq_zero_or_pos (units r) with z | p
    · rw [z, Nat.zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    · refine Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_left p).2 big) (Nat.le_trans up (Nat.le_of_eq (by decide +kernel)))
  · refine Nat.le_of_not_lt fun no => ?_
    have a := Nat.mul_le_mul (Nat.le_of_lt no) xt
    have c : 2 ^ 147 * 2 ^ 214 + 7 * (2 ^ 149 * 2 ^ 149 * 2 ^ 41) < 2 ^ 149 * 2 ^ 149 * 2 ^ 64 := by decide +kernel
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans down (Nat.add_le_add_right a _)) c)

/-- The magnitude of a number. -/
def size (v : Value 32) : Nat := match v with
  | .val r => units r
  | .poison => 0

theorem Num.size {v : Value 32} {A : Nat} (h : Num v A) : size v = A := by
  obtain ⟨x, rfl, _, rfl⟩ := h
  rfl

/-- The two words of the integer part of the scaled reciprocal. -/
theorem words64 (env : FPEnv) (n5 n6 n7 n8 : Nat) {a : Value 32} {M : Nat} (hM : Num a M) (lt : M < 2 ^ 213) (ge : 2 ^ 147 ≤ M) :
    M / 2 ^ (32 + 149) < 2 ^ 32 ∧ M % 2 ^ (32 + 149) / 2 ^ 149 < 2 ^ 32 ∧ 
      truncateFP (w := 32) false (upper64 env n5 n6 a) = .val (BitVec.ofNat 32 (M / 2 ^ (32 + 149))) ∧
      truncateFP (w := 32) false (lower64 env n7 n8 a (upper64 env n5 n6 a)) = .val (BitVec.ofNat 32 (M % 2 ^ (32 + 149) / 2 ^ 149)) := by
  have rep := hM.rep
  have fin : M ≤ 2 ^ 270 := Nat.le_trans (Nat.le_of_lt lt) (Nat.pow_le_pow_right (by decide) (by decide))
  -- `M` is a multiple of `2^32`, so the product by `2^-32` is exact.
  obtain ⟨V, e, v1, v2, e1, me⟩ := rep.form (g := 124) ge
  have mD : M = V * 2 ^ (e - 32) * 2 ^ 32 := by rw [me, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have rD : Rep (V * 2 ^ (e - 32)) := Rep.mul _ (Nat.le_of_lt v2)
  generalize V * 2 ^ (e - 32) = D at *
  have finD : D ≤ 2 ^ 270 := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 32)) (Nat.le_of_eq mD.symm)) fin
  have k : Num (.val 0x2f800000#32) (2 ^ 117) := num_lit _ (by decide +kernel)
  have hD := num_mul_exact hM k (M := D) (by rw [mD, Nat.mul_assoc, ← Nat.pow_add]) rD finD env n5
  have hT := num_trunc hD (rD.parts 149).1 finD env n6
  have tq : D / 2 ^ 149 = M / 2 ^ (32 + 149) := by rw [mD, Nat.add_comm, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 32)]
  have tm : D / 2 ^ 149 * 2 ^ 149 * 2 ^ 32 = M / 2 ^ (32 + 149) * 2 ^ (32 + 149) := by
    rw [tq, Nat.mul_assoc, ← Nat.pow_add]
  have rest : M - D / 2 ^ 149 * 2 ^ 149 * 2 ^ 32 = M % 2 ^ (32 + 149) := by
    rw [tm]
    have := Nat.div_add_mod M (2 ^ (32 + 149))
    rw [Nat.mul_comm] at this
    omega
  have hR := num_rest hT hM (by rw [tm]; exact Nat.div_mul_le_self _ _) fin ((rD.parts 149).1.shift 32) (by rw [rest]; exact (rep.parts _).2) env n8 n7
  rw [rest] at hR
  have hl : D / 2 ^ 149 * 2 ^ 149 / 2 ^ 149 = M / 2 ^ (32 + 149) := by rw [Nat.mul_div_cancel _ (Nat.two_pow_pos 149), tq]
  have h32 : M / 2 ^ (32 + 149) < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← Nat.pow_add]; exact lt)
  have l32 : M % 2 ^ (32 + 149) / 2 ^ 149 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← Nat.pow_add]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
  refine ⟨h32, l32, ?_, num_fptoui hR l32⟩
  rw [← hl]
  exact num_fptoui hT (by rw [hl]; exact h32)

theorem split_estimate (M : Nat) : M / 2 ^ (32 + 149) * 2 ^ 32 + M % 2 ^ (32 + 149) / 2 ^ 149 = M / 2 ^ 149 := by
  rw [Nat.pow_add 2 32 149, split_floor M (2 ^ 32) (2 ^ 149) (Nat.two_pow_pos _)]

/-! ## The integer part of 64 bits -/

/-- After two Newton steps the estimate of the reciprocal is at most two too small. -/
theorem newton_twice {z y e0 e1 v1 : Nat} (b : z * y + e0 = 2 ^ 64) (zb : z < 2 ^ 64) (pos : 0 < y) (yb : y < 2 ^ 64) (near : e0 ≤ y + 9 * 2 ^ 41)
    (hv : v1 = z + z * e0 / 2 ^ 64) (he : v1 * y + e1 = 2 ^ 64) :
    (v1 + v1 * e1 / 2 ^ 64) * y ≤ 2 ^ 64 ∧ v1 + v1 * e1 / 2 ^ 64 < 2 ^ 64 ∧ 2 ^ 64 ≤ (v1 + v1 * e1 / 2 ^ 64) * y + 2 * y := by
  have s1 := newton (B := 2 ^ 64) b zb pos
  rw [← hv] at s1
  have s2 := newton (B := 2 ^ 64) he s1.2.1 pos
  refine ⟨s2.1, s2.2.1, ?_⟩
  by_cases big : 2 ^ 62 < y
  · have a := Nat.mul_le_mul_right y (show z ≤ v1 + v1 * e1 / 2 ^ 64 by rw [hv]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    generalize (v1 + v1 * e1 / 2 ^ 64) * y = p at *
    generalize z * y = q at *
    omega
  · have big := Nat.le_of_not_lt big
    have sq0 := Nat.mul_le_mul near near
    rw [square] at sq0
    have d0 := Nat.mul_le_mul_right y (show y + 2 * (9 * 2 ^ 41) ≤ 2 ^ 62 + 2 ^ 46 by omega)
    have l1 : 2 * e1 ≤ 3 * y + 2 ^ 26 := by
      have h := s1.2.2
      generalize e0 * e0 = p at *
      generalize (y + 2 * (9 * 2 ^ 41)) * y = q at *
      generalize v1 * y = r at *
      clear near s2 hv b
      omega
    have sq1 := Nat.mul_le_mul l1 l1
    rw [square, show 2 * e1 * (2 * e1) = 4 * (e1 * e1) by ac_rfl, show (3 * y + 2 * 2 ^ 26) * (3 * y) = (9 * y + 6 * 2 ^ 26) * y by
      rw [Nat.add_mul, Nat.add_mul]; congr 1 <;> ac_rfl] at sq1
    have d1 := Nat.mul_le_mul_right y (show 9 * y + 6 * 2 ^ 26 ≤ 9 * 2 ^ 62 + 6 * 2 ^ 26 by omega)
    have h := s2.2.2
    generalize e1 * e1 = p at *
    generalize (9 * y + 6 * 2 ^ 26) * y = q at *
    generalize (v1 + v1 * e1 / 2 ^ 64) * y = r at *
    clear sq0 d0 l1 s1 s2 hv he b near
    omega

end DivisionEstimate
end GMIR
