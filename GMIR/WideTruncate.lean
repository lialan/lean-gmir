import GMIR.WideConvert
import GMIR.FPWideRules

/-!
The AMDGPU lowering of a conversion from a number to an integer of 64 bits (`legalizeFPTOI` in AMDGPULegalizerInfo.cpp).

With `t = trunc x`, the high word is `h = floor (t * 2^-32)` and the low word is `fma (h, -2^32, t)`. The theorems show that the
product, the floor and the fused operation are exact when the conversion has a defined result.
-/

namespace GMIR
namespace WideConvert
open FloatingFold FPBits DivisionEstimate
set_option exponentiation.threshold 2100

/-! ## Numbers with a sign in binary32 and binary64 -/

/-- The two formats of the lowerings. -/
def Wide (f : FPFormat) : Prop := f = .single ∨ f = .double

theorem Wide.by {f : FPFormat} (h : Wide f) : f ∈ FPFormat.byWidth := by rcases h with rfl | rfl <;> decide
theorem Wide.all {f : FPFormat} (h : Wide f) : f ∈ FPFormat.all := by rcases h with rfl | rfl <;> decide

/-- The magnitude of a finite number. -/
def Finite (f : FPFormat) (A : Nat) : Prop := ∃ m, m < f.top * 2 ^ f.frac ∧ f.magUnits m = A

def pattern (f : FPFormat) (s : Bool) (m : Nat) : Nat := (if s then 2 ^ (f.width - 1) else 0) + m

structure Number (f : FPFormat) (v : Value f.width) (s : Bool) (A : Nat) : Prop where
  value : ∃ m, v = .val (BitVec.ofNat f.width (pattern f s m)) ∧ m < f.top * 2 ^ f.frac ∧ f.magUnits m = A

theorem Number.finite {f v s A} (h : Number f v s A) : Finite f A := by
  obtain ⟨m, _, lt, e⟩ := h
  exact ⟨m, lt, e⟩

theorem pattern_facts {f : FPFormat} (h : Wide f) (s : Bool) {m : Nat} (lt : m < f.top * 2 ^ f.frac) :
    (BitVec.ofNat f.width (pattern f s m)).toNat = pattern f s m ∧ f.isNaN (pattern f s m) = false ∧ f.isInf (pattern f s m) = false ∧
      f.sign (pattern f s m) = s.toNat ∧ f.units (pattern f s m) = f.magUnits m := by
  have small : pattern f s m < 2 ^ f.width ∧ pattern f s m % 2 ^ (f.width - 1) = m := by
    rcases h with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small.1], ?_, ?_, ?_, ?_⟩
  · simp only [FPFormat.isNaN, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    rcases h with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.exponent, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  · simp only [FPFormat.isInf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left
    rcases h with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.exponent, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  · rcases h with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.sign, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false] at lt ⊢ <;>
      omega
  · rw [FPFormat.units_mag h.all, small.2]

theorem round_number {f : FPFormat} (s : Bool) {A b : Nat} (pos : 0 < b) (fin : Finite f A) :
    Number f (.val (BitVec.ofNat f.width (f.round s (A * b) b))) s A := by
  obtain ⟨m, lt, rfl⟩ := fin
  exact ⟨m, by rw [f.round_eq, f.roundBits_exact s m pos, Nat.min_eq_left (Nat.le_of_lt lt)]; rfl, lt, rfl⟩

theorem sign_eq (s : Bool) : (s.toNat == 1) = s := by cases s <;> rfl

/-- A pattern is a NaN, an infinity or a number. -/
theorem cases_number {f : FPFormat} (h : Wide f) (x : BitVec f.width) :
    f.isNaN x.toNat = true ∨ f.isInf x.toNat = true ∨ ∃ s A, Number f (.val x) s A := by
  have lt := x.isLt
  by_cases c : x.toNat % 2 ^ (f.width - 1) < f.top * 2 ^ f.frac
  · refine .inr (.inr ⟨decide (2 ^ (f.width - 1) ≤ x.toNat), _, ⟨_, ?_, c, rfl⟩⟩)
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [(pattern_facts h _ c).1, pattern]
    clear c
    generalize x.toNat = n at *
    by_cases g : 2 ^ (f.width - 1) ≤ n
    · rw [decide_eq_true g, ite_eq_left rfl]
      rcases h with rfl | rfl <;> simp only [FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub] at lt g ⊢ <;> omega
    · rw [decide_eq_false g, ite_eq_right (by decide)]
      rcases h with rfl | rfl <;> simp only [FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub] at lt g ⊢ <;> omega
  · by_cases z : f.fraction x.toNat = 0
    · refine .inr (.inl ?_)
      rw [FPFormat.isInf, z]
      rcases h with rfl | rfl <;>
        simp only [FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Bool.and_eq_true, beq_iff_eq, and_true] at c z lt ⊢ <;> omega
    · refine .inl ?_
      rw [FPFormat.isNaN, Bool.and_eq_true, bne_iff_ne]
      refine ⟨?_, z⟩
      rcases h with rfl | rfl <;>
        simp only [FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, beq_iff_eq] at c z lt ⊢ <;> omega

/-! ## The operations of a conversion to 64 bits -/

private theorem ieee_input (f : FPFormat) (p : Nat) : Flush.ieee.input f p = p := by simp [Flush.input]

variable {f : FPFormat} {v c d z : Value f.width} {s t : Bool} {A B : Nat}

theorem number_trunc (hf : Wide f) (h : Number f v s A) (fin : Finite f (A / f.one * f.one)) (env : FPEnv) (n : Nat) :
    Number f (siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .trunc f)) n v v v) s (A / f.one * f.one) := by
  obtain ⟨m, rfl, lt, rfl⟩ := h
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts hf s lt
  have up : ∀ a b : Nat, roundQuotient 0 s a b = a / b := fun a b => by simp [roundQuotient]
  have := round_number s (b := 1) (by decide) fin
  rw [Nat.mul_one] at this
  simpa only [siteValue₃, p, FPWide.run, FPIntegral.run, FPIntegral.value, ieee_input, FPIntegral.integral, n1, i1, s1, u1, sign_eq, up, Bool.false_eq_true,
    ite_false] using this

theorem number_floor (hf : Wide f) (h : Number f v s A) (fin : Finite f (roundQuotient 3 s A f.one * f.one)) (env : FPEnv) (n : Nat) :
    Number f (siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .floor f)) n v v v) s (roundQuotient 3 s A f.one * f.one) := by
  obtain ⟨m, rfl, lt, rfl⟩ := h
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts hf s lt
  have := round_number s (b := 1) (by decide) fin
  rw [Nat.mul_one] at this
  simpa only [siteValue₃, p, FPWide.run, FPIntegral.run, FPIntegral.value, ieee_input, FPIntegral.integral, n1, i1, s1, u1, sign_eq, Bool.false_eq_true,
    ite_false] using this

theorem number_product (hf : Wide f) (ha : Number f v s A) (hb : Number f c false B) {M : Nat} (eq : A * B = M * f.one) (fin : Finite f M)
    (env : FPEnv) (n : Nat) : Number f (siteValue₂ f.width (arithRun env .mul f) n v c) s M := by
  obtain ⟨m, rfl, lt, rfl⟩ := ha
  obtain ⟨m', rfl, lt', rfl⟩ := hb
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts hf s lt
  obtain ⟨p', n2, i2, s2, u2⟩ := pattern_facts hf false lt'
  have pos : 0 < f.one := Nat.two_pow_pos _
  have := round_number s pos fin
  have sg : (s.toNat + Bool.toNat false) % 2 = s.toNat := by cases s <;> rfl
  rw [← sign_eq s, ← FPFormat.roundSign_eq _ (by cases s <;> decide), ← eq] at this
  rw [sign_eq s] at this
  simpa only [siteValue₂, p, p', arithRun, FPFormat.arith, n1, n2, i1, i2, s1, s2, u1, u2, sg, Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ite_false] using this

/-- `a * -2^32 + b` without a rounding, for `a` the floor of `b / 2^32`. -/
theorem number_rest (hf : Wide f) {h q L : Nat} (ha : Number f v s (h * f.one)) (hd : Number f d true (2 ^ 32 * f.one)) (hb : Number f z s (q * f.one))
    (eq : if s then h * 2 ^ 32 = q + L else q = h * 2 ^ 32 + L) (fin : Finite f (L * f.one)) (env : FPEnv) (n : Nat) :
    Number f (siteValue₃ f.width (FPWide.run env (.fma f)) n v d z) false (L * f.one) := by
  obtain ⟨m, rfl, lt, e⟩ := ha
  obtain ⟨m', rfl, lt', e'⟩ := hd
  obtain ⟨m'', rfl, lt'', e''⟩ := hb
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts hf s lt
  obtain ⟨p', n2, i2, s2, u2⟩ := pattern_facts hf true lt'
  obtain ⟨p'', n3, i3, s3, u3⟩ := pattern_facts hf s lt''
  rw [e] at u1
  rw [e'] at u2
  rw [e''] at u3
  have pos : 0 < f.one := Nat.two_pow_pos _
  have nb : ¬ (env.doubled = true ∧ f = .bfloat) := by rcases hf with rfl | rfl <;> simp [FPFormat.single, FPFormat.double, FPFormat.bfloat]
  have res := round_number false pos fin
  have a : h * f.one * (2 ^ 32 * f.one) = h * 2 ^ 32 * (f.one * f.one) := by ac_rfl
  have b : q * f.one * f.one = q * (f.one * f.one) := Nat.mul_assoc _ _ _
  have l : L * f.one * f.one = L * (f.one * f.one) := Nat.mul_assoc _ _ _
  have pp : 0 < f.one * f.one := Nat.mul_pos pos pos
  rw [l] at res
  have zero : Number f (.val (BitVec.ofNat f.width 0)) false 0 := ⟨0, by simp [pattern], by rcases hf with rfl | rfl <;> decide, by
    rw [FPFormat.magUnits, ite_eq_left (Nat.two_pow_pos _)]⟩
  simp only [siteValue₃, p, p', p'', FPWide.run, fmaRun, fmaValue, ite_eq_right nb, FPFormat.fused, n1, n2, n3, i1, i2, i3, s1, s2, s3, u1, u2, u3, a, b,
    Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]
  cases s with
  | false =>
    have eq : q = h * 2 ^ 32 + L := eq
    have ne : ¬ (Bool.toNat false + Bool.toNat true) % 2 = Bool.toNat false := by decide
    rw [ite_eq_right ne]
    by_cases L0 : L = 0
    · rw [ite_eq_left (by rw [eq, L0, Nat.add_zero]), L0, Nat.zero_mul]
      exact zero
    · have gt := Nat.mul_lt_mul_of_pos_right (show h * 2 ^ 32 < q by omega) pp
      rw [ite_eq_right (Nat.ne_of_lt gt), ite_eq_right (Nat.lt_asymm gt), ← Nat.sub_mul, show q - h * 2 ^ 32 = L by omega]
      simp only [Bool.toNat_false, FPFormat.roundSign_eq f (show 0 < 2 by decide)]
      exact res
  | true =>
    have eq : h * 2 ^ 32 = q + L := eq
    have ne : ¬ (Bool.toNat true + Bool.toNat true) % 2 = Bool.toNat true := by decide
    rw [ite_eq_right ne]
    by_cases L0 : L = 0
    · rw [ite_eq_left (by rw [eq, L0, Nat.add_zero]), L0, Nat.zero_mul]
      exact zero
    · have gt := Nat.mul_lt_mul_of_pos_right (show q < h * 2 ^ 32 by omega) pp
      rw [ite_eq_right (Nat.ne_of_gt gt), ite_eq_left gt, ← Nat.sub_mul, show h * 2 ^ 32 - q = L by omega]
      simp only [show (Bool.toNat true + Bool.toNat true) % 2 = 0 from rfl, FPFormat.roundSign_eq f (show 0 < 2 by decide)]
      exact res

/-! ## The integer of a number -/

def integerOf (s : Bool) (k : Nat) : Int := if s then -(k : Int) else k

/-- The range of an integer type. -/
def InRange (w : Nat) (signed : Bool) (i : Int) : Prop := if signed then -(2 ^ (w - 1) : Int) ≤ i ∧ i < 2 ^ (w - 1) else 0 ≤ i ∧ i < 2 ^ w

theorem sat_range {w : Nat} (pos : 0 < w) (sg : Bool) (i : Int) :
    (FPConvert.number sg (sat w sg i) = i ↔ InRange w sg i) ∧ (InRange w sg i → sat w sg i = BitVec.ofInt w i) := by
  have two : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have p : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have r : InRange w sg i → sat w sg i = BitVec.ofInt w i := by
    cases sg <;> simp only [InRange, sat, Bool.false_eq_true, ite_true, ite_false] <;> intro h <;> congr 1 <;> omega
  refine ⟨⟨fun e => ?_, fun h => ?_⟩, r⟩
  · rw [← e]
    cases sg
    · simp only [FPConvert.number, InRange, Bool.false_eq_true, ite_false]
      have := (sat w false i).isLt
      exact ⟨Int.natCast_nonneg _, by rw [← cast]; exact Int.ofNat_lt.2 this⟩
    · simp only [FPConvert.number, InRange, ite_true]
      have a := BitVec.le_two_mul_toInt (x := sat w true i)
      have b := BitVec.two_mul_toInt_lt (x := sat w true i)
      omega
  · rw [r h]
    cases sg
    · simp only [FPConvert.number, InRange, Bool.false_eq_true, ite_false] at h ⊢
      rw [BitVec.toNat_ofInt, cast, Int.emod_eq_of_lt h.1 h.2]
      omega
    · simp only [FPConvert.number, InRange, ite_true] at h ⊢
      rw [BitVec.toInt_ofInt]
      refine Int.bmod_eq_of_le_mul_two ?_ ?_ <;> rw [cast] <;> omega

theorem folded {f : FPFormat} (hf : Wide f) (s : Bool) {m : Nat} (lt : m < f.top * 2 ^ f.frac) :
    nan (BitVec.ofNat f.width (pattern f s m)) = false ∧ inf (BitVec.ofNat f.width (pattern f s m)) = false ∧
      (BitVec.ofNat f.width (pattern f s m)).msb = s ∧ units (BitVec.ofNat f.width (pattern f s m)) = f.magUnits m ∧ scale f.width = f.one := by
  obtain ⟨p, n1, i1, s1, u1⟩ := pattern_facts hf s lt
  have mg : magnitude (BitVec.ofNat f.width (pattern f s m)) = m := by
    rw [magnitude, p]
    rcases hf with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true] at lt ⊢ <;>
      omega
  have top : infinity f.width = f.top * 2 ^ f.frac := by rcases hf with rfl | rfl <;> decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [FPRound.nan_iff, mg, top, decide_eq_false_iff_not]; omega
  · rw [inf, mg, top, beq_eq_false_iff_ne]; omega
  · rw [BitVec.msb_eq_decide, p]
    rcases hf with rfl | rfl <;> cases s <;>
      simp only [pattern, FPFormat.single, FPFormat.double, FPFormat.top, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, ite_true, ite_false, Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at lt ⊢ <;>
      omega
  · rw [← u1]
    refine Eq.trans ?_ (congrArg f.units p)
    rcases hf with rfl | rfl
    · exact (FPConvert.units_single _).symm
    · exact (FPConvert.units_double _).symm
  · rcases hf with rfl | rfl <;> decide +kernel

/-- G_FPTOSI and G_FPTOUI of a number. -/
theorem truncate_number {f : FPFormat} (hf : Wide f) {v : Value f.width} {s : Bool} {A w : Nat} (pos : 0 < w) (sg : Bool) (h : Number f v s A) :
    (InRange w sg (integerOf s (A / f.one)) → truncateFP (w := w) sg v = .val (BitVec.ofInt w (integerOf s (A / f.one)))) ∧
      (¬ InRange w sg (integerOf s (A / f.one)) → truncateFP (w := w) sg v = .poison) := by
  obtain ⟨m, rfl, lt, rfl⟩ := h
  obtain ⟨n1, i1, s1, u1, sc⟩ := folded hf s lt
  have t : toInt w 0 (BitVec.ofNat f.width (pattern f s m)) = integerOf s (f.magUnits m / f.one) := by
    simp only [toInt, i1, s1, u1, sc, signed, roundQuotient, integerOf, Bool.and_false, Bool.false_eq_true, ite_false]
  have r := sat_range pos sg (integerOf s (f.magUnits m / f.one))
  rw [FPConvert.truncate_eq, FPConvert.integer_eq, n1, t]
  constructor
  · intro a
    rw [ite_eq_right (by decide), ite_eq_left (r.1.2 a), r.2 a]
  · intro a
    rw [ite_eq_right (by decide), ite_eq_right (fun e => a (r.1.1 e))]

/-- A conversion with a defined result has a number in the range of the result. -/
theorem truncate_defined {f : FPFormat} (hf : Wide f) {x : BitVec f.width} {w : Nat} (pos : 0 < w) {sg : Bool} {r : BitVec w}
    (h : truncateFP (w := w) sg (.val x) = .val r) : ∃ s A, Number f (.val x) s A ∧ InRange w sg (integerOf s (A / f.one)) ∧
      r = BitVec.ofInt w (integerOf s (A / f.one)) := by
  have nn : nan x = f.isNaN x.toNat := by 
    rcases hf with rfl | rfl
    · exact nan_single x
    · exact nan_double x
  rcases cases_number hf x with n | i | ⟨s, A, n⟩
  · rw [FPConvert.truncate_eq, FPConvert.integer_eq, nn, n] at h
    cases h
  · rw [FPConvert.truncate_eq, FPConvert.integer_eq] at h
    have ii : inf x = true := by
      have top : infinity f.width = f.top * 2 ^ f.frac := by rcases hf with rfl | rfl <;> decide +kernel
      have lt := x.isLt
      rw [inf, magnitude, top, beq_iff_eq]
      rcases hf with rfl | rfl <;>
        simp only [FPFormat.isInf, FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.single, FPFormat.double, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Bool.and_eq_true, beq_iff_eq] at i lt ⊢ <;> omega
    have bad : ¬ InRange w sg (toInt w 0 x) := by
      have two : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
      have p : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
      rw [toInt, ite_eq_left ii, signed]
      have cast : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
      rw [cast]
      cases x.msb <;> cases sg <;> simp only [InRange, Bool.false_eq_true, ite_true, ite_false] <;> omega
    rw [ite_eq_right (fun e => bad ((sat_range pos sg _).1.1 e)), ite_self] at h
    cases h
  · have t := truncate_number hf pos sg n
    by_cases c : InRange w sg (integerOf s (A / f.one))
    · rw [t.1 c] at h
      cases h
      exact ⟨s, A, n, c, rfl⟩
    · rw [t.2 c] at h
      cases h

/-! ## The magnitudes of the intermediate numbers -/

theorem finite_of {f : FPFormat} (hf : Wide f) {t : Nat} (g : Nat) (le : t ≤ 2 * 2 ^ f.frac) (lt : t * 2 ^ g < 2 ^ (f.frac + (f.top - 1))) : Finite f (t * 2 ^ g) := by
  obtain ⟨m, e⟩ := exists_mag f g le
  refine ⟨m, ?_, e⟩
  refine Nat.lt_of_not_le fun no => ?_
  have pos := Nat.two_pow_pos f.frac
  have top : 0 < f.top := FPFormat.top_pos hf.all
  have d : f.top ≤ m / 2 ^ f.frac := (Nat.le_div_iff_mul_le pos).2 no
  have big : ¬ m < 2 ^ f.frac := by
    have := Nat.le_trans (Nat.le_mul_of_pos_left (2 ^ f.frac) top) no
    omega
  rw [← e, FPFormat.magUnits, ite_eq_right big] at lt
  have a := Nat.mul_le_mul (Nat.le_add_right (2 ^ f.frac) (m % 2 ^ f.frac)) (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le_sub_right d 1))
  rw [← Nat.pow_add] at a
  omega

theorem finite_cases {f : FPFormat} {A : Nat} (h : Finite f A) : ∃ t g, t < 2 * 2 ^ f.frac ∧ A = t * 2 ^ g := by
  obtain ⟨m, _, rfl⟩ := h
  have pos := Nat.two_pow_pos f.frac
  by_cases c : m < 2 ^ f.frac
  · exact ⟨m, 0, by omega, (ite_eq_left c).trans (Nat.mul_one _).symm⟩
  · exact ⟨2 ^ f.frac + m % 2 ^ f.frac, m / 2 ^ f.frac - 1, by have := Nat.mod_lt m pos; omega, ite_eq_right c⟩

/-- The quotient and the remainder of a number with few bits have few bits. -/
theorem few_bits {N t g : Nat} (lt : t < N) (k : Nat) :
    (∃ t' g', t' < N ∧ t * 2 ^ g / 2 ^ k = t' * 2 ^ g') ∧ ∃ t' g', t' < N ∧ t * 2 ^ g % 2 ^ k = t' * 2 ^ g' := by
  rcases Nat.le_total k g with le | le
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.mul_mod_left]
    exact ⟨⟨t, d, lt, rfl⟩, ⟨0, 0, by omega, rfl⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have p := Nat.two_pow_pos g
    have q : t * 2 ^ g / 2 ^ (g + d) = t / 2 ^ d := by rw [Nat.pow_add, Nat.mul_comm (2 ^ g), Nat.mul_div_mul_right _ _ p]
    have r : t * 2 ^ g % 2 ^ (g + d) = t % 2 ^ d * 2 ^ g := by rw [Nat.pow_add, Nat.mul_comm (2 ^ g), Nat.mul_mod_mul_right]
    rw [q, r]
    exact ⟨⟨_, 0, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt, (Nat.mul_one _).symm⟩, ⟨_, g, Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt, rfl⟩⟩

/-- An integer with few bits, in units of `2^j`. -/
theorem finite_scaled {f : FPFormat} (hf : Wide f) {N j : Nat} (few : ∃ t g, t < 2 * 2 ^ f.frac ∧ N = t * 2 ^ g) (lt : N < 2 ^ 65) (le : 2 ^ j ≤ f.one) :
    Finite f (N * 2 ^ j) := by
  obtain ⟨t, g, lt', rfl⟩ := few
  rw [Nat.mul_assoc, ← Nat.pow_add]
  refine finite_of hf _ (Nat.le_of_lt lt') ?_
  rw [Nat.pow_add, ← Nat.mul_assoc]
  refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le lt le (Nat.two_pow_pos _)) ?_
  rcases hf with rfl | rfl <;> decide +kernel

/-- The magnitude of the floor of `±q / 2^32`. -/
def high (s : Bool) (q : Nat) : Nat := if s then (q + (2 ^ 32 - 1)) / 2 ^ 32 else q / 2 ^ 32

theorem floor_high (s : Bool) {q e : Nat} : roundQuotient 3 s (q * 2 ^ e) (2 ^ (32 + e)) = high s q := by
  have d : q * 2 ^ e / 2 ^ (32 + e) = q / 2 ^ 32 := by rw [Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos e)]
  have m : q * 2 ^ e % 2 ^ (32 + e) = q % 2 ^ 32 * 2 ^ e := by rw [Nat.pow_add, Nat.mul_mod_mul_right]
  have p := Nat.two_pow_pos e
  have z : q % 2 ^ 32 * 2 ^ e = 0 ↔ q % 2 ^ 32 = 0 := by
    rw [Nat.mul_eq_zero]
    omega
  simp only [roundQuotient, d, m, high, bne_iff_ne, Bool.and_eq_true, ne_eq, z]
  cases s
  · simp
  · simp only [and_true, ite_true]
    split <;> omega

/-- The constants 2^-32 and -2^32 of the lowerings. -/
structure Constants (f : FPFormat) (c d : Value f.width) : Prop where
  down : Number f c false (f.one / 2 ^ 32)
  up : Number f d true (2 ^ 32 * f.one)

theorem single_constants : Constants .single (.val 0x2f800000#32) (.val 0xcf800000#32) :=
  ⟨⟨0x2f800000, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨0x4f800000, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
theorem double_constants : Constants .double (.val 0x3df0000000000000#64) (.val 0xc1f0000000000000#64) :=
  ⟨⟨0x3df0000000000000, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨0x41f0000000000000, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

theorem narrow_ofInt {w v : Nat} (le : w ≤ v) (i : Int) : (BitVec.ofInt v i).setWidth w = BitVec.ofInt w i := by
  apply BitVec.eq_of_toInt_eq
  rw [narrow_int le, BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd]
  have := Nat.pow_dvd_pow 2 le
  exact this

/-- The two words of an integer. -/
theorem join_words {s : Bool} {q : Nat} (lt : if s then q ≤ 2 ^ 63 else q < 2 ^ 64) {L : Nat}
    (eq : if s then high s q * 2 ^ 32 = q + L else q = high s q * 2 ^ 32 + L) (small : L < 2 ^ 32) :
    (BitVec.ofInt 32 (integerOf false L)).setWidth 64 ||| (BitVec.ofInt 32 (integerOf s (high s q))).setWidth 64 <<< 32 =
      BitVec.ofInt 64 (integerOf s q) := by
  rw [← join (BitVec.ofInt 64 (integerOf s q))]
  have a : BitVec.ofInt 32 (integerOf false L) = low (BitVec.ofInt 64 (integerOf s q)) := by
    apply BitVec.eq_of_toNat_eq
    rw [low_nat]
    simp only [BitVec.toNat_ofInt, integerOf, Bool.false_eq_true, ite_false]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at eq lt ⊢ <;> omega
  have b : BitVec.ofInt 32 (integerOf s (high s q)) = DivisionEstimate.up (BitVec.ofInt 64 (integerOf s q)) := by
    apply BitVec.eq_of_toNat_eq
    rw [up_nat]
    simp only [BitVec.toNat_ofInt, integerOf]
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at eq lt ⊢ <;> omega
  rw [a, b]

/-- Two words from a number without a fraction. -/
theorem wide_words {f : FPFormat} (hf : Wide f) {c d t : Value f.width} (hc : Constants f c d) {sg : Bool} (hs : sg = true → f = .double)
    {w : Nat} (pos : 0 < w) (le : w ≤ 64) {s : Bool} {q : Nat} (ht : Number f t s (q * f.one)) (few : ∃ t g, t < 2 * 2 ^ f.frac ∧ q = t * 2 ^ g)
    (range : InRange w sg (integerOf s q)) (env : FPEnv) (n2 n3 n4 : Nat) :
    let p := siteValue₂ f.width (arithRun env .mul f) n2 t c
    let g := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .floor f)) n3 p p p
    ∃ lo hi : BitVec 32, truncateFP false (siteValue₃ f.width (FPWide.run env (.fma f)) n4 g d t) = .val lo ∧ truncateFP sg g = .val hi ∧
      (lo.setWidth 64 ||| hi.setWidth 64 <<< 32).setWidth w = BitVec.ofInt w (integerOf s q) := by
  intro p g
  have o0 : 0 < f.one := Nat.two_pow_pos _
  obtain ⟨e, oe⟩ : ∃ e, f.one = 2 ^ (32 + e) := by
    rcases hf with rfl | rfl
    · exact ⟨117, by decide +kernel⟩
    · exact ⟨1042, by decide +kernel⟩
  have oe' : f.one / 2 ^ 32 = 2 ^ e := by rw [oe, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  -- the range of the magnitude
  have two : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have top : (2 : Int) ^ w ≤ 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) le
    have := Int.ofNat_le.2 this
    simpa using this
  have bound : (if s then q ≤ 2 ^ 63 else q < 2 ^ 64) ∧ (s = true → q = 0 ∨ f = .double) ∧
      (sg = true → if s then q ≤ 2 ^ 63 else q < 2 ^ 63) ∧ (sg = false → s = true → q = 0) := by
    cases s <;> cases sg <;> simp only [InRange, integerOf, Bool.false_eq_true, ite_true, ite_false, eq_self, Bool.true_eq_false, true_implies, false_implies, and_true, true_and] at range hs ⊢
    · omega
    · omega
    · refine ⟨by omega, .inl (by omega), by omega⟩
    · exact ⟨by omega, .inr hs, by omega⟩
  have q64 : q < 2 ^ 65 := by have := bound.1; cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at this <;> omega
  have frac : 2 ^ 23 ≤ 2 ^ f.frac := by rcases hf with rfl | rfl <;> decide
  have hp : Number f p s (q * 2 ^ e) := by
    refine number_product hf ht hc.down (M := q * 2 ^ e) ?_ (finite_scaled hf few q64 (by rw [oe]; exact Nat.pow_le_pow_right (by decide) (by omega))) env n2
    rw [oe']
    ac_rfl
  -- the high word
  have fewH : ∃ t g, t < 2 * 2 ^ f.frac ∧ high s q = t * 2 ^ g := by
    cases s with
    | false =>
      obtain ⟨t, g, lt, rfl⟩ := few
      exact (few_bits lt 32).1
    | true =>
      refine ⟨_, 0, ?_, (Nat.mul_one _).symm⟩
      rcases bound.2.1 rfl with z | rfl
      · rw [z]; simp [high]; exact Nat.two_pow_pos _
      · show _ < 2 * 2 ^ 52
        simp only [high, ite_true]; omega
  have hL : high s q < 2 ^ 65 := by cases s <;> simp only [high, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have hg : Number f g s (high s q * f.one) := by
    have fin : Finite f (high s q * f.one) := by rw [oe]; exact finite_scaled hf fewH hL (Nat.le_of_eq oe.symm)
    have := number_floor hf hp (by rw [oe, floor_high, ← oe]; exact fin) env n3
    rwa [oe, floor_high, ← oe] at this
  -- the low word
  obtain ⟨L, eq, small, fewL⟩ : ∃ L, (if s then high s q * 2 ^ 32 = q + L else q = high s q * 2 ^ 32 + L) ∧ L < 2 ^ 32 ∧
      ∃ t g, t < 2 * 2 ^ f.frac ∧ L = t * 2 ^ g := by
    cases s with
    | false =>
      refine ⟨q % 2 ^ 32, by simp only [high, Bool.false_eq_true, ite_false]; omega, by omega, ?_⟩
      obtain ⟨t, g, lt, rfl⟩ := few
      exact (few_bits lt 32).2
    | true =>
      refine ⟨high true q * 2 ^ 32 - q, by simp only [high, ite_true]; omega, by simp only [high, ite_true]; omega, _, 0, ?_, (Nat.mul_one _).symm⟩
      rcases bound.2.1 rfl with z | rfl
      · rw [z]; simp [high]; exact Nat.two_pow_pos _
      · show _ < 2 * 2 ^ 52
        simp only [high, ite_true]; omega
  have hr := number_rest hf hg hc.up ht eq (by rw [oe]; exact finite_scaled hf fewL (by omega) (Nat.le_of_eq oe.symm)) env n4
  have lo := (truncate_number (w := 32) hf (by decide) false hr).1
  have hi := (truncate_number (w := 32) hf (by decide) sg hg).1
  rw [Nat.mul_div_cancel _ o0] at lo hi
  refine ⟨_, _, lo ?_, hi ?_, ?_⟩
  · simp only [InRange, integerOf, Bool.false_eq_true, ite_false]; omega
  · cases s <;> cases sg <;> simp only [InRange, integerOf, high, Bool.false_eq_true, ite_true, ite_false, eq_self, Bool.true_eq_false, true_implies, false_implies, and_true, true_and] at bound ⊢ <;> omega
  · rw [join_words bound.1 eq small]
    exact narrow_ofInt le _

/-- The truncated number of a conversion with a result. -/
theorem truncated {f : FPFormat} (hf : Wide f) {v : Value f.width} {s : Bool} {A : Nat} (hx : Number f v s A) (small : A / f.one < 2 ^ 65) (env : FPEnv) (n : Nat) :
    Number f (siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .trunc f)) n v v v) s (A / f.one * f.one) ∧
      ∃ t g, t < 2 * 2 ^ f.frac ∧ A / f.one = t * 2 ^ g := by
  obtain ⟨e, oe⟩ : ∃ e, f.one = 2 ^ (32 + e) := by
    rcases hf with rfl | rfl
    · exact ⟨117, by decide +kernel⟩
    · exact ⟨1042, by decide +kernel⟩
  have few : ∃ t g, t < 2 * 2 ^ f.frac ∧ A / f.one = t * 2 ^ g := by
    obtain ⟨t, g, lt, rfl⟩ := finite_cases hx.finite
    obtain ⟨t', g', lt', e'⟩ := (few_bits (g := g) lt (32 + e)).1
    exact ⟨t', g', lt', by rw [oe, e']⟩
  exact ⟨number_trunc hf hx (by rw [oe]; rw [oe] at few small; exact finite_scaled hf few small (Nat.le_of_eq oe.symm)) env n, few⟩

theorem range_small {w : Nat} (pos : 0 < w) (le : w ≤ 64) {sg s : Bool} {q : Nat} (range : InRange w sg (integerOf s q)) : q < 2 ^ 65 := by
  have two : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← Int.pow_succ']; congr 1; omega
  have top : (2 : Int) ^ w ≤ 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) le
    have := Int.ofNat_le.2 this
    simpa using this
  cases s <;> cases sg <;> simp only [InRange, integerOf, Bool.false_eq_true, ite_true, ite_false] at range <;> omega

/-- The lowering of G_FPTOSI and G_FPTOUI to 64 bits: two words from the truncated number. -/
theorem wide_integer {f : FPFormat} (hf : Wide f) {c d : Value f.width} (hc : Constants f c d) {sg : Bool} (hs : sg = true → f = .double)
    {w : Nat} (pos : 0 < w) (le : w ≤ 64) {x : BitVec f.width} {r : BitVec w} (h : truncateFP (w := w) sg (.val x) = .val r)
    (env : FPEnv) (n1 n2 n3 n4 : Nat) :
    let t := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .trunc f)) n1 (.val x) (.val x) (.val x)
    let p := siteValue₂ f.width (arithRun env .mul f) n2 t c
    let g := siteValue₃ f.width (FPWide.run env (.integral .ieee .ieee .floor f)) n3 p p p
    ∃ lo hi : BitVec 32, truncateFP false (siteValue₃ f.width (FPWide.run env (.fma f)) n4 g d t) = .val lo ∧ truncateFP sg g = .val hi ∧
      (lo.setWidth 64 ||| hi.setWidth 64 <<< 32).setWidth w = r := by
  intro t p g
  obtain ⟨s, A, hx, range, rfl⟩ := truncate_defined hf pos h
  obtain ⟨ht, few⟩ := truncated hf hx (range_small pos le range) env n1
  exact wide_words hf hc hs pos le ht few range env n2 n3 n4

end WideConvert
end GMIR
