import GMIR.DivisionWords
import GMIR.AMDGPUScan

/-!
The AMDGPU lowering of a conversion from an integer of 64 bits to binary32 (`legalizeITOFP` in AMDGPULegalizerInfo.cpp).

The lowering shifts the leading zeros of the high word out, joins the low word as one sticky bit, converts the 32 bits and scales
the result with `G_FLDEXP`. The result is equal to the conversion of the 64 bits for each input. Binary16 goes through binary32.
-/

namespace GMIR
namespace WideConvert
open FloatingFold FPBits DivisionEstimate
set_option exponentiation.threshold 1100

/-! ## The bits of a rounded number without a limit on the exponent -/

/-- `k` more in the exponent. -/
theorem roundBits_shift (f : FPFormat) (neg : Bool) {a : Nat} (k : Nat) (lo : 2 ^ f.frac ≤ a) :
    f.roundBits neg (a * 2 ^ k) 1 = k * 2 ^ f.frac + f.roundBits neg a 1 := by
  have nz : a ≠ 0 := by have := Nat.two_pow_pos f.frac; omega
  have l : f.frac ≤ a.log2 := (Nat.le_log2 nz).2 lo
  have l2 : (a * 2 ^ k).log2 = a.log2 + k := 
    FPRound.log2_scaled k (Nat.log2_self_le nz) (by rw [← Nat.pow_succ']; exact Nat.lt_log2_self)
  simp only [FPFormat.roundBits, Nat.div_one, l2]
  rw [show a.log2 + k - f.frac = k + (a.log2 - f.frac) by omega, Nat.add_mul, Nat.add_assoc]
  congr 2
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ k)]
  exact roundQuotient_scale neg a _ (Nat.two_pow_pos k)

private theorem quotient_sticky (neg : Bool) {h l g : Nat} (hg : g = 6 ∨ g = 7) (pos : l ≠ 0) (ll : l < 2 ^ 32) :
    roundQuotient 1 neg (h * 2 ^ 32 + l) (2 ^ (33 + g)) = roundQuotient 1 neg ((h / 2 * 2 + 1) * 2 ^ 32) (2 ^ (33 + g)) := by
  have q : (h * 2 ^ 32 + l) / 2 ^ (33 + g) = h / 2 / 2 ^ g := by rcases hg with rfl | rfl <;> omega
  have q' : (h / 2 * 2 + 1) * 2 ^ 32 / 2 ^ (33 + g) = h / 2 / 2 ^ g := by rcases hg with rfl | rfl <;> omega
  have r : (h * 2 ^ 32 + l) % 2 ^ (33 + g) = h % 2 ^ (g + 1) * 2 ^ 32 + l := by rcases hg with rfl | rfl <;> omega
  have r' : (h / 2 * 2 + 1) * 2 ^ 32 % 2 ^ (33 + g) = (h / 2 % 2 ^ g * 2 + 1) * 2 ^ 32 := by rcases hg with rfl | rfl <;> omega
  simp only [roundQuotient]
  rw [q, q', r, r']
  refine congrArg (fun b : Bool => if b = true then h / 2 / 2 ^ g + 1 else h / 2 / 2 ^ g) ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq]
  rcases hg with rfl | rfl <;> omega

/-- The low word changes only the last bit of the high word (the sticky bit). -/
theorem roundBits_sticky (neg : Bool) {h l : Nat} (lo : 2 ^ 30 ≤ h) (hi : h < 2 ^ 32) (ll : l < 2 ^ 32) :
    FPFormat.single.roundBits neg (h * 2 ^ 32 + l) 1 = FPFormat.single.roundBits neg ((if l = 0 then h else h / 2 * 2 + 1) * 2 ^ 32) 1 := by
  by_cases z : l = 0
  · rw [ite_eq_left z, z, Nat.add_zero]
  · rw [ite_eq_right z]
    obtain ⟨g, hg, lg, hh⟩ : ∃ g, (g = 6 ∨ g = 7) ∧ 2 ^ (24 + g) ≤ h ∧ h < 2 ^ (25 + g) := by
      by_cases c : h < 2 ^ 31
      · exact ⟨6, .inl rfl, lo, c⟩
      · exact ⟨7, .inr rfl, by omega, hi⟩
    have a : (h * 2 ^ 32 + l).log2 = 56 + g := by
      rw [Nat.log2_eq_iff (by omega)]; rcases hg with rfl | rfl <;> omega
    have b : ((h / 2 * 2 + 1) * 2 ^ 32).log2 = 56 + g := by
      rw [Nat.log2_eq_iff (by omega)]; rcases hg with rfl | rfl <;> omega
    have e : ∀ A, A.log2 = 56 + g → FPFormat.single.roundBits neg A 1 = (33 + g) * 2 ^ 23 + roundQuotient 1 neg A (2 ^ (33 + g)) := by
      intro A h
      rw [FPFormat.roundBits, Nat.div_one, h]
      rcases hg with rfl | rfl <;> rfl
    rw [e _ a, e _ b, quotient_sticky neg hg z ll]

/-- The word with the sticky bit. -/
def sticky (N : Nat) : Nat := if N % 2 ^ 32 = 0 then N / 2 ^ 32 else N / 2 ^ 32 / 2 * 2 + 1

private theorem sums {k p q u v r t : Nat} (kle : k ≤ 32) (a : u = k * 2 ^ 23 + p) (b : u = 149 * 2 ^ 23 + q) (c : q = v) (d : v = 32 * 2 ^ 23 + r)
    (e : t = 149 * 2 ^ 23 + r) : p = (32 - k) * 2 ^ 23 + t := by omega

/-- The rounding of an integer of 64 bits from its normalized high word. -/
theorem roundBits_word {x k : Nat} (kle : k ≤ 32) (lo : 2 ^ 62 ≤ x * 2 ^ k) (hi : x * 2 ^ k < 2 ^ 64) :
    FPFormat.single.roundBits false (x * 2 ^ 149) 1 =
      (32 - k) * 2 ^ 23 + FPFormat.single.roundBits false (sticky (x * 2 ^ k) * 2 ^ 149) 1 := by
  have frac : FPFormat.single.frac = 23 := rfl
  have pk := Nat.two_pow_pos k
  have x1 : 0 < x := Nat.pos_of_ne_zero fun z => by subst z; omega
  have a := roundBits_shift .single false (a := x * 2 ^ 149) k (by
    rw [frac]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) (Nat.le_mul_of_pos_left _ x1))
  rw [show x * 2 ^ 149 * 2 ^ k = x * 2 ^ k * 2 ^ 149 by ac_rfl] at a
  generalize x * 2 ^ k = N at *
  have b := roundBits_shift .single false (a := N) 149 (by rw [frac]; omega)
  have c := roundBits_sticky false (h := N / 2 ^ 32) (l := N % 2 ^ 32) (by omega) (by omega) (by omega)
  rw [show N / 2 ^ 32 * 2 ^ 32 + N % 2 ^ 32 = N by omega] at c
  rw [show (if N % 2 ^ 32 = 0 then N / 2 ^ 32 else N / 2 ^ 32 / 2 * 2 + 1) = sticky N from rfl] at c
  have w : 2 ^ 30 ≤ sticky N := by unfold sticky; split <;> omega
  have d := roundBits_shift .single false (a := sticky N) 32 (by rw [frac]; omega)
  have e := roundBits_shift .single false (a := sticky N) 149 (by rw [frac]; omega)
  rw [frac] at a b d e
  exact sums kle a b c d e

/-- G_FLDEXP of a number without a sign. -/
theorem ldexp_number {p j : Nat} (fin : p < 255 * 2 ^ 23) (small : j ≤ 4096) :
    (FloatingFold.ldexp 1 (BitVec.ofNat 32 p) (j : Int)).1 =
      BitVec.ofNat 32 (if p = 0 then 0 else FPFormat.single.round false (FPFormat.single.magUnits p * 2 ^ j) 1) := by
  have t : (BitVec.ofNat 32 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨n, i, s⟩ := number_finite (r := BitVec.ofNat 32 p) (by rwa [t])
  have m : magnitude (BitVec.ofNat 32 p) = p := by rw [magnitude, t, Nat.mod_eq_of_lt]; simp; omega
  have u : units (BitVec.ofNat 32 p) = FPFormat.single.magUnits p := by rw [units_mag, t, Nat.mod_eq_of_lt (by omega)]
  simp only [FloatingFold.ldexp, n, i, s, FloatingFold.zero, m, u, Bool.false_or, Bool.false_eq_true, ite_false]
  by_cases z : p = 0
  · simp [z]
  · rw [ite_eq_right z, ite_eq_right (by simpa using z), ite_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [show min 4096 (j : Int).natAbs = j by omega, Nat.shiftLeft_eq]
    refine (pack_round (f := .single) (by decide) false _ 1).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [FPFormat.round_eq]
    have tp : FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 := by decide
    rw [tp]
    simp only [Bool.false_eq_true, ite_false]
    omega

/-- The integer value of a word without a sign, and its rounded pattern. -/
theorem convert_scaled {w j : Nat} (lw : w < 2 ^ 32) (w1 : 2 ^ 23 ≤ w) (hj : j ≤ 32) :
    (FloatingFold.ldexp 1 (fromInteger 32 (w : Int)) (j : Int)).1 =
      BitVec.ofNat 32 (j * 2 ^ 23 + FPFormat.single.roundBits false (w * 2 ^ 149) 1) := by
  obtain ⟨e, fin⟩ := integer_round (i := w) (by omega)
  have bot : 2 ^ 149 ≤ FPFormat.single.magUnits (FPFormat.single.roundBits false (w * 2 ^ 149) 1) :=
    fl_ge (rep_pow 149) (Nat.le_mul_of_pos_left _ (by omega))
  have up : FPFormat.single.magUnits (FPFormat.single.roundBits false (w * 2 ^ 149) 1) ≤ 2 ^ 181 :=
    fl_le (rep_pow 181) (by
      have := Nat.mul_le_mul_right (2 ^ 149) (Nat.le_of_lt lw)
      rwa [← Nat.pow_add] at this)
  rw [e, ldexp_number fin (by omega)]
  generalize hp : FPFormat.single.roundBits false (w * 2 ^ 149) 1 = p at *
  have z : p ≠ 0 := by
    intro z
    rw [z, show FPFormat.single.magUnits 0 = 0 by decide] at bot
    exact absurd bot (by decide +kernel)
  rw [ite_eq_right z]
  have s := roundBits_shift .single false (a := FPFormat.single.magUnits p) j
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) bot)
  have x := FPFormat.single.roundBits_exact false p (b := 1) (by decide)
  rw [Nat.mul_one] at x
  rw [x] at s
  have f := round_finite (a := FPFormat.single.magUnits p * 2 ^ j) (b := 1) (by decide) (by
    rw [Nat.mul_one]
    refine Nat.le_trans (Nat.mul_le_mul up (Nat.pow_le_pow_right (show 0 < 2 by decide) hj)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide))
  rw [show j * 2 ^ 23 + p = j * 2 ^ FPFormat.single.frac + p from rfl, ← s, ← f.1, FPFormat.roundSign_eq _ (by decide)]
  rfl

/-- The shift that normalizes the integer: the leading zeros of the high word. -/
def lead (x : BitVec 64) : BitVec 32 := BitVec.ofNat 32 (if up x = 0#32 then 32 else (up x).clz.toNat)

theorem lead_le (x : BitVec 64) : (lead x).toNat ≤ 32 := by
  rw [lead]
  split
  · decide
  · have := BitVec.le_def.1 (BitVec.clz_le (x := up x))
    rw [BitVec.toNat_ofNat]
    simp at this ⊢
    omega

theorem normalized {x : BitVec 64} (nz : up x ≠ 0#32) : 2 ^ 63 ≤ x.toNat * 2 ^ (lead x).toNat ∧ x.toNat * 2 ^ (lead x).toNat < 2 ^ 64 := by
  have lo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := up x) (by decide) nz
  have hi := BitVec.toNat_lt_two_pow_sub_clz (x := up x)
  have lt : (up x).clz.toNat < 32 := by
    have := BitVec.lt_def.1 ((BitVec.clz_lt_iff_ne_zero (x := up x)).2 nz)
    simpa using this
  have e : (lead x).toNat = (up x).clz.toNat := by rw [lead, ite_eq_right nz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e]
  generalize (up x).clz.toNat = c at *
  have w := words_nat x
  have l := (low x).isLt
  have a := Nat.mul_le_mul_right (2 ^ c) lo
  have b := Nat.mul_le_mul_right (2 ^ c) (Nat.succ_le_of_lt hi)
  rw [← Nat.pow_add, show 32 - 1 - c + c = 31 by omega] at a
  rw [← Nat.pow_add, show 32 - c + c = 32 by omega, Nat.succ_mul] at b
  have d := Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos c)
  rw [w, Nat.add_mul, Nat.mul_right_comm]
  have p := Nat.two_pow_pos c
  generalize (up x).toNat * 2 ^ c = A at *
  generalize (low x).toNat * 2 ^ c = B at *
  constructor
  · omega
  · have : 2 ^ 32 * 2 ^ c ≤ 2 ^ 32 * (2 ^ 32 - A) := Nat.mul_le_mul_left _ (by omega)
    omega

private theorem or_one (n : Nat) : n ||| 1 = n / 2 * 2 + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i => 
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (n / 2 * 2 + 1) / 2 = n / 2 by omega]
    simp

/-- The high word with the sticky bit of the low word. -/
def joined (n : BitVec 64) : BitVec 32 := up n ||| (if (1#32).ult (low n) then 1#32 else low n)

theorem joined_sticky (n : BitVec 64) : (joined n).toNat = sticky n.toNat := by
  have u := up_nat n
  have l := low_nat n
  rw [joined, sticky, ← u, ← l]
  have b : (if (1#32).ult (low n) = true then 1#32 else low n) = if (low n).toNat = 0 then 0#32 else 1#32 := by
    have iff : (1#32).ult (low n) = true ↔ 1 < (low n).toNat := by rw [BitVec.ult_iff_lt, BitVec.lt_def]; rfl
    apply BitVec.eq_of_toNat_eq
    by_cases c : 1 < (low n).toNat
    · rw [ite_eq_left (iff.2 c), ite_eq_right (by omega)]
    · rw [ite_eq_right (fun t => c (iff.1 t))]
      split
      · simpa
      · show _ = 1; omega
  rw [b]
  split
  · simp
  · rw [BitVec.toNat_or]
    show (up n).toNat ||| 1 = _
    have := or_one (up n).toNat
    omega

/-- The word of the lowering of G_UITOFP. -/
def word (x : BitVec 64) : BitVec 32 := joined (x <<< (lead x).toNat)

theorem word_sticky (x : BitVec 64) : (word x).toNat = sticky (x <<< (lead x).toNat).toNat := joined_sticky _

/-- G_UITOFP from 64 bits to binary32. -/
theorem uitofp64 (x : BitVec 64) :
    (FloatingFold.ldexp 1 (fromInteger 32 ((word x).toNat : Int)) (32#32 - lead x).toInt).1 = fromInteger 32 (x.toNat : Int) := by
  have kl := lead_le x
  have e : (32#32 - lead x).toInt = ((32 - (lead x).toNat : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_sub] <;> simp <;> omega
  have n : (x <<< (lead x).toNat).toNat = x.toNat * 2 ^ (lead x).toNat % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [e]
  by_cases z : up x = 0#32
  · have k : (lead x).toNat = 32 := by rw [lead, ite_eq_left z]; rfl
    have w := words_nat x
    rw [z] at w
    have l := (low x).isLt
    have s : (word x).toNat = x.toNat := by
      rw [word_sticky, n, k, sticky]
      simp at w
      split <;> omega
    rw [s, k]
    obtain ⟨e, fin⟩ := integer_round (i := x.toNat) (by have := x.isLt; omega)
    rw [e, ldexp_number fin (by decide)]
    split
    · next z => rw [z]
    · rw [Nat.pow_zero, Nat.mul_one, FPFormat.round_eq]
      have y := FPFormat.single.roundBits_exact false (FPFormat.single.roundBits false (x.toNat * 2 ^ 149) 1) (b := 1) (by decide)
      rw [Nat.mul_one] at y
      rw [y]
      have tp : FPFormat.single.top * 2 ^ FPFormat.single.frac = 255 * 2 ^ 23 := by decide
      rw [tp, Nat.min_eq_left (by omega)]
      simp
  · obtain ⟨lo, hi⟩ := normalized z
    rw [Nat.mod_eq_of_lt hi] at n
    have b := roundBits_word kl (by omega) hi
    have s := word_sticky x
    rw [n] at s
    rw [← s] at b
    have big : 2 ^ 23 ≤ (word x).toNat := by rw [s]; unfold sticky; split <;> omega
    rw [convert_scaled (word x).isLt big (by omega), (integer_round (i := x.toNat) (by have := x.isLt; omega)).1, b]

theorem number_of {i : Nat} (lt : i < 2 ^ 120) : nan (fromInteger 32 (i : Int)) = false := by
  obtain ⟨e, fin⟩ := integer_round lt
  refine (number_finite ?_).1
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fin

theorem lead_site (x : BitVec 64) :
    Op.umin.eval (choose (compareVal .eq (.val (up x)) (.val 0#32)) (.val 4294967295#32) (Count.leading.eval (.val (up x)))) (.val 32#32) =
      .val (lead x) := by
  have s := AMDGPUGMIR.scan_select false (.val (up x))
  rw [show AMDGPUGMIR.countOp false = .leading from rfl] at s
  change Op.umin.eval (choose (compareVal .eq (.val (up x)) (.val 0)) (.val 0xffffffff) _) _ = _
  rw [s]
  simp only [AMDGPUGMIR.scan, lead, Op.eval, strict]
  by_cases z : up x = 0#32
  · simp [z]
  · have le := BitVec.le_def.1 (BitVec.clz_le (x := up x))
    simp [z] at le ⊢
    by_cases c : (up x).clz.toNat < 32
    · rw [show (up x).clz.ult 32#32 = true from by rw [BitVec.ult_iff_lt, BitVec.lt_def]; exact c]; simp
    · rw [show (up x).clz.ult 32#32 = false from by rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt, BitVec.lt_def]; exact c]
      intro _
      apply BitVec.eq_of_toNat_eq
      simp
      omega

/-- The value of G_FLDEXP. -/
def scaleVal {w k : Nat} (a : Value w) (b : Value k) : Value w :=
  match a, b with
  | .val x, .val y => .val (if nan x then x else (FloatingFold.ldexp 1 x y.toInt).1)
  | _, _ => .poison

theorem eval_ldexp {w k : Nat} (e : Env) (a : Expr w) (b : Expr k) : (Expr.ldexp a b).eval e = scaleVal (a.eval e) (b.eval e) := by
  simp only [Expr.eval, scaleVal]
  try rfl

theorem uitofp64_site (x : BitVec 64) :
    scaleVal (convert false (Op.or.eval (extractBits 32 (shift (fun a b => a <<< b) (.val x) (.val (lead x))))
        (Op.umin.eval (.val 1#32) (extractBits 0 (shift (fun a b => a <<< b) (.val x) (.val (lead x)))))) : Value 32)
      (Op.sub.eval (.val 32#32) (.val (lead x))) = convert (w := 32) false (.val x) := by
  have sh : shift (fun a b => a <<< b) (.val x) (.val (lead x)) = .val (x <<< (lead x).toNat) :=
    shift_val _ _ _ (by have := lead_le x; omega)
  rw [sh]
  simp only [extractBits_val, BitVec.ushiftRight_zero, low_eq, low_shift, Op.eval, strict_val]
  change (Value.val (if nan (fromInteger 32 ((word x).toNat : Int)) = true then _ else (FloatingFold.ldexp 1 (fromInteger 32 ((word x).toNat : Int)) (32#32 - lead x).toInt).1)) = _
  rw [number_of (by have := (word x).isLt; omega), ite_eq_right (by decide), uitofp64]
  rfl

/-! ## Binary16 through binary32 -/

private theorem half_big {a b : Nat} (pos : 0 < b) (big : 2 ^ 48 * b ≤ a) : FPFormat.half.round false a b = 31 * 2 ^ 10 := by
  have q : 2 ^ 48 ≤ a / b := (Nat.le_div_iff_mul_le pos).2 big
  have l : 48 ≤ (a / b).log2 := (Nat.le_log2 (by omega)).2 q
  have m := Nat.mul_le_mul_right (2 ^ 10) (show 38 ≤ (a / b).log2 - 10 by omega)
  rw [FPFormat.round_eq, FPFormat.roundBits]
  have tp : FPFormat.half.top * 2 ^ FPFormat.half.frac = 31 * 2 ^ 10 ∧ FPFormat.half.frac = 10 := by decide
  rw [tp.1, tp.2]
  simp only [Bool.false_eq_true, ite_false]
  omega

theorem half_integer {i : Nat} (lt : i < 2 ^ 120) :
    castValue .single .half (fromInteger 32 (i : Int)).toNat = (fromInteger 16 (i : Int)).toNat := by
  obtain ⟨e, fin⟩ := integer_round lt
  have t : (fromInteger 32 (i : Int)).toNat = FPFormat.single.roundBits false (i * 2 ^ 149) 1 := by
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fin' : (fromInteger 32 (i : Int)).toNat < 255 * 2 ^ 23 := by rw [t]; exact fin
  obtain ⟨_, _, sg, u⟩ := number_facts fin'
  rw [castValue_round (by decide) (by decide) (by decide) (by have := (fromInteger 32 (i : Int)).isLt; exact this) (by
    simp only [FPFormat.exponent, FPFormat.top, FPFormat.single, Nat.reducePow, Nat.reduceSub] at fin' ⊢; omega), sg, u]
  rw [FPConvert.fromInteger_eq (.inl rfl), Int.natAbs_natCast, show decide ((i : Int) < 0) = false by simp]
  refine Eq.trans ?_ (pack_round (f := .half) (by decide) false _ 1).symm
  have o : FPFormat.single.one = 2 ^ 149 ∧ FPFormat.half.one = 2 ^ 24 ∧ scale FPFormat.half.width = 2 ^ 24 := by decide +kernel
  rw [show (0 == 1) = false from rfl, o.1, o.2.1, show scale 16 = 2 ^ 24 from o.2.2]
  by_cases c : i ≤ 2 ^ 24
  · rw [(integer_exact c).2]
    have := round_scale .half false (i * 2 ^ 24) 1 (c := 2 ^ 149) (Nat.two_pow_pos _)
    rw [Nat.one_mul] at this
    exact (congrArg (fun a => FPFormat.half.round false a (2 ^ 149)) (Nat.mul_right_comm _ _ _)).trans this
  · have big : 2 ^ 24 * 2 ^ 149 ≤ units (fromInteger 32 (i : Int)) := by
      rw [units_mag, t, Nat.mod_eq_of_lt (by omega)]
      exact fl_ge (Rep.mul _ (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))
    rw [half_big (Nat.two_pow_pos _), half_big (by decide)]
    · have := Nat.mul_le_mul_right (2 ^ 24) (show 2 ^ 24 ≤ i by omega)
      rw [Nat.mul_one]
      exact Nat.le_trans (by decide) this
    · have := Nat.mul_le_mul_right (2 ^ 24) big
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      rw [show 2 ^ 48 = 2 ^ 24 * 2 ^ 24 by decide, Nat.mul_right_comm]

/-- G_UITOFP from 64 bits to binary16 through binary32. An integer above 2^24 is infinite in binary16. -/
theorem half_site (env : FPEnv) (n : Nat) (x : BitVec 64) :
    siteValue 16 (castRun env ⟨"f32", 32, 23⟩ ⟨"f16", 16, 10⟩) n (convert (w := 32) false (.val x)) = convert false (.val x) := by
  have lt : x.toNat < 2 ^ 120 := by have := x.isLt; omega
  change siteValue 16 _ _ (.val (fromInteger 32 (x.toNat : Int))) = .val (fromInteger 16 (x.toNat : Int))
  change siteValue 16 (castRun env .single .half) _ _ = _
  rw [siteValue, castRun, (nan_single _).symm.trans (number_of lt), ite_eq_right (by decide), half_integer lt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

end WideConvert
end GMIR
