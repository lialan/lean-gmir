import GMIR.FPExact

/-!
G_FADD, G_FSUB, G_FMUL, G_FDIV, G_FREM and G_FSQRT (Phase 2.9, B2, 29B05 to 29B09).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md: "Floating-Point
Environment" (round to nearest even, subnormals preserved), "Behavior of Floating-Point
NaN values", `fadd`, `fsub`, `fmul`, `fdiv` and `llvm.sqrt`.

* A result that is not a NaN is the exact result with ONE rounding.
* An invalid operation, such as 0/0, gives a NaN. It is not undefined behavior.
* A NaN result has the choices of `nanResult`.

`FPFormat.roundSign` uses `FloatingFold.roundQuotient`. `FloatingFold.pack` selects a format by
its width, so it has no `bf16`. `round_pack_*` state that the two agree on the other formats.
-/

namespace GMIR

/-! ## Rounding -/

namespace FPFormat
variable (f : FPFormat)

/-- The infinity and the zero with a sign. -/
def inf (s : Nat) : Nat := s * 2 ^ (f.width - 1) + f.top * 2 ^ f.frac
def zero (s : Nat) : Nat := s * 2 ^ (f.width - 1)

def isInf (x : Nat) : Bool := f.exponent x == f.top && f.fraction x == 0
def isZero (x : Nat) : Bool := f.exponent x == 0 && f.fraction x == 0

/-- The pattern for the magnitude `a / b` in units of the least subnormal: nearest, ties to even. It is
    `FPFormat.round` with the sign as a number (`roundSign_eq`). -/
def roundSign (s a b : Nat) : Nat :=
  let shift := (a / b).log2 - f.frac
  let bits := shift * 2 ^ f.frac + FloatingFold.roundQuotient 1 false a (b <<< shift)
  if f.top * 2 ^ f.frac ≤ bits then f.inf s else s * 2 ^ (f.width - 1) + bits

/-- The arithmetic operations and the conversions have one rounding. -/
theorem roundSign_eq {s : Nat} (hs : s < 2) (a b : Nat) : f.roundSign s a b = f.round (s == 1) a b := by
  have rq : ∀ d, FloatingFold.roundQuotient 1 (s == 1) a d = FloatingFold.roundQuotient 1 false a d := fun _ => rfl
  have sg : (if (s == 1) = true then 2 ^ (f.width - 1) else 0) = s * 2 ^ (f.width - 1) := by
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp
  simp only [roundSign, round, inf, rq, sg]
  split <;> omega

end FPFormat

/-- The integer that `roundSign` selects is nearest to `a / b`, and an equal distance gives an even one. -/
theorem roundQuotient_nearest (neg : Bool) (a : Nat) {b : Nat} (pos : 0 < b) :
    let q := FloatingFold.roundQuotient 1 neg a b
    2 * (q * b) ≤ 2 * a + b ∧ 2 * a ≤ 2 * (q * b) + b ∧
      (2 * (q * b) = 2 * a + b ∨ 2 * a = 2 * (q * b) + b → q % 2 = 0) := by
  have d := Nat.div_add_mod a b
  have r := Nat.mod_lt a pos
  rw [Nat.mul_comm] at d
  simp only [FloatingFold.roundQuotient]
  generalize a / b = q at *
  generalize a % b = m at *
  have s : (q + 1) * b = q * b + b := Nat.succ_mul q b
  split
  · next h =>
    simp only [bne_iff_ne, ne_eq, gt_iff_lt, Nat.reduceBEq, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    rw [s]
    generalize q * b = P at *
    omega
  · next h =>
    simp only [bne_iff_ne, ne_eq, gt_iff_lt, Nat.reduceBEq, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    generalize q * b = P at *
    omega

theorem roundQuotient_exact (rm : Nat) (neg : Bool) (q : Nat) {b : Nat} (pos : 0 < b) :
    FloatingFold.roundQuotient rm neg (q * b) b = q := by
  simp only [FloatingFold.roundQuotient, Nat.mul_div_cancel _ pos, Nat.mul_mod_left, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ite_false]

namespace FPFormat
variable {f : FPFormat}

/-- A magnitude with a significand of the format has no rounding. -/
theorem round_normal (s : Nat) {m j b : Nat} (pos : 0 < b) (lo : 2 ^ f.frac ≤ m) (hi : m < 2 * 2 ^ f.frac)
    (fits : j * 2 ^ f.frac + m < f.top * 2 ^ f.frac) :
    f.roundSign s (m * 2 ^ j * b) b = s * 2 ^ (f.width - 1) + (j * 2 ^ f.frac + m) := by
  have p : 0 < 2 ^ j := Nat.two_pow_pos j
  have h : 0 < 2 ^ f.frac := Nat.two_pow_pos _
  have ne : m * 2 ^ j ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) p)
  have log : (m * 2 ^ j).log2 = f.frac + j := by
    rw [Nat.log2_eq_iff ne]
    constructor
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ lo
    · have e : 2 ^ (f.frac + j + 1) = 2 * 2 ^ f.frac * 2 ^ j := by
        rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
      rw [e]; exact Nat.mul_lt_mul_of_pos_right hi p
  have shift : f.frac + j - f.frac = j := by omega
  have d : b <<< j = 2 ^ j * b := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have no : ¬ f.top * 2 ^ f.frac ≤ j * 2 ^ f.frac + m := by omega
  simp only [roundSign, Nat.mul_div_cancel _ pos, log, shift, d]
  rw [Nat.mul_assoc m, roundQuotient_exact 1 false m (Nat.mul_pos p pos), ite_eq_right no]

/-- A magnitude below the least normal value is a number of least subnormals. -/
theorem round_small (s : Nat) {m b : Nat} (pos : 0 < b) (hi : m < 2 ^ f.frac) (top : 0 < f.top) :
    f.roundSign s (m * b) b = s * 2 ^ (f.width - 1) + m := by
  have shift : m.log2 - f.frac = 0 := by
    by_cases z : m = 0
    · subst z; simp
    · have := (Nat.log2_lt z).2 hi; omega
  have le : 2 ^ f.frac ≤ f.top * 2 ^ f.frac := Nat.le_mul_of_pos_left _ top
  have no : ¬ f.top * 2 ^ f.frac ≤ 0 * 2 ^ f.frac + m := by omega
  simp only [roundSign, Nat.mul_div_cancel _ pos, shift, Nat.shiftLeft_zero]
  rw [roundQuotient_exact 1 false m pos, ite_eq_right no, Nat.zero_mul, Nat.zero_add]

theorem top_pos (h : f ∈ all) : 0 < f.top := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Each finite pattern is the rounding of its own value. `b` is a common factor. -/
theorem round_units (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (fin : f.exponent x ≠ f.top) {b : Nat}
    (pos : 0 < b) : f.roundSign (f.sign x) (f.units x * b) b = x := by
  have e := encode_fields h lt
  have m : f.fraction x < 2 ^ f.frac := Nat.mod_lt _ (Nat.two_pow_pos _)
  have le : f.exponent x ≤ f.top := by
    have := Nat.mod_lt (x / 2 ^ f.frac) (Nat.two_pow_pos (f.width - 1 - f.frac))
    unfold exponent top
    omega
  unfold encode at e
  unfold units
  split
  · next z =>
    rw [round_small _ pos m (top_pos h)]
    rw [z, Nat.zero_mul, Nat.add_zero] at e
    exact e
  · next z =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero z
    have step : (k + 1) * 2 ^ f.frac = k * 2 ^ f.frac + 2 ^ f.frac := Nat.succ_mul _ _
    have room : (k + 2) * 2 ^ f.frac ≤ f.top * 2 ^ f.frac := Nat.mul_le_mul_right _ (by omega)
    have two : (k + 2) * 2 ^ f.frac = k * 2 ^ f.frac + 2 ^ f.frac + 2 ^ f.frac := by
      rw [Nat.succ_mul, Nat.succ_mul]
    rw [hk, Nat.succ_sub_one, round_normal _ pos (by omega) (by omega) (by omega)]
    rw [hk, Nat.succ_eq_add_one, step] at e
    omega

end FPFormat

/-! ## The formats of `FloatingFold` -/

private theorem pack_eq {f : FPFormat} {w : Nat} (hw : f.width = w) (hf : FloatingFold.fraction w = f.frac)
    (hi : FloatingFold.infinity w = f.top * 2 ^ f.frac) (small : f.top * 2 ^ f.frac < 2 ^ (w - 1))
    (two : 2 ^ w = 2 * 2 ^ (w - 1)) {s : Nat} (hs : s < 2) (a b : Nat) :
    (FloatingFold.pack w 1 (s == 1) a b).1.toNat = f.roundSign s a b := by
  have neg : ∀ rm n, FloatingFold.roundQuotient rm n a b = FloatingFold.roundQuotient rm n a b := fun _ _ => rfl
  have rq : ∀ n d, FloatingFold.roundQuotient 1 n a d = FloatingFold.roundQuotient 1 false a d := fun _ _ => rfl
  have hid : FloatingFold.hidden w = 2 ^ f.frac := by rw [FloatingFold.hidden, hf]
  have sg : ∀ n, n < 2 ^ (w - 1) →
      (FloatingFold.withSign (s == 1) n : BitVec w).toNat = s * 2 ^ (w - 1) + n := by
    intro n lt
    rw [withSign_nat, two]
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl <;> simp only [Nat.reduceBEq, Bool.false_eq_true, ite_true, ite_false] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  simp only [FloatingFold.pack, FPFormat.roundSign, FPFormat.inf, hf, hid, hi, rq (s == 1), hw, ge_iff_le]
  split
  · simp only [Nat.reduceBEq, Bool.false_and, Bool.or_self, Bool.false_eq_true, ite_false]
    exact sg _ small
  · next h => exact sg _ (by omega)

theorem round_pack_half {s : Nat} (hs : s < 2) (a b : Nat) :
    (FloatingFold.pack 16 1 (s == 1) a b).1.toNat = FPFormat.half.roundSign s a b := by
  have r := @pack_eq .half 16 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s hs a b
  exact r
theorem round_pack_single {s : Nat} (hs : s < 2) (a b : Nat) :
    (FloatingFold.pack 32 1 (s == 1) a b).1.toNat = FPFormat.single.roundSign s a b := by
  have r := @pack_eq .single 32 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s hs a b
  exact r
theorem round_pack_double {s : Nat} (hs : s < 2) (a b : Nat) :
    (FloatingFold.pack 64 1 (s == 1) a b).1.toNat = FPFormat.double.roundSign s a b := by
  have r := @pack_eq .double 64 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s hs a b
  exact r

/-! ## Square root of an integer

`RjArith.Float.Exact.isqrt` in lean-rj-arith has the same algorithm, and docs/phase29/assets.md finds no theorem
about it. This checkout does not have that dependency, so the definition is here with its proof (`isqrt_spec`). -/

def isqrtFrom (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r => isqrtFrom n i (if (r + 2 ^ i) * (r + 2 ^ i) ≤ n then r + 2 ^ i else r)

def isqrt (n : Nat) : Nat := isqrtFrom n (n.log2 / 2 + 1) 0

private theorem isqrtFrom_spec (n : Nat) : ∀ i r, r * r ≤ n → n < (r + 2 ^ i) * (r + 2 ^ i) →
    isqrtFrom n i r * isqrtFrom n i r ≤ n ∧ n < (isqrtFrom n i r + 1) * (isqrtFrom n i r + 1)
  | 0, _, lo, hi => ⟨lo, hi⟩
  | i + 1, r, lo, hi => by
    unfold isqrtFrom
    split
    · next h =>
      refine isqrtFrom_spec n i _ h ?_
      have e : r + 2 ^ i + 2 ^ i = r + 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
      rw [e]; exact hi
    · next h => exact isqrtFrom_spec n i r lo (Nat.lt_of_not_le h)

theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  refine isqrtFrom_spec n _ 0 (Nat.zero_le _) ?_
  rw [Nat.zero_add, ← Nat.pow_add]
  by_cases z : n = 0
  · subst z; exact Nat.two_pow_pos _
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

/-- Twice the root, with the last bit for an inexact root. -/
def rootProxy (n : Nat) : Nat := 2 * isqrt n + if isqrt n * isqrt n = n then 0 else 1

/-- The number `rootProxy n / 2` and the real square root of `n` have the same order to each integer
    `c`, so they have the same rounding if each limit between two results is an integer. -/
theorem rootProxy_order (n c : Nat) :
    (rootProxy n < 2 * c ↔ n < c * c) ∧ (rootProxy n = 2 * c ↔ n = c * c) := by
  obtain ⟨lo, hi⟩ := isqrt_spec n
  unfold rootProxy
  generalize isqrt n = r at *
  have mono : ∀ a b : Nat, a ≤ b → a * a ≤ b * b := fun a b h => Nat.mul_le_mul h h
  by_cases h : c ≤ r
  · have a := mono c r h
    by_cases e : c = r
    · subst e; constructor <;> constructor <;> intro x <;> split at * <;> omega
    · have b := mono (c + 1) r (by omega)
      have g : c * c < (c + 1) * (c + 1) := Nat.mul_lt_mul'' (Nat.lt_succ_self c) (Nat.lt_succ_self c)
      constructor <;> constructor <;> intro x <;> split at * <;> omega
  · have a := mono (r + 1) c (by omega)
    constructor <;> constructor <;> intro x <;> split at * <;> omega

/-! ## Operations -/

inductive FPArithOp where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

def FPArithOp.name : FPArithOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
def FPArithOp.key : FPArithOp → String
  | .add => "G_FADD" | .sub => "G_FSUB" | .mul => "G_FMUL" | .div => "G_FDIV" | .rem => "G_FREM"

namespace FPFormat
variable (f : FPFormat)

/-- `x` plus the value with the sign `t` and the magnitude of `y`. An exact zero from different signs is +0. -/
def sum (x t y : Nat) : Option Nat :=
  if f.isInf x then if f.isInf y && f.sign x != t then none else some x
  else if f.isInf y then some (f.inf t)
  else if f.sign x = t then some (f.roundSign t (f.units x + f.units y) 1)
  else if f.units x = f.units y then some 0
  else if f.units y < f.units x then some (f.roundSign (f.sign x) (f.units x - f.units y) 1)
  else some (f.roundSign t (f.units y - f.units x) 1)

/-- The result for two operands that are not NaNs, or `none` for an invalid operation. -/
def arith (op : FPArithOp) (x y : Nat) : Option Nat :=
  let s := (f.sign x + f.sign y) % 2
  match op with
  | .add => f.sum x (f.sign y) y
  | .sub => f.sum x (1 - f.sign y) y
  | .mul =>
    if f.isInf x && f.isZero y || f.isZero x && f.isInf y then none
    else if f.isInf x || f.isInf y then some (f.inf s)
    else some (f.roundSign s (f.units x * f.units y) f.one)
  | .div =>
    if f.isInf x && f.isInf y || f.isZero x && f.isZero y then none
    else if f.isInf x || f.isZero y then some (f.inf s)
    else if f.isInf y then some (f.zero s)
    else some (f.roundSign s (f.units x * f.one) (f.units y))
  | .rem =>
    -- Truncate the quotient toward zero. In common subnormal units the
    -- magnitudes are integers and even an exact zero keeps the dividend sign.
    if f.isInf x || f.isZero y then none
    else if f.isInf y then some x
    else some (f.roundSign (f.sign x) (f.units x % f.units y) 1)

/-- The square root of a value that is not a NaN. The root of -0 is -0. The magnitude in units is the root
    of `units x * one`. The factor 4 gives half units, because a limit between two results can be one. -/
def root (x : Nat) : Option Nat :=
  if f.isZero x then some x
  else if f.sign x = 1 then none
  else if f.isInf x then some x
  else some (f.roundSign 0 (rootProxy (4 * (f.units x * f.one))) 4)

/-- The operands that are NaNs, as `nanResult` reads them. -/
def nans (xs : List Nat) : List (Nat × Nat) := (xs.filter f.isNaN).map fun x => (f.quietBit x, f.payload x)

end FPFormat

def arithKey (op : FPArithOp) (f : FPFormat) : String := op.key ++ ":" ++ f.name

/-- G_FADD, G_FSUB, G_FMUL, G_FDIV and G_FREM. -/
def arithRun (env : FPEnv) (op : FPArithOp) (f : FPFormat) (x y n : Nat) : Nat :=
  match if f.isNaN x || f.isNaN y then none else f.arith op x y with
  | some r => r
  | none => nanResult f (env.extra (arithKey op f) [x, y]) (f.nans [x, y]) n

/-- G_FSQRT. -/
def rootRun (env : FPEnv) (f : FPFormat) (x n : Nat) : Nat :=
  match if f.isNaN x then none else f.root x with
  | some r => r
  | none => nanResult f (env.extra ("G_FSQRT:" ++ f.name) [x]) (f.nans [x]) n

private theorem coins_size {f : FPFormat} (h : f ∈ FPFormat.all) :
    2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 2 ≤ 2 ^ (f.frac - 1) := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The results of an operation with a NaN operand, or of an invalid one, are the set of LangRef. -/
theorem arithRun_nan_iff {env : FPEnv} {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z : Nat}
    (n : (if f.isNaN x || f.isNaN y then none else f.arith op x y) = none) :
    (∃ k, k < 2 ^ f.coins ∧ arithRun env op f x y k = z) ↔
      NaNAllowed f (env.extra (arithKey op f) [x, y]) (f.nans [x, y]) z := by
  obtain ⟨size, two⟩ := coins_size h
  have short : (f.nans [x, y]).length ≤ 2 ^ (f.frac - 1) := by
    rw [FPFormat.nans, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) two
  rw [nanAllowed_iff short, size]
  simp only [arithRun, n]

theorem rootRun_nan_iff {env : FPEnv} {f : FPFormat} (h : f ∈ FPFormat.all) {x z : Nat}
    (n : (if f.isNaN x then none else f.root x) = none) :
    (∃ k, k < 2 ^ f.coins ∧ rootRun env f x k = z) ↔
      NaNAllowed f (env.extra ("G_FSQRT:" ++ f.name) [x]) (f.nans [x]) z := by
  obtain ⟨size, two⟩ := coins_size h
  have short : (f.nans [x]).length ≤ 2 ^ (f.frac - 1) := by
    rw [FPFormat.nans, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (by simp) two)
  rw [nanAllowed_iff short, size]
  simp only [rootRun, n]

/-- An invalid operation on operands that are not NaNs gives a quiet NaN, for each target. -/
theorem nanResult_invalid (f : FPFormat) (extra : Nat → Bool) (n : Nat) :
    ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), nanResult f extra [] n = f.nan s 1 p := by
  have a := nanResult_allowed f extra [] n
  generalize nanResult f extra [] n = y at a
  cases a with
  | preferred hs => exact ⟨_, hs, 0, Nat.two_pow_pos _, rfl⟩
  | quieting _ mem => cases mem
  | unchanged _ mem _ => cases mem
  | extra hs lt _ => exact ⟨_, hs, _, lt, rfl⟩

/-! ## Operations that return their operand

29B05 to 29B07: `x + -0`, `x - +0`, `x * 1` and `x / 1`, for each format and each `x`. -/

namespace FPFormat
variable {f : FPFormat}

theorem finite_of {x : Nat} (n : f.isNaN x = false) (i : f.isInf x = false) : f.exponent x ≠ f.top := by
  intro e
  simp only [isNaN, isInf, e, beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at n i
  exact i n

theorem inf_fields (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (i : f.isInf x = true) : f.inf (f.sign x) = x := by
  simp only [isInf, Bool.and_eq_true, beq_iff_eq] at i
  have e := encode_fields h lt
  rw [i.1, i.2] at e
  exact e

/-- The operand 1. -/
def oneBits (f : FPFormat) : Nat := f.bias * 2 ^ f.frac

theorem constants : ∀ f ∈ all, f.units (f.zero 1) = 0 ∧ f.sign (f.zero 1) = 1 ∧ f.isInf (f.zero 1) = false ∧
    f.isNaN (f.zero 1) = false ∧ f.units 0 = 0 ∧ f.sign 0 = 0 ∧ f.isInf 0 = false ∧ f.isNaN 0 = false ∧
    f.units f.oneBits = f.one ∧ f.sign f.oneBits = 0 ∧ f.isInf f.oneBits = false ∧
    f.isZero f.oneBits = false ∧ f.isNaN f.oneBits = false := by decide +kernel

theorem sum_zero (h : f ∈ all) {x y : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) (u : f.units y = 0)
    (i : f.isInf y = false) : f.sum x 1 y = some x := by
  unfold sum
  cases j : f.isInf x with
  | true => simp only [i, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
  | false =>
    have r := round_units h lt (finite_of n j) Nat.one_pos
    rw [Nat.mul_one] at r
    have s : f.sign x < 2 := Nat.mod_lt _ (by decide)
    simp only [i, u, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.sub_zero]
    split
    · next e => rw [e] at r; rw [r]
    · next e =>
      have z : f.sign x = 0 := by omega
      split
      · next v =>
        rw [z, v] at r
        have small := round_small (f := f) 0 (m := 0) Nat.one_pos (Nat.two_pow_pos _) (top_pos h)
        rw [Nat.zero_mul] at small
        rw [← r, small, Nat.zero_mul]
      · next v => rw [ite_eq_left (Nat.pos_of_ne_zero v), r]

theorem arith_add_zero (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .add x (f.zero 1) = some x := by
  obtain ⟨u, s, i, _⟩ := constants f h
  simp only [arith, s]
  exact sum_zero h lt n u i

theorem arith_sub_zero (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .sub x 0 = some x := by
  obtain ⟨_, _, _, _, u, s, i, _⟩ := constants f h
  simp only [arith, s]
  exact sum_zero h lt n u i

private theorem one_pos (f : FPFormat) : 0 < f.one := Nat.two_pow_pos _

theorem arith_mul_one (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .mul x f.oneBits = some x := by
  obtain ⟨_, _, _, _, _, _, _, _, u, s, i, z, _⟩ := constants f h
  have m : f.sign x % 2 = f.sign x := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  simp only [arith, s, i, z, u, Bool.and_false, Bool.or_self, Bool.or_false, Bool.false_eq_true, ite_false,
    Nat.add_zero, m]
  cases j : f.isInf x with
  | true => rw [ite_eq_left rfl, inf_fields h lt j]
  | false => rw [ite_eq_right (by decide), round_units h lt (finite_of n j) (one_pos f)]

theorem arith_div_one (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) (n : f.isNaN x = false) :
    f.arith .div x f.oneBits = some x := by
  obtain ⟨_, _, _, _, _, _, _, _, u, s, i, z, _⟩ := constants f h
  have m : f.sign x % 2 = f.sign x := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  simp only [arith, s, i, z, u, Bool.and_false, Bool.or_self, Bool.or_false, Bool.false_eq_true, ite_false,
    Nat.add_zero, m]
  cases j : f.isInf x with
  | true => rw [ite_eq_left rfl, inf_fields h lt j]
  | false => rw [ite_eq_right (by decide), round_units h lt (finite_of n j) (one_pos f)]

end FPFormat

/-- An operation that keeps each operand that is not a NaN has a choice that keeps each operand. -/
theorem arithRun_keep (env : FPEnv) {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {c x : Nat}
    (nc : f.isNaN c = false) (lt : x < 2 ^ f.width) (keep : f.isNaN x = false → f.arith op x c = some x) :
    ∃ n, n < 2 ^ f.coins ∧ arithRun env op f x c n = x := by
  cases n : f.isNaN x with
  | false =>
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    simp only [arithRun, n, nc, Bool.or_self, Bool.false_eq_true, ite_false, keep n]
  | true =>
    refine (arithRun_nan_iff h (by simp only [n, Bool.true_or, ite_true])).2 ?_
    have e := FPFormat.nan_fields h lt n
    have mem : (f.quietBit x, f.payload x) ∈ f.nans [x, c] := by simp [FPFormat.nans, n]
    have s : f.sign x < 2 := Nat.mod_lt _ (by decide)
    have a := NaNAllowed.unchanged (f := f) (extra := env.extra (arithKey op f) [x, c]) s mem fun q p => by
      have d := Nat.div_add_mod (f.fraction x) (2 ^ (f.frac - 1))
      have z : f.fraction x = 0 := by
        rw [← d]
        show 2 ^ (f.frac - 1) * f.quietBit x + f.payload x = 0
        rw [q, p, Nat.mul_zero]
      simp [FPFormat.isNaN, z] at n
    rwa [e] at a

/-! ## 29B05 to 29B08: values

The lists have the four formats in the order `f16`, `bf16`, `f32`, `f64`. -/

/-- An exact result, a rounded result, a cancellation and the sum of the two zeros. -/
theorem add_values :
    FPFormat.half.arith .add 0x3c00 0x4000 = some 0x4200 ∧ FPFormat.half.arith .add 0x6800 0x3c00 = some 0x6800 ∧
    FPFormat.half.arith .sub 0x3c00 0x3c00 = some 0 ∧ FPFormat.half.arith .add 0x8000 0 = some 0 ∧
    FPFormat.half.arith .add 0x8000 0x8000 = some 0x8000 ∧ FPFormat.half.arith .add 0x7c00 0xfc00 = none ∧
    FPFormat.half.arith .add 0x7bff 0x7bff = some 0x7c00 ∧
    FPFormat.bfloat.arith .add 0x3f80 0x4000 = some 0x4040 ∧ FPFormat.bfloat.arith .add 0x4380 0x3f80 = some 0x4380 ∧
    FPFormat.single.arith .add 0x3f800000 0x40000000 = some 0x40400000 ∧
    FPFormat.single.arith .add 0x4b800000 0x3f800000 = some 0x4b800000 ∧
    FPFormat.double.arith .add 0x3ff0000000000000 0x4000000000000000 = some 0x4008000000000000 ∧
    FPFormat.double.arith .add 0x4340000000000000 0x3ff0000000000000 = some 0x4340000000000000 := by decide +kernel

/-- An exact product, a rounded one, an overflow, an underflow and an invalid product. -/
theorem mul_values :
    FPFormat.half.arith .mul 0x3e00 0x3e00 = some 0x4080 ∧ FPFormat.half.arith .mul 0x3c01 0x3c01 = some 0x3c02 ∧
    FPFormat.half.arith .mul 0x7bff 0x4000 = some 0x7c00 ∧ FPFormat.half.arith .mul 0x0001 0x3800 = some 0 ∧
    FPFormat.half.arith .mul 0x8001 0x3800 = some 0x8000 ∧ FPFormat.half.arith .mul 0x0003 0x3800 = some 2 ∧
    FPFormat.half.arith .mul 0x7c00 0 = none ∧
    FPFormat.bfloat.arith .mul 0x3f81 0x3f81 = some 0x3f82 ∧
    FPFormat.single.arith .mul 0x3f800001 0x3f800001 = some 0x3f800002 ∧
    FPFormat.single.arith .mul 0x7f7fffff 0x40000000 = some 0x7f800000 ∧
    FPFormat.double.arith .mul 1 0x3fe0000000000000 = some 0 := by decide +kernel

/-- Remainders preserve the dividend sign even for zero and subnormal results. -/
theorem rem_values :
    FPFormat.half.arith .rem 0x4780 0x4000 = some 0x3e00 ∧
    FPFormat.half.arith .rem 0xc780 0xc000 = some 0xbe00 ∧
    FPFormat.half.arith .rem 0xc400 0x4000 = some 0x8000 ∧
    FPFormat.half.arith .rem 0x8003 2 = some 0x8001 ∧
    FPFormat.half.arith .rem 0x8000 0x7c00 = some 0x8000 ∧
    FPFormat.half.arith .rem 0x7c00 0x4000 = none ∧
    FPFormat.half.arith .rem 0x4000 0x8000 = none ∧
    FPFormat.single.arith .rem 0x40b00000 0xc0000000 = some 0x3fc00000 ∧
    FPFormat.double.arith .rem 0x7fefffffffffffff 1 = some 0 := by decide +kernel

/-- A division by zero gives an infinity. 0/0 and inf/inf are invalid. 1/3 is rounded. -/
theorem div_values :
    FPFormat.half.arith .div 0x3c00 0 = some 0x7c00 ∧ FPFormat.half.arith .div 0x3c00 0x8000 = some 0xfc00 ∧
    FPFormat.half.arith .div 0 0 = none ∧ FPFormat.half.arith .div 0x7c00 0xfc00 = none ∧
    FPFormat.half.arith .div 0xbc00 0x7c00 = some 0x8000 ∧ FPFormat.half.arith .div 0x4200 0x4000 = some 0x3e00 ∧
    FPFormat.half.arith .div 0x3c00 0x4200 = some 0x3555 ∧ FPFormat.bfloat.arith .div 0x3f80 0x4040 = some 0x3eab ∧
    FPFormat.single.arith .div 0x3f800000 0x40400000 = some 0x3eaaaaab ∧
    FPFormat.double.arith .div 0x3ff0000000000000 0x4008000000000000 = some 0x3fd5555555555555 := by decide +kernel

/-- The roots of the zeros, 4, 2, a negative value, infinity, the least subnormal and the least normal value. -/
theorem root_values :
    [0, 0x8000, 0x4400, 0x4000, 0xc400, 0x7c00, 0xfc00, 0x0001, 0x03ff, 0x0400].map FPFormat.half.root =
      [some 0, some 0x8000, some 0x4000, some 0x3da8, none, some 0x7c00, none, some 0x0c00, some 0x1fff, some 0x2000] ∧
    [0x4080, 0x4000, 0xbf80].map FPFormat.bfloat.root = [some 0x4000, some 0x3fb5, none] ∧
    [0x40800000, 0x40000000, 0xbf800000, 1].map FPFormat.single.root =
      [some 0x40000000, some 0x3fb504f3, none, some 0x1a3504f3] ∧
    [0x4010000000000000, 0x4000000000000000, 0xbff0000000000000, 1].map FPFormat.double.root =
      [some 0x4000000000000000, some 0x3ff6a09e667f3bcd, none, some 0x1e60000000000000] := by decide +kernel

end GMIR
