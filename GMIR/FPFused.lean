import GMIR.FPRound

/-!
G_FMA and G_FMAD (Phase 2.9, B3, 29B10 and 29B11).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde.

* `G_FMA`: GenericOpcodes.td, "Behaves like llvm fma intrinsic". LangRef.md, `llvm.fma`: the
  value of the IEEE 754 fusedMultiplyAdd operation. The exact `x * y + z` has ONE rounding.
* `G_FMAD`: GenericOpcodes.td, "Perform a * b + c, while getting the same result as the
  separately rounded operations, unlike G_FMA". `fmadRun` is thus G_FMUL, then G_FADD, with
  the NaN choices of the two. `LegalizerHelper::lowerFMad` makes these two instructions.

`fused_mul` and `fused_add` connect the definition with `FPFormat.arith`. `fmad_values` has the
operands of 29B10, where the two operations differ, and operands where they are equal.
-/

namespace GMIR

namespace FPFormat
variable (f : FPFormat)

theorem roundSign_scale (s a b : Nat) {c : Nat} (pos : 0 < c) : f.roundSign s (a * c) (b * c) = f.roundSign s a b := by
  have q : a * c / (b * c) = a / b := Nat.mul_div_mul_right a b pos
  have d : ∀ k, (b * c) <<< k = b <<< k * c := fun k => by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ac_rfl
  simp only [roundSign, q, d, roundQuotient_scale _ _ _ pos]

/-! ## Fused multiply and add -/

/-- `x * y + z` with one rounding, or `none` for an invalid operation. The operands are not NaNs. A
    magnitude is a number of units `1 / one ^ 2`. An exact zero from different signs is +0. -/
def fused (x y z : Nat) : Option Nat :=
  let p := (f.sign x + f.sign y) % 2
  let t := f.sign z
  if f.isInf x && f.isZero y || f.isZero x && f.isInf y then none
  else if f.isInf x || f.isInf y then if f.isInf z && t != p then none else some (f.inf p)
  else if f.isInf z then some z
  else
    let a := f.units x * f.units y
    let b := f.units z * f.one
    if p = t then some (f.roundSign p (a + b) f.one)
    else if a = b then some 0
    else if b < a then some (f.roundSign p (a - b) f.one)
    else some (f.roundSign t (b - a) f.one)

/-- `(x * y + z) * (n / d)` with one rounding, or `none` for an invalid operation. -/
def fusedBy (n d x y z : Nat) : Option Nat :=
  let p := (f.sign x + f.sign y) % 2
  let t := f.sign z
  if f.isInf x && f.isZero y || f.isZero x && f.isInf y then none
  else if f.isInf x || f.isInf y then if f.isInf z && t != p then none else some (f.inf p)
  else if f.isInf z then some z
  else
    let a := f.units x * f.units y
    let b := f.units z * f.one
    if p = t then some (f.roundSign p ((a + b) * n) (f.one * d))
    else if a = b then some 0
    else if b < a then some (f.roundSign p ((a - b) * n) (f.one * d))
    else some (f.roundSign t ((b - a) * n) (f.one * d))

/-- The factor 1 gives the operation without a scale. -/
theorem fusedBy_one (x y z : Nat) : f.fusedBy 1 1 x y z = f.fused x y z := by
  simp only [fusedBy, fused, Nat.mul_one]

/-- V_DIV_FMAS_F32 and V_DIV_FMAS_F64 if the condition bit is set. The result of the multiply and add has the factor
    `2 ^ 64` for `f32` and `2 ^ 128` for `f64`, or the inverse factor. The exponent of the addend selects one of the two.
    There is ONE rounding, after the scale. A scale of the rounded result would round a subnormal two times. The source is
    `divisionFmas` in RjArith/Amdgpu/Fp/Div.lean. tests/machine/DivisionBridge.lean compares the two. -/
def divFmas (x y z : Nat) : Option Nat :=
  let k := 2 ^ (if f.width = 32 then 64 else 128)
  if f.exponent z > f.bias then f.fusedBy k 1 x y z else f.fusedBy 1 k x y z

variable {f : FPFormat}

private theorem one_pos (f : FPFormat) : 0 < f.one := Nat.two_pow_pos _

private theorem round_zero (s b : Nat) (top : 0 < f.top) (pos : 0 < b) : f.roundSign s 0 b = f.zero s := by
  have r := round_small (f := f) s (m := 0) pos (Nat.two_pow_pos _) top
  rwa [Nat.zero_mul, Nat.add_zero] at r

/-- `x * y + -0` is `x * y`: the zero has no effect, also for a product that is a zero. -/
theorem fused_mul (h : f ∈ all) (x y : Nat) : f.fused x y (f.zero 1) = f.arith .mul x y := by
  obtain ⟨u, s, i, _⟩ := constants f h
  have p : (f.sign x + f.sign y) % 2 = 1 ∨ (f.sign x + f.sign y) % 2 = 0 := by omega
  simp only [fused, arith, u, s, i, Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
  split
  · rfl
  · split
    · rfl
    · rcases p with p | p
      · rw [p, ite_eq_left rfl]
      · rw [p, ite_eq_right (by decide)]
        split
        · next z =>
          rw [z, round_zero 0 _ (top_pos h) (one_pos f), zero, Nat.zero_mul]
        · next z => rw [ite_eq_left (Nat.pos_of_ne_zero z)]

/-- `x * 1 + z` is `x + z`. -/
theorem fused_add (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) {z : Nat} (lz : z < 2 ^ f.width) :
    f.fused x f.oneBits z = f.arith .add x z := by
  obtain ⟨_, _, _, _, _, _, _, _, u, s, i, e, _⟩ := constants f h
  have m : f.sign x % 2 = f.sign x := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have r : ∀ t a, f.roundSign t (a * f.one) f.one = f.roundSign t a 1 := fun t a => by
    have := roundSign_scale f t a 1 (one_pos f)
    rwa [Nat.one_mul] at this
  have add : f.units x * f.one + f.units z * f.one = (f.units x + f.units z) * f.one := (Nat.add_mul _ _ _).symm
  have sub : ∀ a b, a * f.one - b * f.one = (a - b) * f.one := fun a b => (Nat.sub_mul _ _ _).symm
  have eq : (f.units x * f.one = f.units z * f.one) = (f.units x = f.units z) :=
    propext (Nat.mul_left_inj (Nat.ne_of_gt (one_pos f)))
  have less : (f.units z * f.one < f.units x * f.one) = (f.units z < f.units x) :=
    propext (Nat.mul_lt_mul_right (one_pos f))
  simp only [fused, arith, sum, u, s, i, e, Bool.and_false, Bool.or_self, Bool.or_false, Bool.false_eq_true, ite_false,
    Nat.add_zero, m, add, sub, eq, less, r]
  cases j : f.isInf x with
  | true =>
    simp only [ite_true, inf_fields h lt j]
    by_cases c : f.sign x = f.sign z
    · simp only [c, bne_self_eq_false]
    · have a : (f.sign z != f.sign x) = true := bne_iff_ne.2 (Ne.symm c)
      have b : (f.sign x != f.sign z) = true := bne_iff_ne.2 c
      simp only [a, b]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases k : f.isInf z with
    | true =>
      simp only [ite_true]
      rw [inf_fields h lz k]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      split
      · next c => rw [c]
      · rfl

end FPFormat

/-! ## Operations -/

inductive FPFused where
  | fma | fmad
  deriving DecidableEq, Repr

namespace FPFused

def name : FPFused → String
  | fma => "fma" | fmad => "fmad"

/-- The choice bits. G_FMAD has the choices of two operations. -/
def coins (f : FPFormat) : FPFused → Nat
  | fma => f.coins | fmad => 2 * f.coins

end FPFused

/-- The value of G_FMA. The pin has two texts for `bf16`, the open point `bf16-fused` of tests/data/float-forms.json:

    * `APFloat::fusedMultiplyAdd` and the packed instructions have one rounding (`twice = false`).
    * AMDGPULegalizerInfo.cpp, `widenScalarFor({BF16}, F32)`: G_FPEXT, G_FMA of `f32` and G_FPTRUNC, so two roundings. -/
def fmaValue (twice : Bool) (f : FPFormat) (x y z : Nat) : Option Nat :=
  if twice = true ∧ f = .bfloat then
    (FPFormat.single.fused (x * 65536) (y * 65536) (z * 65536)).map (castValue .single .bfloat)
  else f.fused x y z

/-- G_FMA. -/
def fmaRun (env : FPEnv) (f : FPFormat) (x y z n : Nat) : Nat :=
  match if f.isNaN x || f.isNaN y || f.isNaN z then none else fmaValue env.doubled f x y z with
  | some r => r
  | none => nanResult f (env.payloads ("G_FMA:" ++ f.name) [x, y, z]) (f.nans [x, y, z]) n

/-- G_FMAD: G_FMUL with the low half of the choice, then G_FADD with the high half. The product is
    in a register of `width` bits. -/
def fmadRun (env : FPEnv) (f : FPFormat) (x y z n : Nat) : Nat :=
  arithRun env .add f (arithRun env .mul f x y (n % 2 ^ f.coins) % 2 ^ f.width) z (n / 2 ^ f.coins)

/-- The results of a G_FMA with a NaN operand, or of an invalid one, are the set of LangRef. -/
theorem fmaRun_nan_iff {env : FPEnv} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z r : Nat}
    (n : (if f.isNaN x || f.isNaN y || f.isNaN z then none else fmaValue env.doubled f x y z) = none) :
    (∃ k, k < 2 ^ f.coins ∧ fmaRun env f x y z k = r) ↔
      NaNAllowed f (env.payloads ("G_FMA:" ++ f.name) [x, y, z]) (f.nans [x, y, z]) r := by
  have size : 2 ^ f.coins = 2 ^ (f.frac - 1) * 8 ∧ 3 ≤ 2 ^ (f.frac - 1) := by
    simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have short : (f.nans [x, y, z]).length ≤ 2 ^ (f.frac - 1) := by
    rw [FPFormat.nans, List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) size.2
  rw [nanAllowed_iff short, size.1]
  simp only [fmaRun, n]

/-- 29B11: the results of G_FMAD are exactly the results of G_FMUL and then G_FADD. -/
theorem fmadRun_iff (env : FPEnv) (f : FPFormat) (x y z r : Nat) :
    (∃ k, k < 2 ^ FPFused.fmad.coins f ∧ fmadRun env f x y z k = r) ↔
      ∃ i j, i < 2 ^ f.coins ∧ j < 2 ^ f.coins ∧
        arithRun env .add f (arithRun env .mul f x y i % 2 ^ f.width) z j = r := by
  have two : 2 ^ FPFused.fmad.coins f = 2 ^ f.coins * 2 ^ f.coins := by
    rw [← Nat.pow_add, FPFused.coins, Nat.two_mul]
  have pos : 0 < 2 ^ f.coins := Nat.two_pow_pos _
  rw [two]
  constructor
  · rintro ⟨k, lt, e⟩
    exact ⟨k % 2 ^ f.coins, k / 2 ^ f.coins, Nat.mod_lt _ pos, Nat.div_lt_of_lt_mul lt, e⟩
  · rintro ⟨i, j, hi, hj, e⟩
    refine ⟨2 ^ f.coins * j + i, ?_, ?_⟩
    · calc 2 ^ f.coins * j + i < 2 ^ f.coins * j + 2 ^ f.coins := by omega
        _ = 2 ^ f.coins * (j + 1) := (Nat.mul_succ _ _).symm
        _ ≤ 2 ^ f.coins * 2 ^ f.coins := Nat.mul_le_mul_left _ hj
    · simp only [fmadRun, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div pos, Nat.div_eq_of_lt hi, Nat.add_zero, e]

/-! ## Values -/

namespace FPFormat

/-- The value of G_FMUL and then G_FADD if no result is a NaN. -/
def separate (f : FPFormat) (x y z : Nat) : Option Nat :=
  match f.arith .mul x y with
  | none => none
  | some p => f.arith .add p z

/-- 29B10: `(1 + ulp) * (1 - ulp / 2 * 2) + -1` for each format. The separate result is +0. The fused
    result is `-ulp ^ 2`. For `f32` this is `-2 ^ -46`. -/
theorem fused_values :
    single.separate 0x3f800001 0x3f7ffffe 0xbf800000 = some 0 ∧
    single.fused 0x3f800001 0x3f7ffffe 0xbf800000 = some 0xa8800000 ∧
    single.value 0xa8800000 = mkRat (-1) (2 ^ 46) ∧
    half.separate 0x3c01 0x3bfe 0xbc00 = some 0 ∧ half.fused 0x3c01 0x3bfe 0xbc00 = some 0x8010 ∧
    double.separate 0x3ff0000000000001 0x3feffffffffffffe 0xbff0000000000000 = some 0 ∧
    double.fused 0x3ff0000000000001 0x3feffffffffffffe 0xbff0000000000000 = some 0xb970000000000000 := by
  decide +kernel

/-- 29B11: exact products and sums, where the two operations agree: `2 * 3 + 4`, `inf * 1 + 1`, and the
    zeros. The last two are invalid for both. -/
theorem equal_values : ∀ t ∈ [(0x40000000, 0x40400000, 0x40800000, some 0x41200000),
      (0x7f800000, 0x3f800000, 0x3f800000, some 0x7f800000), (0x80000000, 0x3f800000, 0x80000000, some 0x80000000),
      (0x80000000, 0x3f800000, 0, some 0), (0x7f800000, 0, 0x3f800000, none), (0x7f800000, 0x3f800000, 0xff800000, none)],
    single.fused t.1 t.2.1 t.2.2.1 = t.2.2.2 ∧ single.separate t.1 t.2.1 t.2.2.1 = t.2.2.2 := by decide +kernel

/-- 29B11: the two readings of `bf16`. They differ for the first operands, and they agree for `2 * 3 + 4`. -/
theorem bfloat_values :
    fmaValue false .bfloat 0x3f88 0x3f88 0x2180 = some 0x3f91 ∧ fmaValue true .bfloat 0x3f88 0x3f88 0x2180 = some 0x3f90 ∧
    fmaValue false .bfloat 0x4000 0x4040 0x4080 = some 0x4120 ∧ fmaValue true .bfloat 0x4000 0x4040 0x4080 = some 0x4120 := by
  decide +kernel

/-- 29B11: an intermediate overflow. The fused result is finite. -/
theorem overflow_values :
    single.fused 0x7f7fffff 0x40000000 0xff7fffff = some 0x7f7fffff ∧
    single.separate 0x7f7fffff 0x40000000 0xff7fffff = some 0x7f800000 := by decide +kernel

end FPFormat
end GMIR
