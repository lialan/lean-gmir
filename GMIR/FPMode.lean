import GMIR.FPSemantics

/-!
Denormal modes of floating-point operations (Phase 2.9, A3, 29A10 and 29A11).

The source is LangRef.md of the model pin, "denormal_fpenv" and "Floating-Point
Environment". A mode has two parts, and `f32` can have its own mode.

* Input: "a floating-point operation must treat any input denormal value as zero".
  The operation has no choice.
* Output: "denormal outputs may be flushed to zero. It is not mandated". The
  operation has a choice, and a flushed result respects the sign of the mode.

`dynamic` has no constructor. The importer must reject it: there is no default for it.
A bit operation (`fneg`, `fabs`, `bitcast`, a copy) does not depend on the mode.

The sources of the pin do not agree on three points (`openPoints` in
docs/phase29/forms.json, `flush-widened` and `flush-canonicalize`). Each one is a
field of `FPEnv`, so a claim holds for each reading.
-/

namespace GMIR
open RegionCore

/-- One part of a mode: `ieee`, `preservesign` or `positivezero`. -/
inductive Flush where
  | ieee | preserveSign | positiveZero
  deriving DecidableEq, Repr

def Flush.name : Flush → String
  | .ieee => "ieee"
  | .preserveSign => "preservesign"
  | .positiveZero => "positivezero"

def FPFormat.subnormal (f : FPFormat) (x : Nat) : Bool := f.exponent x == 0 && f.fraction x != 0

/-- The zero that replaces the subnormal value `x`. -/
def Flush.zero (m : Flush) (f : FPFormat) (x : Nat) : Nat :=
  if m = .preserveSign then f.sign x * 2 ^ (f.width - 1) else 0

/-- The value that an operation reads. -/
def Flush.input (m : Flush) (f : FPFormat) (x : Nat) : Nat :=
  if m ≠ .ieee ∧ f.subnormal x = true then m.zero f x else x

/-- The result of an operation. An odd choice number flushes a subnormal result. -/
def Flush.output (m : Flush) (f : FPFormat) (y n : Nat) : Nat :=
  if m ≠ .ieee ∧ f.subnormal y = true ∧ n % 2 = 1 then m.zero f y else y

/-- The mode with a zero of the same sign. -/
def Flush.signed (m : Flush) : Flush := if m = .positiveZero then .preserveSign else m

/-! ## Operations -/

/-- A conversion of a value that is not a NaN. `i` is the input mode of format `a`, and `o` is the
    output mode of format `b`. `w` is the input mode that applies in the reading `widened`, the lowering of
    the pin. It is `ieee` for a direct conversion between `bf16` and `f32`: the lowering calculates the
    result from the bits of the operand (`castAt_widened`). Its one comparison, `FCMP_UNO`, only finds a NaN. It is the mode of `f32` for `bf16` to `f64`. -/
def castAt (widened : Bool) (i w o : Flush) (a b : FPFormat) (x n : Nat) : Nat :=
  o.output b (castValue a b ((if widened then w else i).input a x)) n

/-- The reading `widened` with the mode `ieee`: the operation reads the bits, and only the output mode applies. -/
theorem castAt_widened (i o : Flush) (a b : FPFormat) (x n : Nat) :
    castAt true i .ieee o a b x n = o.output b (castValue a b x) n := by simp [castAt, Flush.input]

/-- The extension from `bf16` to `f32` in that reading is the shift of `lowerFPEXT_BF16`. -/
theorem castAt_shift (i o : Flush) (x n : Nat) :
    castAt true i .ieee o .bfloat .single x n = o.output .single (x * 65536) n := castAt_widened i o _ _ x n

/-- G_FCANONICALIZE of a value that is not a NaN: "equivalent to the conversion of a value to the same format". -/
def canonAt (mandated sameSign : Bool) (i o : Flush) (f : FPFormat) (x n : Nat) : Nat :=
  (if sameSign then o.signed else o).output f ((if sameSign then i.signed else i).input f x) (if mandated then 1 else n)

/-- G_FPEXT and G_FPTRUNC. A NaN is not a subnormal value, so the modes do not change its results. -/
def castIn (env : FPEnv) (i w o : Flush) (a b : FPFormat) (x n : Nat) : Nat :=
  if a.isNaN x then castRun env a b x n else castAt env.widened i w o a b x n

def canonIn (env : FPEnv) (i o : Flush) (f : FPFormat) (x n : Nat) : Nat :=
  if f.isNaN x then canonRun env f x n else canonAt env.mandated env.sameSign i o f x n

/-! ## The default mode -/

theorem Flush.input_ieee (f : FPFormat) (x : Nat) : Flush.ieee.input f x = x := by simp [Flush.input]
theorem Flush.output_ieee (f : FPFormat) (y n : Nat) : Flush.ieee.output f y n = y := by simp [Flush.output]

theorem castIn_ieee (env : FPEnv) (a b : FPFormat) : castIn env .ieee .ieee .ieee a b = castRun env a b := by
  funext x n
  cases h : a.isNaN x <;> simp [castIn, castAt, castRun, h, Flush.input_ieee, Flush.output_ieee]

theorem canonIn_ieee (env : FPEnv) (f : FPFormat) : canonIn env .ieee .ieee f = canonRun env f := by
  funext x n
  have s : Flush.ieee.signed = .ieee := rfl
  cases h : f.isNaN x <;> simp [canonIn, canonAt, canonRun, h, s, Flush.input_ieee, Flush.output_ieee]

/-! ## Each mode -/

/-- A value that is not subnormal does not depend on the input mode. -/
theorem Flush.input_other {m : Flush} {f : FPFormat} {x : Nat} (h : f.subnormal x = false) :
    m.input f x = x := by simp [Flush.input, h]

theorem Flush.output_other {m : Flush} {f : FPFormat} {y : Nat} (h : f.subnormal y = false) (n : Nat) :
    m.output f y n = y := by simp [Flush.output, h]

/-- An operation can keep a subnormal result: no mode mandates the flush. -/
theorem Flush.output_even (m : Flush) (f : FPFormat) (y : Nat) {n : Nat} (h : n % 2 = 0) : m.output f y n = y := by
  simp [Flush.output, h]

theorem Flush.output_mod (m : Flush) (f : FPFormat) (y n : Nat) : m.output f y n = m.output f y (n % 2) := by
  simp [Flush.output]

/-- 29A10: an operation has no choice about a subnormal operand. -/
theorem Flush.input_subnormal {m : Flush} {f : FPFormat} {x : Nat} (on : m ≠ .ieee)
    (h : f.subnormal x = true) : m.input f x = m.zero f x := by simp [Flush.input, h, on]

/-- 29A10: the results for an operand that is not a NaN, in one reading. The rounded value is always
    permitted. The zero is a second result, only if the output mode flushes and the
    rounded value is subnormal. -/
theorem castIn_value_iff {env : FPEnv} {i w o : Flush} {a b : FPFormat} {x y : Nat} (n : a.isNaN x = false) :
    let v := castValue a b ((if env.widened then w else i).input a x)
    (∃ k, k < 2 ^ b.coins ∧ castIn env i w o a b x k = y) ↔
      y = v ∨ (o ≠ .ieee ∧ b.subnormal v = true ∧ y = o.zero b v) := by
  have two : 2 ≤ 2 ^ b.coins := by
    have p : 0 < 2 ^ (b.frac + 1) := Nat.two_pow_pos _
    show 2 ≤ 2 ^ (b.frac + 1 + 1)
    rw [Nat.pow_succ]; omega
  simp only [castIn, castAt, n, Bool.false_eq_true, ite_false]
  generalize castValue a b _ = v
  constructor
  · rintro ⟨k, _, rfl⟩
    by_cases c : o ≠ .ieee ∧ b.subnormal v = true ∧ k % 2 = 1
    · exact .inr ⟨c.1, c.2.1, by rw [Flush.output, ite_eq_left c]⟩
    · exact .inl (by rw [Flush.output, ite_eq_right c])
  · rintro (rfl | ⟨on, sub, rfl⟩)
    · exact ⟨0, by omega, by simp [Flush.output]⟩
    · exact ⟨1, by omega, by simp [Flush.output, on, sub]⟩

/-- The NaN results are the set of LangRef.md in each mode. -/
theorem castIn_nan {env : FPEnv} {i w o : Flush} {a b : FPFormat} {x : Nat} (n : a.isNaN x = true) (k : Nat) :
    castIn env i w o a b x k = castRun env a b x k := by simp [castIn, n]

theorem canonIn_nan {env : FPEnv} {i o : Flush} {f : FPFormat} {x : Nat} (n : f.isNaN x = true) (k : Nat) :
    canonIn env i o f x k = canonRun env f x k := by simp [canonIn, n]

/-- 29A10: the least and the largest subnormal value and the least normal value, for both
    signs. The input mode changes only the subnormal values, and the mode gives the sign. -/
theorem input_boundary : ∀ f ∈ FPFormat.all,
    let minus := 2 ^ (f.width - 1)
    let sub := 2 ^ f.frac - 1
    let min := 2 ^ f.frac
    [1, sub, min, minus + 1, minus + sub, minus + min].map (Flush.preserveSign.input f) =
        [0, 0, min, minus, minus, minus + min] ∧
      [1, sub, min, minus + 1, minus + sub, minus + min].map (Flush.positiveZero.input f) =
        [0, 0, min, 0, 0, minus + min] := by decide +kernel

/-- 29A10: the same values as results. The even choice keeps each value, and the odd choice flushes it. -/
theorem output_boundary : ∀ f ∈ FPFormat.all,
    let minus := 2 ^ (f.width - 1)
    let sub := 2 ^ f.frac - 1
    let min := 2 ^ f.frac
    let xs := [1, sub, min, minus + 1, minus + sub, minus + min]
    xs.map (fun x => Flush.preserveSign.output f x 0) = xs ∧ xs.map (fun x => Flush.positiveZero.output f x 0) = xs ∧
      xs.map (fun x => Flush.preserveSign.output f x 1) = [0, 0, min, minus, minus, minus + min] ∧
      xs.map (fun x => Flush.positiveZero.output f x 1) = [0, 0, min, 0, 0, minus + min] := by decide +kernel

/-- 29A10: the least `bf16` value is subnormal in `f32`, so the output mode of `f32` applies to its extension. -/
theorem bfloat_widened : castValue .bfloat .single 0x0001 = 0x00010000 ∧ FPFormat.single.subnormal 0x00010000 = true ∧
    FPFormat.single.subnormal (castValue .half .single 0x0001) = false := by decide +kernel

end GMIR
