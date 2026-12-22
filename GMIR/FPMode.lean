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

/-- G_FPEXT and G_FPTRUNC with the input mode `i` of format `a` and the output mode `o` of
    format `b`. A NaN is not a subnormal value, so the modes do not change its results. -/
def castIn (env : FPEnv) (i o : Flush) (a b : FPFormat) (x n : Nat) : Nat :=
  if a.isNaN x then castRun env a b x n else o.output b (castValue a b (i.input a x)) n

/-- G_FCANONICALIZE, "equivalent to the conversion of a value to the same format". -/
def canonIn (env : FPEnv) (i o : Flush) (f : FPFormat) (x n : Nat) : Nat :=
  if f.isNaN x then canonRun env f x n else o.output f (i.input f x) n

/-! ## The default mode -/

theorem Flush.input_ieee (f : FPFormat) (x : Nat) : Flush.ieee.input f x = x := by simp [Flush.input]
theorem Flush.output_ieee (f : FPFormat) (y n : Nat) : Flush.ieee.output f y n = y := by simp [Flush.output]

theorem castIn_ieee (env : FPEnv) (a b : FPFormat) : castIn env .ieee .ieee a b = castRun env a b := by
  funext x n
  cases h : a.isNaN x <;> simp [castIn, castRun, h, Flush.input_ieee, Flush.output_ieee]

theorem canonIn_ieee (env : FPEnv) (f : FPFormat) : canonIn env .ieee .ieee f = canonRun env f := by
  funext x n
  cases h : f.isNaN x <;> simp [canonIn, canonRun, h, Flush.input_ieee, Flush.output_ieee]

/-! ## Each mode -/

/-- A value that is not subnormal does not depend on the input mode. -/
theorem Flush.input_other {m : Flush} {f : FPFormat} {x : Nat} (h : f.subnormal x = false) :
    m.input f x = x := by simp [Flush.input, h]

theorem Flush.output_other {m : Flush} {f : FPFormat} {y : Nat} (h : f.subnormal y = false) (n : Nat) :
    m.output f y n = y := by simp [Flush.output, h]

/-- 29A10: an operation has no choice about a subnormal operand. -/
theorem Flush.input_subnormal {m : Flush} {f : FPFormat} {x : Nat} (on : m ≠ .ieee)
    (h : f.subnormal x = true) : m.input f x = m.zero f x := by simp [Flush.input, h, on]

/-- 29A10: the results for an operand that is not a NaN. The rounded value is always
    permitted. The zero is a second result, only if the output mode flushes and the
    rounded value is subnormal. -/
theorem castIn_value_iff {env : FPEnv} {i o : Flush} {a b : FPFormat} {x y : Nat} (n : a.isNaN x = false) :
    (∃ k, k < 2 ^ b.coins ∧ castIn env i o a b x k = y) ↔
      y = castValue a b (i.input a x) ∨ (o ≠ .ieee ∧ b.subnormal (castValue a b (i.input a x)) = true ∧
        y = o.zero b (castValue a b (i.input a x))) := by
  have two : 2 ≤ 2 ^ b.coins := by
    have p : 0 < 2 ^ (b.frac + 1) := Nat.two_pow_pos _
    show 2 ≤ 2 ^ (b.frac + 1 + 1)
    rw [Nat.pow_succ]; omega
  simp only [castIn, n, Bool.false_eq_true, ite_false]
  generalize castValue a b (i.input a x) = v
  constructor
  · rintro ⟨k, _, rfl⟩
    by_cases c : o ≠ .ieee ∧ b.subnormal v = true ∧ k % 2 = 1
    · exact .inr ⟨c.1, c.2.1, by rw [Flush.output, ite_eq_left c]⟩
    · exact .inl (by rw [Flush.output, ite_eq_right c])
  · rintro (rfl | ⟨on, sub, rfl⟩)
    · exact ⟨0, by omega, by simp [Flush.output]⟩
    · exact ⟨1, by omega, by simp [Flush.output, on, sub]⟩

/-- The NaN results are the set of LangRef.md in each mode. -/
theorem castIn_nan {env : FPEnv} {i o : Flush} {a b : FPFormat} {x : Nat} (n : a.isNaN x = true) (k : Nat) :
    castIn env i o a b x k = castRun env a b x k := by simp [castIn, n]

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

end GMIR
