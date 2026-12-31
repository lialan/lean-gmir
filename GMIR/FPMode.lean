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
tests/data/float-forms.json, `flush-widened` and `flush-canonicalize`). Each one is a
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

/-- The `f32` result of `lowerRoundInexactToOdd` for the operand `x` and its nearest `f32` value `r`, if no mode changes `r`: an
    exact or odd `r` stays, and another one moves to the odd neighbor on the side of `x`. -/
def oddSingle (x r : Nat) : Nat :=
  let again := castValue .single .double r
  if r % 2 = 1 ∨ again = x then r else if again % 2 ^ 63 < x % 2 ^ 63 then r + 1 else r - 1

/-- `f64` to `bf16` in the lowering of the pin, `lowerFPTRUNC_F64_TO_BF16` of LegalizerHelper.cpp. `w` and `u` are the
    input mode and the output mode of `f32`, and `x` is the operand after the input mode of `f64`.

    `lowerRoundInexactToOdd` rounds to `f32` (one `G_FPTRUNC`, and `j` is its choice), extends that result to `f64` again, and
    compares it with the operand. If the two values differ, it makes the last bit of the `f32` result odd. Then a second
    `G_FPTRUNC` rounds that result to `bf16`. The second one has its own choice, which is in `castAt`. If no mode changes the
    `f32` value, the two steps are one rounding (the lowering cites Boldo and Melquiond, "When double rounding is odd").
    tests/float_model.py calculates each step.

    A mode can change the `f32` value only if it is subnormal. Then the comparison reads a zero, but the operand is not
    zero. So the lowering adds one to an even result, also if that result was exact or was rounded up.

    The second `G_FPTRUNC` has an integer lowering, which reads the bits of its operand. With `stepped` it reads the operand in
    the input mode `w`, as LangRef.md states. -/
def viaSingle (stepped : Bool) (w u : Flush) (x j : Nat) : Nat :=
  let r := castValue .double .single x
  let narrow := u.output .single r j
  let kept := w.input .single narrow = r
  let odd := if kept then oddSingle x r else narrow ||| 1
  if stepped = true ∧ w.input .single odd ≠ odd then castValue .single .bfloat (w.input .single odd)
  else if kept then castValue .double .bfloat x else castValue .single .bfloat odd

/-- The reading `widened` has its own steps for this conversion. -/
def ViaSingle (widened : Bool) (a b : FPFormat) : Prop := widened = true ∧ a = .double ∧ b = .bfloat

instance (widened : Bool) (a b : FPFormat) : Decidable (ViaSingle widened a b) := by unfold ViaSingle; infer_instance

/-- A conversion of a value that is not a NaN. `i` is the input mode of format `a`, and `o` is the
    output mode of format `b`. `w` and `u` apply only in the reading `widened`, the lowering of the pin.

    `w` is the input mode there. It is `ieee` for a conversion that the lowering calculates from the bits of the operand
    (`castAt_widened`): between `bf16` and `f32`, and from `f64` to `f16`. A comparison `FCMP_UNO` in such a lowering only finds
    a NaN. It is the mode of `f32` for `bf16` to `f64`. For `f64` to `bf16`, `w` and `u` are the modes of the `f32` value
    between the two formats (`viaSingle`), and `u` is `ieee` for each other conversion.

    An execution has one choice for each result of a floating-point operation. The last bit of `n` is the choice for the result
    in `b`. The next bit is the choice for the `f32` value of `viaSingle`. They are independent. -/
def castAt (widened stepped : Bool) (i w u o : Flush) (a b : FPFormat) (x n : Nat) : Nat :=
  o.output b (if ViaSingle widened a b then viaSingle stepped w u (i.input a x) (n / 2)
    else castValue a b ((if widened then w else i).input a x)) n

/-- The reading `widened` with the mode `ieee`: the operation reads the bits, and only the output mode applies. -/
theorem castAt_widened (s : Bool) (i u o : Flush) {a b : FPFormat} (h : ¬ ViaSingle true a b) (x n : Nat) :
    castAt true s i .ieee u o a b x n = o.output b (castValue a b x) n := by simp [castAt, h, Flush.input]

/-- Without the lowering there is one step, so `stepped` changes nothing. -/
theorem castAt_direct (s : Bool) (i w u o : Flush) (a b : FPFormat) (x n : Nat) :
    castAt false s i w u o a b x n = castAt false false i w u o a b x n := by simp [castAt, ViaSingle]

/-- The extension from `bf16` to `f32` in that reading is the shift of `lowerFPEXT_BF16`. -/
theorem castAt_shift (s : Bool) (i u o : Flush) (x n : Nat) :
    castAt true s i .ieee u o .bfloat .single x n = o.output .single (x * 65536) n := castAt_widened s i u o (by decide) x n

/-- G_FCANONICALIZE of a value that is not a NaN: "equivalent to the conversion of a value to the same format". -/
def canonAt (mandated sameSign : Bool) (i o : Flush) (f : FPFormat) (x n : Nat) : Nat :=
  (if sameSign then o.signed else o).output f ((if sameSign then i.signed else i).input f x) (if mandated then 1 else n)

/-- G_FPEXT and G_FPTRUNC. A NaN is not a subnormal value, so the modes do not change its results. -/
def castIn (env : FPEnv) (i w u o : Flush) (a b : FPFormat) (x n : Nat) : Nat :=
  if a.isNaN x then castRun env a b x n else castAt env.widened env.stepped i w u o a b x n

def canonIn (env : FPEnv) (i o : Flush) (f : FPFormat) (x n : Nat) : Nat :=
  if f.isNaN x then canonRun env f x n else canonAt env.mandated env.sameSign i o f x n

/-! ## The default mode -/

theorem Flush.input_ieee (f : FPFormat) (x : Nat) : Flush.ieee.input f x = x := by simp [Flush.input]
theorem Flush.output_ieee (f : FPFormat) (y n : Nat) : Flush.ieee.output f y n = y := by simp [Flush.output]

/-- Without a flush of the `f32` value, the lowering of `f64` to `bf16` has the result of one rounding. -/
theorem viaSingle_kept {s : Bool} {u : Flush} {x j : Nat}
    (out : u.output .single (castValue .double .single x) j = castValue .double .single x) :
    viaSingle s .ieee u x j = castValue .double .bfloat x := by simp [viaSingle, out, Flush.input_ieee]

/-- A choice that keeps each subnormal result, and no input mode: one rounding of the bits, in each reading. -/
theorem castAt_even (widened s : Bool) (u o : Flush) (a b : FPFormat) (x : Nat) {n : Nat} (even : n % 4 = 0) :
    castAt widened s .ieee .ieee u o a b x n = castValue a b x := by
  have keep : ∀ (m : Flush) (f : FPFormat) (y k : Nat), k % 2 = 0 → m.output f y k = y := fun m f y k h => by
    simp [Flush.output, h]
  simp only [castAt, keep o b _ n (by omega), ite_self, Flush.input_ieee]
  split
  · next h => rw [viaSingle_kept (keep _ _ _ _ (by omega)), h.2.1, h.2.2]
  · rfl

theorem castIn_ieee (env : FPEnv) (a b : FPFormat) : castIn env .ieee .ieee .ieee .ieee a b = castRun env a b := by
  funext x n
  cases h : a.isNaN x with
  | true => simp [castIn, h]
  | false =>
    simp only [castIn, castRun, h, Bool.false_eq_true, ite_false, castAt, Flush.output_ieee, ite_self, Flush.input_ieee]
    split
    · next v => rw [viaSingle_kept (Flush.output_ieee _ _ _), v.2.1, v.2.2]
    · rfl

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

theorem viaSingle_mod (s : Bool) (w u : Flush) (x j : Nat) : viaSingle s w u x j = viaSingle s w u x (j % 2) := by
  simp only [viaSingle, u.output_mod _ _ j]

/-- A conversion has at most two choices for a value that is not a NaN, so four numbers give each result. -/
theorem castAt_mod (widened s : Bool) (i w u o : Flush) (a b : FPFormat) (x n : Nat) :
    castAt widened s i w u o a b x n = castAt widened s i w u o a b x (n % 4) := by
  rw [castAt, castAt, o.output_mod _ _ n, o.output_mod _ _ (n % 4), viaSingle_mod _ _ _ _ (n / 2), viaSingle_mod _ _ _ _ (n % 4 / 2),
    show n % 4 % 2 = n % 2 by omega, show n % 4 / 2 % 2 = n / 2 % 2 by omega]

/-- 29A10: an operation has no choice about a subnormal operand. -/
theorem Flush.input_subnormal {m : Flush} {f : FPFormat} {x : Nat} (on : m ≠ .ieee)
    (h : f.subnormal x = true) : m.input f x = m.zero f x := by simp [Flush.input, h, on]

/-- 29A10: the results for an operand that is not a NaN, in one reading. The rounded value is always
    permitted. The zero is a second result, only if the output mode flushes and the
    rounded value is subnormal. -/
theorem castIn_value_iff {env : FPEnv} {i w u o : Flush} {a b : FPFormat} {x y : Nat} (n : a.isNaN x = false)
    (direct : ¬ ViaSingle env.widened a b) :
    let v := castValue a b ((if env.widened then w else i).input a x)
    (∃ k, k < 2 ^ b.coins ∧ castIn env i w u o a b x k = y) ↔
      y = v ∨ (o ≠ .ieee ∧ b.subnormal v = true ∧ y = o.zero b v) := by
  have two : 2 ≤ 2 ^ b.coins := by
    have p : 0 < 2 ^ (b.frac + 1) := Nat.two_pow_pos _
    show 2 ≤ 2 ^ (b.frac + 1 + 1)
    rw [Nat.pow_succ]; omega
  simp only [castIn, castAt, n, direct, Bool.false_eq_true, ite_false]
  generalize castValue a b _ = v
  constructor
  · rintro ⟨k, _, rfl⟩
    by_cases c : o ≠ .ieee ∧ b.subnormal v = true ∧ k % 2 = 1
    · exact .inr ⟨c.1, c.2.1, by rw [Flush.output, ite_eq_left c]⟩
    · exact .inl (by rw [Flush.output, ite_eq_right c])
  · rintro (rfl | ⟨on, sub, rfl⟩)
    · exact ⟨0, by omega, by simp [Flush.output]⟩
    · exact ⟨1, by omega, by simp [Flush.output, on, sub]⟩

/-- 29A10: the results of `f64` to `bf16` in the reading of the lowering. The two results in `f32` (`j`) and in `bf16` (`k`) have
    independent choices, and 1 flushes a subnormal result. So the set has each of the four combinations. -/
theorem castIn_via_iff {env : FPEnv} (lowered : env.widened = true) {i w u o : Flush} {x y : Nat}
    (n : FPFormat.double.isNaN x = false) :
    (∃ k, k < 2 ^ FPFormat.bfloat.coins ∧ castIn env i w u o .double .bfloat x k = y) ↔
      ∃ j k, j < 2 ∧ k < 2 ∧ y = o.output .bfloat (viaSingle env.stepped w u (i.input .double x) j) k := by
  have same : ∀ k, castIn env i w u o .double .bfloat x k =
      o.output .bfloat (viaSingle env.stepped w u (i.input .double x) (k / 2)) k := by
    intro k
    simp [castIn, castAt, n, ViaSingle, lowered]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k / 2 % 2, k % 2, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), by
      rw [same, o.output_mod _ _ k, viaSingle_mod _ _ _ _ (k / 2)]⟩
  · rintro ⟨j, k, hj, hk, rfl⟩
    refine ⟨2 * j + k, Nat.lt_of_lt_of_le (show _ < 4 by omega) (by decide), ?_⟩
    rw [same, o.output_mod _ _ (2 * j + k), show (2 * j + k) / 2 = j by omega, show (2 * j + k) % 2 = k by omega]

/-- The NaN results are the set of LangRef.md in each mode. -/
theorem castIn_nan {env : FPEnv} {i w u o : Flush} {a b : FPFormat} {x : Nat} (n : a.isNaN x = true) (k : Nat) :
    castIn env i w u o a b x k = castRun env a b x k := by simp [castIn, n]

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

/-- 29A10: `f64` to `bf16` at the middle between the values 2 and 3, for both signs. One rounding gives the even value.
    With an input flush of `f32` the lowering gives the odd one, also without an output flush, or a zero if its last step reads
    the `f32` value in that mode. With an output flush of `f32` it gives the even value or a zero. -/
theorem viaSingle_tie :
    let x := 0x37b4000000000000
    let minus := 0xb7b4000000000000
    castValue .double .single x = 0x00028000 ∧ [x, minus].map (castValue .double .bfloat) = [0x0002, 0x8002] ∧
      [x, minus].map (viaSingle false .preserveSign .ieee · 0) = [0x0003, 0x8003] ∧
      [x, minus].map (viaSingle true .preserveSign .ieee · 0) = [0x0000, 0x8000] ∧
      [x, minus].map (viaSingle false .ieee .preserveSign · 0) = [0x0002, 0x8002] ∧
      [x, minus].map (viaSingle false .ieee .preserveSign · 1) = [0x0000, 0x8000] := by decide +kernel

/-- 29A10: the choices for the `f32` result and for the `bf16` result are independent. The operand is the middle between -0 and the
    least negative value. The modes are `denormal_fpenv(positivezero|ieee, float: preservesign)`. With one choice for both
    results the value 0 is not a result. The numbers 0 to 3 are the four combinations. -/
theorem viaSingle_two_choices :
    [0, 1, 2, 3].map (castAt true false .ieee .preserveSign .preserveSign .positiveZero .double .bfloat 0xb790000000000000) =
      [0x8001, 0x0000, 0x8000, 0x8000] := by decide +kernel

/-- The odd neighbor of the `f32` value: on the side of the operand, and the value itself if it is odd or exact. The third
    operand is below the least normal value, and its nearest `f32` value is that value. -/
theorem oddSingle_side :
    [0x37b4000010000000, 0x37b4000000000000, 0x380ffffff0000000, 0x3690000000000000].map
        (fun x => (castValue .double .single x, oddSingle x (castValue .double .single x))) =
      [(0x00028000, 0x00028001), (0x00028000, 0x00028000), (0x00800000, 0x007fffff), (0, 1)] := by decide +kernel

end GMIR
