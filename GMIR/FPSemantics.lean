import GMIR.BFloat
import GMIR.Program

/-!
Floating-point formats and NaN results (Phase 2.9, A1 and A2).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde. The rules are from
LangRef.md, "Behavior of Floating-Point NaN values" (floatnan), "Floating-Point
Environment" (floatenv), `fptrunc`, `fpext` and `llvm.canonicalize`.

* A format is a name, a width and a fraction size. A width does not identify a
  format: `f16` and `bf16` both have 16 bits.
* A value is its bit pattern. No definition here goes through a host float.
* `fneg`, `fabs`, `copysign` and `bitcast` are bit operations. They are
  deterministic and keep each NaN bit except the sign.
* Each other operation that returns a NaN has a set of permitted results.

The set contains "extra" payloads that depend on the target, and the pin does
not give them for AMDGPU. `FPEnv` is thus a parameter. A claim about a program
must hold for EACH `FPEnv`, and a refutation too. No proof can select one.

Each operation rounds one time, to nearest with ties to even. GMIR/FPRound.lean proves
that. The operations of this file preserve subnormals: this is the default environment.
GMIR/FPMode.lean has the other denormal modes.
-/

namespace GMIR
open RegionCore

/-! ## Formats -/

structure FPFormat where
  name : String
  width : Nat
  /-- The explicit significand bits. The highest one is the quiet bit of a NaN. -/
  frac : Nat
  deriving DecidableEq, Repr

namespace FPFormat

def half : FPFormat := ⟨"f16", 16, 10⟩
def bfloat : FPFormat := ⟨"bf16", 16, 7⟩
def single : FPFormat := ⟨"f32", 32, 23⟩
def double : FPFormat := ⟨"f64", 64, 52⟩
def all : List FPFormat := [half, bfloat, single, double]

variable (f : FPFormat)

def top : Nat := 2 ^ (f.width - 1 - f.frac) - 1
def bias : Nat := 2 ^ (f.width - 2 - f.frac) - 1

/-! The fields of a bit pattern `x`. -/
def sign (x : Nat) : Nat := x / 2 ^ (f.width - 1) % 2
def exponent (x : Nat) : Nat := x / 2 ^ f.frac % 2 ^ (f.width - 1 - f.frac)
def fraction (x : Nat) : Nat := x % 2 ^ f.frac

def encode (s e m : Nat) : Nat := s * 2 ^ (f.width - 1) + e * 2 ^ f.frac + m

def isNaN (x : Nat) : Bool := f.exponent x == f.top && f.fraction x != 0
def quietBit (x : Nat) : Nat := f.fraction x / 2 ^ (f.frac - 1)
/-- The fraction without the quiet bit. -/
def payload (x : Nat) : Nat := f.fraction x % 2 ^ (f.frac - 1)

/-- The NaN with this sign, quiet bit and payload. -/
def nan (s q p : Nat) : Nat := f.encode s f.top (q * 2 ^ (f.frac - 1) + p)

/-- The bit of `FPClassTest`. -/
def classBit (x : Nat) : Nat :=
  let negative := f.sign x == 1
  if f.exponent x == f.top then
    if f.fraction x == 0 then if negative then 4 else 512
    else if f.quietBit x == 1 then 2 else 1
  else if f.exponent x == 0 then
    if f.fraction x == 0 then if negative then 32 else 64
    else if negative then 16 else 128
  else if negative then 8 else 256

/-- The magnitude in units of the least subnormal. Only for finite patterns. -/
def units (x : Nat) : Nat :=
  if f.exponent x = 0 then f.fraction x else (2 ^ f.frac + f.fraction x) * 2 ^ (f.exponent x - 1)

/-- The number of least subnormals in 1. -/
def one : Nat := 2 ^ (f.bias - 1 + f.frac)

/-- One rounding, to nearest with ties to even, of the magnitude `a / b` in units of the
    least subnormal. The primitive is the one of `FloatingFold.pack`. That function
    selects a format by its width, so it has no `bf16`. -/
def round (neg : Bool) (a b : Nat) : Nat :=
  let shift := (a / b).log2 - f.frac
  let bits := shift * 2 ^ f.frac + FloatingFold.roundQuotient 1 neg a (b <<< shift)
  (if neg then 2 ^ (f.width - 1) else 0) + min bits (f.top * 2 ^ f.frac)

/-- The exact value of a finite pattern. The two zeros have one value. -/
def value (x : Nat) : Rat :=
  mkRat (if f.sign x = 1 then -(f.units x : Int) else f.units x) f.one

/-- The equality of `fcmp oeq`. It is not equality of bits. -/
def ordEq (x y : Nat) : Bool :=
  !f.isNaN x && !f.isNaN y && (x == y || f.units x == 0 && f.units y == 0 &&
    f.exponent x == 0 && f.exponent y == 0)

/-- The boundary patterns of 29A01 with their class bits. -/
def boundary : List (Nat × Nat) :=
  let minus := 2 ^ (f.width - 1)
  let inf := f.top * 2 ^ f.frac
  [(0, 64), (minus, 32), (1, 128), (minus + 1, 16), (2 ^ f.frac - 1, 128), (minus + 2 ^ f.frac - 1, 16),
   (2 ^ f.frac, 256), (minus + 2 ^ f.frac, 8), (inf - 1, 256), (minus + inf - 1, 8), (inf, 512), (minus + inf, 4),
   (inf + 2 ^ (f.frac - 1), 2), (minus + inf + 2 ^ (f.frac - 1), 2), (inf + 1, 1), (minus + inf + 1, 1),
   (f.bias * 2 ^ f.frac, 256)]

/-- The three fields determine the pattern, so reading a pattern loses nothing. -/
theorem encode_fields {f : FPFormat} (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width) :
    f.encode (f.sign x) (f.exponent x) (f.fraction x) = x := by
  simp only [all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [half, bfloat, single, double, encode, sign, exponent, fraction, Nat.reducePow,
      Nat.reduceSub] at lt ⊢ <;> omega

/-- A NaN is its sign, quiet bit and payload. -/
theorem nan_fields {f : FPFormat} (h : f ∈ all) {x : Nat} (lt : x < 2 ^ f.width)
    (n : f.isNaN x = true) : f.nan (f.sign x) (f.quietBit x) (f.payload x) = x := by
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq] at n
  have e := encode_fields h lt
  rw [n.1] at e
  have q : f.quietBit x * 2 ^ (f.frac - 1) + f.payload x = f.fraction x := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [nan, q]
  exact e

/-- 29A01: each boundary pattern of each format has its own class or its own bits. -/
theorem boundary_classes : ∀ f ∈ all, (f.boundary.all fun (x, c) => f.classBit x == c) = true ∧
    (f.boundary.map Prod.fst).Nodup := by decide +kernel

/-- 29A01, f32: the patterns that the plan names. -/
theorem single_patterns : [0x00000000, 0x80000000, 0x00000001, 0x007fffff, 0x00800000, 0x7f7fffff,
    0x7f800000, 0xff800000, 0x7fc00000, 0x7fa00000].map single.classBit =
    [64, 32, 128, 128, 256, 256, 512, 4, 2, 1] := by decide +kernel

/-- 29A02: one pattern, two values. -/
theorem half_3c00 : half.value 0x3c00 = 1 := by decide +kernel
theorem bfloat_3c00 : bfloat.value 0x3c00 = mkRat 1 128 := by decide +kernel

/-- 29A03: the zeros compare equal and have different bits. A NaN is not equal to itself. -/
theorem zeros : ∀ f ∈ all, f.ordEq 0 (2 ^ (f.width - 1)) = true ∧ 0 ≠ 2 ^ (f.width - 1) ∧
    f.value 0 = f.value (2 ^ (f.width - 1)) := by decide +kernel
theorem nan_not_equal (f : FPFormat) (x : Nat) (h : f.isNaN x = true) : f.ordEq x x = false := by
  simp [ordEq, h]

end FPFormat

/-! ## The classes of `FPBits`

The 2.5 rules select a format by its width. These theorems give the formats for
which that is correct. -/

theorem classBit_half (x : BitVec 16) : FPBits.classBit x = FPFormat.half.classBit x.toNat := by
  have lt := x.isLt
  simp only [FPBits.classBit, FPBits.magnitude, FPFormat.half, FPFormat.classBit, FPFormat.sign,
    FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.quietBit, BitVec.msb_eq_decide,
    BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceBEq,
    ite_true, beq_iff_eq, decide_eq_true_eq] at lt ⊢
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem classBit_single (x : BitVec 32) : FPBits.classBit x = FPFormat.single.classBit x.toNat := by
  have lt := x.isLt
  simp only [FPBits.classBit, FPBits.magnitude, FPFormat.single, FPFormat.classBit, FPFormat.sign,
    FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.quietBit, BitVec.msb_eq_decide,
    BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceBEq,
    Bool.false_eq_true, ite_false, ite_true, beq_iff_eq, decide_eq_true_eq] at lt ⊢
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem classBit_double (x : BitVec 64) : FPBits.classBit x = FPFormat.double.classBit x.toNat := by
  have lt := x.isLt
  simp only [FPBits.classBit, FPBits.magnitude, FPFormat.double, FPFormat.classBit, FPFormat.sign,
    FPFormat.exponent, FPFormat.fraction, FPFormat.top, FPFormat.quietBit, BitVec.msb_eq_decide,
    BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceBEq,
    Bool.false_eq_true, ite_false, beq_iff_eq, decide_eq_true_eq] at lt ⊢
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- 29A04: the class of width 16 is not the class of `bf16`. -/
theorem classBit_not_bfloat :
    FPBits.classBit (0x7c01 : BitVec 16) = 1 ∧ FPFormat.bfloat.classBit 0x7c01 = 256 := by decide +kernel

/-! ## NaN results -/

/-- The rewrite-based fast-math flags of LangRef.md. -/
inductive FPPermit where
  | contract | reassoc | arcp | afn
  deriving DecidableEq

def FPPermit.name : FPPermit → String
  | contract => "contract" | reassoc => "reassoc" | arcp => "arcp" | afn => "afn"

def FPPermit.ofChoice (n : Nat) : FPPermit :=
  if n % 4 = 0 then .contract else if n % 4 = 1 then .reassoc else if n % 4 = 2 then .arcp else .afn

/-- The operations for which `GenericOpcodes.td` of the pin has `isCommutable = true`, in each format. MachineInstr.h: the
instruction "produces the same result if Y and Z are exchanged". -/
def commutedKeys : List String :=
  ["G_FADD", "G_FMUL", "G_FMINNUM", "G_FMAXNUM", "G_FMINNUM_IEEE", "G_FMAXNUM_IEEE", "G_FMINIMUM", "G_FMAXIMUM", "G_FMINIMUMNUM",
    "G_FMAXIMUMNUM"].flatMap fun op => FPFormat.all.map fun f => op ++ ":" ++ f.name

/-- The operations that multiply their first two operands and add the third one. `GenericOpcodes.td` has `isCommutable = false` for
`G_FMA` and `G_FMAD`, but `IntrinsicInst::isCommutative` has `fma` in its list. The exchange of the two factors is an assumption of the
model. `G_FMAD` is `G_FMUL` and `G_FADD` here, so it needs no key. -/
def factorKeys : List String := FPFormat.all.map fun f => "G_FMA:" ++ f.name

/-- The parts of the rules that the pin leaves to the target, and the results that it does not list. -/
structure FPEnv where
  /-- The "extra" payloads. They can depend on the operation and on the operands. -/
  extra : String → List Nat → Nat → Bool
  /-- The sign and the payload of the only canonical NaN of a format, or `none` if the
      target keeps payloads. The encoding is one constant of the target, so two
      executions of `canonicalize` cannot give two NaNs. The pin does not name it. -/
  canonical : FPFormat → Option (Nat × Nat)
  /-- GMIR/FPMode.lean uses this field and the next three. The sources of the pin do not agree on them.
      A conversion with `bf16` reads its operand as the lowering of the pin does: a direct conversion from or to `f32`
      reads the bits, and an extension to `f64` reads the widened value in the mode of `f32`. A conversion from `f64` has an
      `f32` value between the two formats, in the modes of `f32` (`viaSingle`). -/
  widened : Bool
  /-- `G_FCANONICALIZE` must flush a subnormal result. The general rule of the output mode is a permission. -/
  mandated : Bool
  /-- `G_FCANONICALIZE` flushes to a zero of the same sign, also in the mode `positivezero`. -/
  sameSign : Bool
  /-- Only with `widened`, and only for `f64` to `bf16`. The last step of that lowering is a `G_FPTRUNC` from `f32` to
      `bf16`. It reads a subnormal `f32` value as zero in the input mode of `f32`, as LangRef.md states. Without this
      field it reads the bits, as its own lowering does. -/
  stepped : Bool
  /-- `G_FMINNUM` and `G_FMAXNUM` can return either zero for -0 and +0 (GMIR/FPExtreme.lean has the texts). -/
  zeros : Bool
  /-- `G_FMINNUM` and `G_FMAXNUM` can return a NaN for a signaling NaN and a number. -/
  signaling : Bool
  /-- `G_FMA` of `bf16` has two roundings: the one of `f32`, then the one of `bf16` (GMIR/FPFused.lean). -/
  doubled : Bool
  /-- A minimum or maximum operation obeys the denormal modes (GMIR/FPExtremeMode.lean has the texts). -/
  flushed : Bool
  /-- GMIR/FPFlag.lean uses this field and the next one. The values that a later pass could give the result of an operation,
      if it uses a rewrite flag of this instruction together with a flag that the function does not have yet. The arguments
      are the flag, the operation, its value and a number for each choice. -/
  passive : FPPermit → String → Nat → Nat → Nat
  /-- The values that a rewrite flag permits in this function and that the model has no rule for. The arguments are the flag, the
      text of the complete expression, the ordinary result with the value of each operand, and a number for each choice. So two
      expressions have one set of values only if their texts and all their operands are equal. -/
  active : FPPermit → String → List Nat → Nat → Nat
  /-- GFX12 MED3_NUM selection versus the ordered IEEE minimum chain of GMIR. -/
  med3Number : Bool

/-- The operands in the order that the target sees. For a commutative operation and for the two factors of `G_FMA` the order has no
    effect, so this is one order for the two ways to write the operation. This is an assumption of the model about each target. The
    other operations have no such rule: `x - y` and `x + (-y)` can have different extra payloads. -/
def commuted (key : String) : List Nat → List Nat
  | [x, y] => if key ∈ commutedKeys ∧ y < x then [y, x] else [x, y]
  | [x, y, z] => if key ∈ factorKeys ∧ y < x then [y, x, z] else [x, y, z]
  | xs => xs

/-- The extra payloads of one operation. LangRef.md: the set "can depend on the input operand values". -/
def FPEnv.payloads (env : FPEnv) (key : String) (xs : List Nat) : Nat → Bool := env.extra key (commuted key xs)

theorem commuted_comm {key : String} (h : key ∈ commutedKeys) (x y : Nat) : commuted key [x, y] = commuted key [y, x] := by
  simp only [commuted, h, true_and]
  by_cases a : y < x
  · rw [ite_eq_left a, ite_eq_right (by omega)]
  · by_cases b : x < y
    · rw [ite_eq_right a, ite_eq_left b]
    · rw [ite_eq_right a, ite_eq_right b, show x = y by omega]

theorem factors_comm {key : String} (h : key ∈ factorKeys) (x y z : Nat) : commuted key [x, y, z] = commuted key [y, x, z] := by
  simp only [commuted, h, true_and]
  by_cases a : y < x
  · rw [ite_eq_left a, ite_eq_right (by omega)]
  · by_cases b : x < y
    · rw [ite_eq_right a, ite_eq_left b]
    · rw [ite_eq_right a, ite_eq_right b, show x = y by omega]

/-- The permitted NaN results. `ins` has the quiet bit and the payload of each
    operand that is a NaN, in the result format. The sign is always free. -/
inductive NaNAllowed (f : FPFormat) (extra : Nat → Bool) (ins : List (Nat × Nat)) : Nat → Prop
  | preferred {s : Nat} : s < 2 → NaNAllowed f extra ins (f.nan s 1 0)
  | quieting {s q p : Nat} : s < 2 → (q, p) ∈ ins → NaNAllowed f extra ins (f.nan s 1 p)
  /-- A signaling NaN with a zero payload is an infinity, so it is not a result. -/
  | unchanged {s q p : Nat} : s < 2 → (q, p) ∈ ins → (q = 0 → p ≠ 0) →
      NaNAllowed f extra ins (f.nan s q p)
  | extra {s p : Nat} : s < 2 → p < 2 ^ (f.frac - 1) → extra p = true →
      NaNAllowed f extra ins (f.nan s 1 p)

/-- The result for the choice number `n`: the sign, the case, then an operand or a payload. -/
def nanResult (f : FPFormat) (extra : Nat → Bool) (ins : List (Nat × Nat)) (n : Nat) : Nat :=
  let s := n % 2
  let k := n / 8
  match n / 2 % 4 with
  | 1 => match ins[k]? with
    | some (_, p) => f.nan s 1 p
    | none => f.nan s 1 0
  | 2 => match ins[k]? with
    | some (q, p) => if q = 0 ∧ p = 0 then f.nan s 1 0 else f.nan s q p
    | none => f.nan s 1 0
  | 3 => if k < 2 ^ (f.frac - 1) ∧ extra k = true then f.nan s 1 k else f.nan s 1 0
  | _ => f.nan s 1 0

theorem nanResult_at (f : FPFormat) (extra : Nat → Bool) (ins : List (Nat × Nat)) {s m : Nat} (k : Nat)
    (hs : s < 2) (hm : m < 4) : nanResult f extra ins (8 * k + 2 * m + s) =
      match m with
      | 1 => match ins[k]? with
        | some (_, p) => f.nan s 1 p
        | none => f.nan s 1 0
      | 2 => match ins[k]? with
        | some (q, p) => if q = 0 ∧ p = 0 then f.nan s 1 0 else f.nan s q p
        | none => f.nan s 1 0
      | 3 => if k < 2 ^ (f.frac - 1) ∧ extra k = true then f.nan s 1 k else f.nan s 1 0
      | _ => f.nan s 1 0 := by
  have a : (8 * k + 2 * m + s) % 2 = s := by omega
  have b : (8 * k + 2 * m + s) / 2 % 4 = m := by omega
  have c : (8 * k + 2 * m + s) / 8 = k := by omega
  have d : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  simp only [nanResult, a, b, c]
  rcases d with rfl | rfl | rfl | rfl <;> rfl

theorem nanResult_allowed (f : FPFormat) (extra : Nat → Bool) (ins : List (Nat × Nat)) (n : Nat) :
    NaNAllowed f extra ins (nanResult f extra ins n) := by
  have hs : n % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold nanResult
  dsimp only
  split
  · split
    · next h => exact .quieting hs (List.mem_of_getElem? h)
    · exact .preferred hs
  · split
    · next h =>
      split
      · exact .preferred hs
      · next no => exact .unchanged hs (List.mem_of_getElem? h) fun q p => no ⟨q, p⟩
    · exact .preferred hs
  · split
    · next h => exact .extra hs h.1 h.2
    · exact .preferred hs
  · exact .preferred hs

/-- 29A04: the executable results are exactly the set of the LangRef text. The
    bound on `n` is the number of choice bits of a site. -/
theorem nanAllowed_iff {f : FPFormat} {extra : Nat → Bool} {ins : List (Nat × Nat)} {y : Nat}
    (short : ins.length ≤ 2 ^ (f.frac - 1)) :
    NaNAllowed f extra ins y ↔ ∃ n, n < 2 ^ (f.frac - 1) * 8 ∧ nanResult f extra ins n = y := by
  constructor
  · intro h
    have pos : 0 < 2 ^ (f.frac - 1) := Nat.two_pow_pos _
    cases h with
    | @preferred s hs =>
      exact ⟨8 * 0 + 2 * 0 + s, by omega, by rw [nanResult_at f extra ins 0 hs (by decide)]; rfl⟩
    | @quieting s q p hs mem =>
      obtain ⟨k, lt, e⟩ := List.getElem_of_mem mem
      refine ⟨8 * k + 2 * 1 + s, by omega, ?_⟩
      rw [nanResult_at f extra ins k hs (by decide)]
      simp [List.getElem?_eq_getElem lt, e]
    | @unchanged s q p hs mem ok =>
      obtain ⟨k, lt, e⟩ := List.getElem_of_mem mem
      refine ⟨8 * k + 2 * 2 + s, by omega, ?_⟩
      rw [nanResult_at f extra ins k hs (by decide)]
      have no : ¬ (q = 0 ∧ p = 0) := fun ⟨a, b⟩ => ok a b
      simp [List.getElem?_eq_getElem lt, e, no]
    | @extra s p hs lt ok =>
      refine ⟨8 * p + 2 * 3 + s, by omega, ?_⟩
      rw [nanResult_at f extra ins p hs (by decide)]
      simp [lt, ok]
  · rintro ⟨n, _, rfl⟩
    exact nanResult_allowed f extra ins n

/-! ## Operations -/

/-- `fpext` and `fptrunc` move a payload at its high end. -/
def carry (a b : FPFormat) (p : Nat) : Nat :=
  if a.frac ≤ b.frac then p * 2 ^ (b.frac - a.frac) else p / 2 ^ (a.frac - b.frac)

/-- The result for an operand that is not a NaN, with the primitives that this
    repository already has. `bf16` is the upper half of binary32. `f64` to `bf16` is one
    rounding: two roundings through binary32 are not one rounding. -/
def castValue (a b : FPFormat) (x : Nat) : Nat :=
  if a = .bfloat then
    if b = .single then x * 65536 else (FloatingFold.resize b.width (BitVec.ofNat 32 (x * 65536))).toNat
  else if b = .bfloat then
    if a = .single then (BFloat.round (BitVec.ofNat 32 x)).toNat
    else if a.exponent x = a.top then b.encode (a.sign x) b.top 0
    else b.round (a.sign x == 1) (a.units x * b.one) a.one
  else (FloatingFold.resize b.width (BitVec.ofNat a.width x)).toNat

/-- The conversions that `castValue` states. -/
def castModeled (a b : FPFormat) : Bool := a.width != b.width

def castKey (a b : FPFormat) : String :=
  (if a.width < b.width then "G_FPEXT:" else "G_FPTRUNC:") ++ a.name ++ ":" ++ b.name

/-- G_FPEXT and G_FPTRUNC. -/
def castRun (env : FPEnv) (a b : FPFormat) (x n : Nat) : Nat :=
  if a.isNaN x then
    nanResult b (env.extra (castKey a b) [x]) [(a.quietBit x, carry a b (a.payload x))] n
  else castValue a b x

/-- G_SITOFP and G_UITOFP: one rounding of the exact integer. The integer 0 gives +0. There is no NaN, so
    the result does not depend on a choice. -/
def intValue (s : Bool) (v : Nat) (f : FPFormat) (x : Nat) : Nat :=
  let i : Int := if s then (BitVec.ofNat v x).toInt else ((BitVec.ofNat v x).toNat : Int)
  f.round (decide (i < 0)) (i.natAbs * f.one) 1

def intKey (s : Bool) (v : Nat) (f : FPFormat) : String :=
  (if s then "G_SITOFP:i" else "G_UITOFP:i") ++ toString v ++ ":" ++ f.name

/-- G_FCANONICALIZE. A NaN result is quiet and keeps the payload, or is the only
    canonical NaN of the target. The choice has no effect on that NaN. "Unchanged"
    is not permitted. -/
def canonRun (env : FPEnv) (f : FPFormat) (x n : Nat) : Nat :=
  if f.isNaN x then
    match env.canonical f with
    | some (s, p) => f.nan (s % 2) 1 (p % 2 ^ (f.frac - 1))
    | none => f.nan (n % 2) 1 (f.payload x)
  else x

/-- 29A07: each NaN result of G_FCANONICALIZE is quiet, for each target. -/
theorem canon_quiet {env : FPEnv} {f : FPFormat} {x n : Nat} (nan : f.isNaN x = true) :
    ∃ s < 2, ∃ p, canonRun env f x n = f.nan s 1 p := by
  cases c : env.canonical f with
  | none => exact ⟨n % 2, Nat.mod_lt _ (by decide), f.payload x, by simp only [canonRun, nan, c, ite_true]⟩
  | some e => exact ⟨e.1 % 2, Nat.mod_lt _ (by decide), e.2 % 2 ^ (f.frac - 1), by
      simp only [canonRun, nan, c, ite_true]⟩

/-- 29A07: a target with one canonical NaN has one result, for all operands and choices. -/
theorem canon_single {env : FPEnv} {f : FPFormat} {e : Nat × Nat} (c : env.canonical f = some e)
    {x y : Nat} (nx : f.isNaN x = true) (ny : f.isNaN y = true) (n m : Nat) :
    canonRun env f x n = canonRun env f y m := by
  simp only [canonRun, nx, ny, c, ite_true]

/-- The choice bits of a result format: the sign, the case and a payload. -/
def FPFormat.coins (f : FPFormat) : Nat := f.frac + 2

/-- 29A04: a conversion site gives exactly the results that LangRef permits. -/
theorem castRun_nan_iff {env : FPEnv} {a b : FPFormat} (hb : b ∈ FPFormat.all) {x y : Nat}
    (n : a.isNaN x = true) : (∃ k, k < 2 ^ b.coins ∧ castRun env a b x k = y) ↔
      NaNAllowed b (env.extra (castKey a b) [x]) [(a.quietBit x, carry a b (a.payload x))] y := by
  have size : 2 ^ b.coins = 2 ^ (b.frac - 1) * 8 := by
    simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  rw [nanAllowed_iff (Nat.two_pow_pos _), size]
  simp only [castRun, n, ite_true]

end GMIR
