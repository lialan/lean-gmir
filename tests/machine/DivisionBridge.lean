import GMIR.FPFused
import GMIR.FPIntegral
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RjArith.Amdgpu.Fp.Div
import RjArith.Amdgpu.Fp.Fp64
import RjArith.Amdgpu.Fp.Legacy
import RjArith.Amdgpu.Math.Unary

/-! Isolated comparison of the exact floating-point intrinsics of AMDGPU with the rocjitsu models, in IEEE mode, with
preserved denormals and the rounding to nearest.

This file checks the functions `expand*` and the operation `FPFormat.divFmas`. `expand*` is a copy, written by hand, of the
steps that mir-infra/gmir/Expand.cpp puts in the program. So this file does NOT check the C++ code. The isolated suite
`amdgpu-intrinsics` does that: it proves for all inputs that the C++ expansion has the value of the same steps in MIR, and
it refutes the steps with a change in one branch.

`invalid` is one NaN of the model. The C++ code must not use it as the one result: LangRef also permits the other sign and the
payload of each NaN operand. `agrees` does not see this error, because it ignores the sign. The rows `nan_*` of the suite test it.

The comparison has points on both sides of each limit of the models. It is not a proof for all inputs. A NaN result agrees
if it is in the set of the tool (`agrees`). -/
namespace DivisionBridge
open GMIR RjArith RjArith.Amdgpu RjArith.Amdgpu.Fp RjArith.Amdgpu.Fp.Div

set_option maxRecDepth 100000

def mode : GuestFp := GuestFp.ofFlags fpIeeeMode
/-- The default NaN of the model. -/
def invalid (f : FPFormat) : Nat := f.nan 1 1 0
def grid (xs : List Nat) (ok : Nat → Nat → Bool) : Bool := xs.all fun x => xs.all (ok x)
def cube (xs : List Nat) (ok : Nat → Nat → Nat → Bool) : Bool := xs.all fun x => grid xs (ok x)

/-- Each exponent field, with the least fraction, and the greatest one in a negative number. -/
def numbers (f : FPFormat) (exponents : List Nat) : List Nat :=
  exponents.flatMap fun e => if e = f.top then [f.inf 0, f.inf 1] else
    [f.encode 0 e 0, f.encode 1 e (2 ^ f.frac - 1)]

/-- The classes of an operand: zeros, subnormals with and without leading zeros, normal numbers that are not a power of
    two, the largest number, infinities, a quiet NaN and a signaling NaN. -/
def classes (f : FPFormat) : List Nat :=
  [f.encode 0 0 0, f.encode 1 0 0, f.encode 0 0 1, f.encode 1 0 5, f.encode 0 0 (2 ^ f.frac - 1), f.encode 0 1 0,
    f.encode 0 f.bias (2 ^ (f.frac - 1)), f.encode 1 (f.bias + 1) (2 ^ (f.frac - 2)), f.encode 0 (f.top - 1) (2 ^ f.frac - 1),
    f.inf 0, f.inf 1, f.nan 0 1 5, f.nan 1 0 1]
def quiet (f : FPFormat) (x : Nat) : Nat := x % 2 ^ (f.width - 1) ||| 2 ^ (f.frac - 1)
/-- The set of LangRef, "Behavior of Floating-Point NaN values": the payload 0, or a NaN operand with or without its quiet
    bit. The sign can have each value. V_DIV_SCALE of gfx11 keeps a signaling NaN. -/
def agrees (f : FPFormat) (ins : List Nat) (model steps : Nat) : Bool :=
  model == steps || f.isNaN steps && f.isNaN model &&
    (f.nan 0 1 0 :: (ins.filter f.isNaN).flatMap fun x => [quiet f x, x % 2 ^ (f.width - 1)]).contains (model % 2 ^ (f.width - 1))
def arithmetic (f : FPFormat) (op : FPArithOp) (x y : Nat) : Nat :=
  if f.isNaN x || f.isNaN y then invalid f else (f.arith op x y).getD (invalid f)

/-- The parameters `quietNaN` and CDNA of gfx11, gfx12 and the CDNA generations. -/
def generations : List (Bool × Bool) := [(false, false), (true, false), (true, true)]

def expandScale (f : FPFormat) (numerator : Bool) (n d : Nat) : Nat × Bool :=
  let far : Int := if f.width = 32 then 96 else 768
  let k : Int := if f.width = 32 then 64 else 128
  let ne : Int := f.exponent n
  let de : Int := f.exponent d
  let above := decide (ne - de ≥ far)
  let below := decide (ne - de ≤ -far)
  let factor : Int :=
    if above then if numerator then 0 else k
    else if de = 0 then k
    else if de ≥ 2 * (f.bias : Int) - 1 then if numerator && below then 0 else -k
    else if below then if numerator then k else 0
    else if ne ≤ f.frac + 1 then k else 0
  let power := f.encode 0 ((f.bias : Int) + factor).toNat 0
  (if f.isZero n || f.isZero d then invalid f
    else arithmetic f .mul (if numerator then n else d) power, above || below)

def scaleAgrees (f : FPFormat) (g : Float.Format) (n d : Nat) : Bool :=
  [true, false].all fun numerator => generations.all fun (quiet, cdna) =>
    let model := divisionScale g (if numerator then n else d) d n 0 quiet mode (!cdna)
    let steps := expandScale f numerator n d
    agrees f [if numerator then n else d] model.1 steps.1 && model.2 == steps.2

theorem scale32 : grid (numbers .single [0, 1, 24, 25, 64, 65, 96, 97, 127, 157, 158, 159, 252, 253, 254, 255])
    (scaleAgrees .single .f32) = true := by decide +kernel
theorem scale64 : grid (numbers .double [0, 1, 53, 54, 128, 129, 768, 769, 1023, 1276, 1277, 2044, 2045, 2046, 2047])
    (scaleAgrees .double .f64) = true := by decide +kernel

theorem scaleClasses : (grid (classes .single) (scaleAgrees .single .f32) &&
    grid (classes .double) (scaleAgrees .double .f64)) = true := by decide +kernel

def expandFmas (f : FPFormat) (scaled : Bool) (x y z : Nat) : Nat :=
  if [x, y, z].any f.isNaN then invalid f else ((if scaled then f.divFmas else f.fused) x y z).getD (invalid f)

def fmasAgrees (f : FPFormat) (g : Float.Format) (x y z : Nat) : Bool :=
  let model (scaled quiet cdna : Bool) := (divisionFmas g x y z scaled 0 .nearestEven false quiet false cdna).1
  generations.all fun (quiet, cdna) => [true, false].all fun scaled =>
    agrees f [x, y, z] (model scaled quiet cdna) (expandFmas f scaled x y z)

theorem fmas32 : cube (numbers .single [0, 1, 64, 127, 128, 254, 255]) (fmasAgrees .single .f32) = true := by
  decide +kernel
theorem fmas64 : cube (numbers .double [0, 1, 128, 1023, 1024, 2046, 2047]) (fmasAgrees .double .f64) = true := by
  decide +kernel

theorem fmasClasses32 : cube (classes .single) (fmasAgrees .single .f32) = true := by decide +kernel
theorem fmasClasses64 : cube (classes .double) (fmasAgrees .double .f64) = true := by decide +kernel

/-- The one rounding is necessary: a scale of the rounded sum gives another number. -/
theorem fmasOnce : FPFormat.single.divFmas 0x3f800001 0x1f800001 0 ≠
    (FPFormat.single.fused 0x3f800001 0x1f800001 0).bind fun r => FPFormat.single.arith .mul r 0x1f800000 := by
  decide +kernel

theorem fmasOnce64 : FPFormat.double.divFmas 0x3ff0000000000001 0x07f0000000000001 0 ≠
    (FPFormat.double.fused 0x3ff0000000000001 0x07f0000000000001 0).bind fun r =>
      FPFormat.double.arith .mul r 0x37f0000000000000 := by
  decide +kernel
theorem fmasOnceAgrees : (fmasAgrees .single .f32 0x3f800001 0x1f800001 0 &&
    fmasAgrees .double .f64 0x3ff0000000000001 0x07f0000000000001 0) = true := by decide +kernel

def expandFixup (f : FPFormat) (p b c : Nat) : Nat :=
  let special (x : Nat) := f.isNaN x || f.isInf x || f.isZero x
  let sign := (f.sign b + f.sign c) % 2 * 2 ^ (f.width - 1)
  let far : Int := f.bias + f.frac
  if special b || special c then arithmetic f .div c b
  else if (f.exponent c : Int) - f.exponent b < -far then sign
  else sign + min (p % 2 ^ (f.width - 1)) (f.inf 0)

def fixupAgrees (f : FPFormat) (g : Float.Format) (p b c : Nat) : Bool :=
  generations.all fun (quiet, cdna) =>
    agrees f [b, c] (fixupValue g (!quiet) p b c 0 false .nearestEven false false true cdna) (expandFixup f p b c)

/-- The quotient can also be a NaN. -/
def quotients (f : FPFormat) (exponents : List Nat) : List Nat := f.nan 0 1 5 :: f.nan 1 0 1 :: numbers f exponents
def fixups (f : FPFormat) (g : Float.Format) (exponents : List Nat) : Bool :=
  (quotients f exponents).all fun p => grid (numbers f exponents) (fixupAgrees f g p)

theorem fixup32 : fixups .single .f32 [0, 1, 103, 104, 150, 151, 152, 254, 255] = true := by decide +kernel
theorem fixup64 : fixups .double .f64 [0, 1, 970, 971, 1075, 1076, 1077, 2046, 2047] = true := by decide +kernel

theorem fixupClasses : (cube (classes .single) (fixupAgrees .single .f32) &&
    cube (classes .double) (fixupAgrees .double .f64)) = true := by decide +kernel

/-- `G_FFLOOR`, `G_FSUB`, and the greatest number below 1 as the limit. -/
def expandFract (f : FPFormat) (x : Nat) : Nat :=
  let limit := f.encode 0 f.bias 0 - 1
  if f.isNaN x then invalid f
  else match (FPIntegral.integral 3 f x).bind fun floor => f.arith .sub x floor with
  | none => invalid f
  | some r => if f.sign r = 0 && r > limit then limit else r

/-- One lane without modifiers, for gfx11 (`preserveClampNan`) and the other generations. -/
def fractLane (x : Nat) : List Nat := [true, false].filterMap fun keep =>
  (Math.looseLane .fract keep mode 0 (sdwaOutputPolicy mode 0) (BitVec.ofNat 32 x)).toOption.map BitVec.toNat
def fractAgrees32 (x : Nat) : Bool :=
  (fractLane x).length == 2 && (fractLane x).all fun r => agrees .single [x] r (expandFract .single x)
def fractAgrees64 (x : Nat) : Bool :=
  agrees .double [x] (F64.fract (BitVec.ofNat 64 x) .nearestEven).toNat (expandFract .double x)
/-- Each power of two and its predecessor have no other fraction bits. These numbers have more of them. -/
def mixed (f : FPFormat) (exponents : List Nat) : List Nat :=
  exponents.flatMap fun e => [0, 1].flatMap fun s => [1, 5, 2 ^ (f.frac - 1), 2 ^ (f.frac - 1) + 1, 2 ^ f.frac / 3].map (f.encode s e)

theorem fract32 : (classes .single ++ numbers .single [0, 1, 102, 103, 126, 127, 128, 149, 150, 151, 254, 255] ++
    mixed .single [0, 101, 126, 127, 128, 148, 149, 150]).all fractAgrees32 = true := by decide +kernel
theorem fract64 : (classes .double ++ numbers .double [0, 1, 969, 970, 1022, 1023, 1024, 1074, 1075, 1076, 2046, 2047] ++
    mixed .double [0, 968, 1022, 1023, 1024, 1073, 1074, 1075]).all fractAgrees64 = true := by decide +kernel

def expandLegacy (x y : Nat) : Nat :=
  if FPFormat.single.isZero x || FPFormat.single.isZero y then 0 else arithmetic .single .mul x y

/-- V_MUL_LEGACY_F32 of gfx942 and V_MUL_DX9_ZERO_F32 of gfx1250 use `legacyMulValue`. V_MUL_DX9_ZERO_F32 of gfx11 and
    gfx12, and V_MUL_LEGACY_F32 of gfx950, use the operation `mulDx9Zero`, with a loose and an exact form. -/
def legacyModels (x y : Nat) : List Nat :=
  let a := BitVec.ofNat 32 x
  let b := BitVec.ofNat 32 y
  let exact (t : Fp32Target) := (multiplyDx9Exact t (fpIeeeMode ||| semStrict) 1 0 (Vector.replicate 32 0)
    (Vector.replicate 32 a) (Vector.replicate 32 b)).toOption.map fun r => r.d[0].toNat
  [(legacyMulValue mode 0 a b).toNat, (looseLane .mulDx9Zero mode 0 a b).toNat] ++ [Fp32Target.gfx11, .gfx12].filterMap exact
def legacyAgrees (x y : Nat) : Bool :=
  (legacyModels x y).length == 4 && (legacyModels x y).all fun r => agrees .single [x, y] r (expandLegacy x y)

theorem legacy32 : grid (numbers .single [0, 1, 63, 64, 104, 127, 128, 190, 191, 254, 255]) legacyAgrees = true := by
  decide +kernel
theorem legacyClasses : grid (classes .single) legacyAgrees = true := by decide +kernel

open Lean in
run_cmd do
  for name in [``scale32, ``scale64, ``scaleClasses, ``fmas32, ``fmas64, ``fmasClasses32, ``fmasClasses64, ``fmasOnce, ``fmasOnce64,
      ``fmasOnceAgrees, ``fixup32, ``fixup64, ``fixupClasses, ``fract32, ``fract64, ``legacy32, ``legacyClasses,
      ``FPFormat.fusedBy_one] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end DivisionBridge
