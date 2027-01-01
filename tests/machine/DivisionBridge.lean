import GMIR.FPFused
import GMIR.FPIntegral
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RjArith.Amdgpu.Fp.Div
import RjArith.Amdgpu.Fp.Fp64
import RjArith.Amdgpu.Fp.Legacy
import RjArith.Amdgpu.Math.Unary

/-! Isolated comparison of the exact floating-point intrinsics of AMDGPU. `expand*` has the steps that
`Expansion::intrinsic` of mir-infra/gmir/Expand.cpp puts in the program, for numbers. `FPFormat.divFmas` is the operation
of the library. The other side is the rocjitsu model in IEEE mode, with preserved denormals and the rounding to nearest.
The comparison has a list of points on both sides of each limit of the models. It is not a proof for all inputs. -/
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
    else (f.arith .mul (if numerator then n else d) power).getD (invalid f), above || below)

def scaleAgrees (f : FPFormat) (g : Float.Format) (n d : Nat) : Bool :=
  [true, false].all fun numerator => generations.all fun (quiet, cdna) =>
    expandScale f numerator n d == divisionScale g (if numerator then n else d) d n 0 quiet mode (!cdna)

theorem scale32 : grid (numbers .single [0, 1, 24, 25, 64, 65, 96, 97, 127, 157, 158, 159, 252, 253, 254, 255])
    (scaleAgrees .single .f32) = true := by decide +kernel
theorem scale64 : grid (numbers .double [0, 1, 53, 54, 128, 129, 768, 769, 1023, 1276, 1277, 2044, 2045, 2046, 2047])
    (scaleAgrees .double .f64) = true := by decide +kernel

def fmasAgrees (f : FPFormat) (g : Float.Format) (x y z : Nat) : Bool :=
  let model (scaled quiet cdna : Bool) := (divisionFmas g x y z scaled 0 .nearestEven false quiet false cdna).1
  generations.all fun (quiet, cdna) =>
    (f.divFmas x y z).getD (invalid f) == model true quiet cdna &&
    (f.fused x y z).getD (invalid f) == model false quiet cdna

theorem fmas32 : cube (numbers .single [0, 1, 64, 127, 128, 254, 255]) (fmasAgrees .single .f32) = true := by
  decide +kernel
theorem fmas64 : cube (numbers .double [0, 1, 128, 1023, 1024, 2046, 2047]) (fmasAgrees .double .f64) = true := by
  decide +kernel

/-- The one rounding is necessary: a scale of the rounded sum gives another number. -/
theorem fmasOnce : FPFormat.single.divFmas 0x3f800001 0x1f800001 0 ≠
    (FPFormat.single.fused 0x3f800001 0x1f800001 0).bind fun r => FPFormat.single.arith .mul r 0x1f800000 := by
  decide +kernel

def expandFixup (f : FPFormat) (p b c : Nat) : Nat :=
  let special (x : Nat) := f.isInf x || f.isZero x
  let sign := (f.sign b + f.sign c) % 2 * 2 ^ (f.width - 1)
  let far : Int := f.bias + f.frac
  if special b || special c then (f.arith .div c b).getD (invalid f)
  else if f.width ≠ 16 ∧ (f.exponent c : Int) - f.exponent b < -far then sign
  else sign + min (p % 2 ^ (f.width - 1)) (f.inf 0)

def fixupAgrees (f : FPFormat) (g : Float.Format) (p b c : Nat) : Bool :=
  generations.all fun (quiet, cdna) =>
    expandFixup f p b c == fixupValue g (!quiet) p b c 0 false .nearestEven false false true cdna

/-- The quotient can also be a NaN. -/
def quotients (f : FPFormat) (exponents : List Nat) : List Nat := f.nan 0 1 5 :: f.nan 1 0 1 :: numbers f exponents
def fixups (f : FPFormat) (g : Float.Format) (exponents : List Nat) : Bool :=
  (quotients f exponents).all fun p => grid (numbers f exponents) (fixupAgrees f g p)

theorem fixup16 : fixups .half .f16 [0, 1, 4, 15, 29, 30, 31] = true := by decide +kernel
theorem fixup32 : fixups .single .f32 [0, 1, 103, 104, 150, 151, 152, 254, 255] = true := by decide +kernel
theorem fixup64 : fixups .double .f64 [0, 1, 970, 971, 1075, 1076, 1077, 2046, 2047] = true := by decide +kernel

/-- `G_FFLOOR`, `G_FSUB`, and the greatest number below 1 as the limit. -/
def expandFract (f : FPFormat) (x : Nat) : Nat :=
  let limit := f.encode 0 f.bias 0 - 1
  match (FPIntegral.integral 3 f x).bind fun floor => f.arith .sub x floor with
  | none => invalid f
  | some r => if f.sign r = 0 && r > limit then limit else r

theorem fract32 : ((numbers .single [0, 1, 102, 103, 126, 127, 128, 149, 150, 151, 254]).all fun x =>
    (Math.looseValue .fract (BitVec.ofNat 32 x)).toOption.map BitVec.toNat == some (expandFract .single x)) = true := by
  decide +kernel
theorem fract64 : ((numbers .double [0, 1, 969, 970, 1022, 1023, 1024, 1074, 1075, 1076, 2046, 2047]).all fun x =>
    (F64.fract (BitVec.ofNat 64 x) .nearestEven).toNat == expandFract .double x) = true := by decide +kernel

def expandLegacy (x y : Nat) : Nat :=
  let f := FPFormat.single
  if f.isZero x || f.isZero y then 0 else (f.arith .mul x y).getD (invalid f)

theorem legacy32 : grid (numbers .single [0, 1, 63, 64, 104, 127, 128, 190, 191, 254, 255]) (fun x y =>
    (legacyMulValue mode 0 (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)).toNat == expandLegacy x y) = true := by
  decide +kernel

open Lean in
run_cmd do
  for name in [``scale32, ``scale64, ``fmas32, ``fmas64, ``fmasOnce, ``fixup16, ``fixup32, ``fixup64, ``fract32, ``fract64,
      ``legacy32, ``FPFormat.fusedBy_one] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end DivisionBridge
