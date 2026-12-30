import GMIR.FPModed

/-! Pre-ISel verification. Integral rounding and the two AMDGPU floating selection sites.
The importer requires the ordinary non-strict rounding environment. In that environment rint
and nearbyint round to nearest even (AMDGPULegalizerInfo.cpp). The exception flag is unobserved.
-/

namespace GMIR

structure AMDGPUFPMode where
  ieee : Bool
  dx10 : Bool
  deriving DecidableEq

def AMDGPUFPMode.decode (mode : BitVec 32) : AMDGPUFPMode :=
  ⟨mode.getLsbD 9, mode.getLsbD 8⟩

def AMDGPUFPMode.gfx1250 : AMDGPUFPMode := ⟨true, true⟩

inductive FPIntegral where
  | ceil | floor | trunc | round | roundeven | rint | nearbyint
  /-- The two results of G_FMODF, the fraction and the integer. Each one is a separate operation (`fractional`). -/
  | modfFraction | modfInteger
  | med3 (mode : AMDGPUFPMode) | clamp (mode : AMDGPUFPMode)
  deriving DecidableEq

namespace FPIntegral

def name : FPIntegral → String
  | ceil => "ceil" | floor => "floor" | trunc => "trunc" | round => "round"
  | roundeven => "roundeven" | rint => "rint" | nearbyint => "nearbyint"
  | modfFraction => "modfFraction" | modfInteger => "modfInteger"
  | med3 m => s!"med3_{m.ieee}_{m.dx10}" | clamp m => s!"clamp_{m.ieee}_{m.dx10}"

def key (op : FPIntegral) (f : FPFormat) : String :=
  let code := match op with
    | ceil => "G_FCEIL" | floor => "G_FFLOOR" | trunc => "G_INTRINSIC_TRUNC"
    | round => "G_INTRINSIC_ROUND" | roundeven => "G_INTRINSIC_ROUNDEVEN"
    | rint => "G_FRINT" | nearbyint => "G_FNEARBYINT"
    | modfFraction => "G_FMODF:fraction" | modfInteger => "G_FMODF:integer"
    | med3 _ => "G_AMDGPU_FMED3:" ++ op.name | clamp _ => "G_AMDGPU_CLAMP:" ++ op.name
  code ++ ":" ++ f.name

def ins : FPIntegral → Nat → Nat → Nat → List Nat
  | med3 _, x, y, z => [x, y, z]
  | _, x, _, _ => [x]

/-- Use the exact rational magnitude in units of one least subnormal. No conversion to a
bounded integer. Encoding a zero uses the original sign even for a negative fraction. -/
def integral (rm : Nat) (f : FPFormat) (x : Nat) : Option Nat :=
  if f.isNaN x then none else if f.isInf x then some x else
  let neg := f.sign x == 1
  let q := FloatingFold.roundQuotient rm neg (f.units x) f.one
  some (f.round neg (q * f.one) 1)

/-- The first result of G_FMODF. The second one is `integral 0`, the rounding toward zero. The source is "llvm.modf.*
Intrinsic" in llvm/docs/LangRef.md: the results are the fraction and the integer, both have the sign of the operand,
a zero gives two zeros with its sign, and an infinity gives a zero and the infinity with its sign. LangRef gives no
special rule for a NaN operand, so each result is a NaN of its rule "Behavior of Floating-Point NaN values". The two
results can be different NaNs. They have their own keys for the extra payloads of the target. The fraction is exact, so
`FPFormat.round` only gives its pattern. -/
def fractional (f : FPFormat) (x : Nat) : Option Nat :=
  if f.isNaN x then none else
  some (f.round (f.sign x == 1) (if f.isInf x then 0 else f.units x % f.one) 1)

def minimum (priority : Bool) (f : FPFormat) (x y : Nat) : Nat :=
  let quiet := fun v => f.nan (f.sign v) 1 (f.payload v)
  if priority && f.isNaN x && f.quietBit x == 0 then quiet x
  else if priority && f.isNaN y && f.quietBit y == 0 then quiet y
  else if f.isNaN x then if f.isNaN y then (if priority then x else quiet x) else y
  else if f.isNaN y then x else f.pick false x y

/-- Preserve operand order through both minima. In particular a signaling NaN in the
last position can give a different answer from the same NaN in the first position. -/
def median (m : AMDGPUFPMode) (number : Bool) (f : FPFormat) (x y z : Nat) : Nat :=
  if f.isNaN x || f.isNaN y || f.isNaN z then
    let lo := minimum (m.ieee && !number) f
    lo (lo x y) z
  else f.pick true (f.pick false x y) (f.pick false (f.pick true x y) z)

def saturate (m : AMDGPUFPMode) (f : FPFormat) (x : Nat) : Nat :=
  if f.isNaN x then if m.dx10 then 0 else f.nan (f.sign x) 1 (f.payload x)
  else f.pick false (f.pick true x 0) f.oneBits

/-- Selection returns an input after input flushing. The output denormal mode is
part of the instruction identity, but only arithmetic can flush a computed result. -/
def value (op : FPIntegral) (number : Bool) (i _o : Flush) (f : FPFormat) (a b c : Nat) : Option Nat :=
  let x := i.input f a
  match op with
  | med3 m => some (median m number f x (i.input f b) (i.input f c))
  | clamp m => some (saturate m f x)
  | ceil => integral 2 f x | floor => integral 3 f x | trunc => integral 0 f x
  | modfFraction => fractional f x | modfInteger => integral 0 f x
  | round => integral 4 f x | roundeven | rint | nearbyint => integral 1 f x

def run (env : FPEnv) (i o : Flush) (op : FPIntegral) (f : FPFormat) (x y z n : Nat) : Nat :=
  match op.value env.med3Number i o f x y z with
  | some v => v
  | none => nanResult f (env.extra (op.key f) (op.ins x y z)) (f.nans (op.ins x y z)) n

/-- Every representable integral input, including either zero, is a fixed point of
all rounding directions. The hypothesis concerns the magnitude before rounding. -/
theorem fixed {f : FPFormat} (h : f ∈ FPFormat.all) {x q : Nat} (lt : x < 2 ^ f.width)
    (num : f.isNaN x = false) (exact : f.units x = q * f.one) (rm : Nat) :
    integral rm f x = some x := by
  simp only [integral, num, Bool.false_eq_true, ite_false]
  split
  · rfl
  next fin =>
    have e := FPFormat.round_units h lt (FPFormat.finite_of num (by simpa using fin)) (by decide : 0 < 1)
    rw [Nat.mul_one, f.roundSign_eq (s := f.sign x) (Nat.mod_lt _ (by decide : 0 < 2))] at e
    rw [exact, roundQuotient_exact rm _ q (b := f.one) (Nat.two_pow_pos _), ← exact, e]

/-- The integer and the fraction of G_FMODF have exactly the magnitude of the operand as their sum. -/
theorem modf_sum (f : FPFormat) (neg : Bool) (x : Nat) :
    FloatingFold.roundQuotient 0 neg (f.units x) f.one * f.one + f.units x % f.one = f.units x := by
  have e : FloatingFold.roundQuotient 0 neg (f.units x) f.one = f.units x / f.one := by
    simp [FloatingFold.roundQuotient]
  rw [e, Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- The fraction of an infinity or of an integer, for example of a zero, is a zero with the sign of the operand. -/
theorem fractional_zero {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat} (num : f.isNaN x = false)
    (whole : f.isInf x = true ∨ f.units x % f.one = 0) : fractional f x = some (f.zero (f.sign x)) := by
  have z : (if f.isInf x then 0 else f.units x % f.one) = 0 := by
    rcases whole with i | u
    · rw [i]; rfl
    · rw [u]; split <;> rfl
  have s : f.sign x < 2 := Nat.mod_lt _ (by decide)
  have all : ∀ g ∈ FPFormat.all, ∀ s < 2, g.round (s == 1) 0 1 = g.zero s := by decide +kernel
  rw [fractional, num, z]
  exact congrArg some (all f h _ s)

/-- A half-way magnitude rounds away from zero in both signs. -/
theorem halfAway (neg : Bool) {a b : Nat} (hb : 0 < b) (tie : 2 * (a % b) = b) :
    FloatingFold.roundQuotient 4 neg a b = a / b + 1 := by
  have ne : a % b ≠ 0 := by omega
  simp [FloatingFold.roundQuotient, tie, ne]

/-- This is exactly the min(max(x,lo),hi) order used by AMDGPURegBankCombiner.
The order distinguishes the signs of zero. Both readings coincide under these hypotheses. -/
theorem median_ordered (m : AMDGPUFPMode) (number : Bool) {f : FPFormat} {x lo hi : Nat}
    (nx : f.isNaN x = false) (nl : f.isNaN lo = false) (nh : f.isNaN hi = false)
    (ordered : f.place lo ≤ f.place hi) :
    median m number f x lo hi = f.pick false (f.pick true x lo) hi := by
  simp only [median, nx, nl, nh, Bool.false_or, Bool.false_eq_true, ite_false, FPFormat.pick, ite_true]
  grind

/-- The clamp combination also needs the DX10 rule for unordered inputs. -/
theorem clamp_ordered (number : Bool) {f : FPFormat} (h : f ∈ FPFormat.all) {x : Nat}
    (nx : f.isNaN x = false) :
    median .gfx1250 number f x 0 f.oneBits = saturate .gfx1250 f x := by
  have bounds : ∀ g ∈ FPFormat.all, g.isNaN 0 = false ∧ g.isNaN g.oneBits = false ∧
      g.place 0 ≤ g.place g.oneBits := by decide +kernel
  obtain ⟨a, b, c⟩ := bounds f h
  rw [median_ordered _ _ nx a b c, saturate, nx]
  rfl

end FPIntegral
end GMIR
