import GMIR.Separate.Scalar
import GMIR.FPProgram

/-!
The results of a floating-point site. `Alternatives` lists results that the
execution or the environment can select. A refutation must exclude each one of
them, so the list follows `FPInst.alts`, not `FPInst.run`.
-/

namespace GMIR.Separate
open Bit

/-- The condition under which a result exists, and the result. -/
abbrev Alternatives := Array (Lit × Val)

/-- The choice of the new side. It is absent on the old side, where each choice
    is possible. The bits are unknowns of the query. -/
abbrev Coin := Option (Nat → M Bit)

def onlyIf (c : Bit) (xs : Alternatives) : M Alternatives := do
  let c ← c.may
  (← xs.mapM fun (l, v) => return (← andL c l, v)).filterM fun (l, _) => return l != -1

def quietBit (f : FPFormat) (x : Word) : Bit := x[f.frac - 1]!
def payload (f : FPFormat) (x : Word) : Word := take x (f.frac - 1)
def nanOf (f : FPFormat) (sign quiet : Bit) (p : Word) : Word :=
  ((p.push quiet) ++ Array.replicate (f.width - 1 - f.frac) tt).push sign
def quieten (f : FPFormat) (x : Word) : M Word := do
  select (← isNaN f x) (nanOf f (msb x) tt (payload f x)) x

/-- An operand of a NaN result: its condition, its quiet bit and its payload. -/
abbrev NaNOperand := Bit × Bit × Word

def nanOperands (f : FPFormat) (xs : Array Word) : M (Array NaNOperand) :=
  xs.mapM fun x => do
    let s ← split f x
    return (s.bad, quietBit f s.nan, payload f s.nan)

/-- The NaN results that hold for each environment. The payloads that only a
    target can add are never a choice of the new side. -/
def nanResults (f : FPFormat) (ins : Array NaNOperand) (coin : Coin) : M Alternatives := do
  let some coin := coin
    | let sign ← choices 1
      let free := nanOf f sign[0]! tt (← choices (f.frac - 1))
      let mut out : Alternatives := #[(1, .defined free)]
      for (n, q, p) in ins do
        let sign ← choices 1
        out := out ++ (← onlyIf (← Bit.and n q.not) #[(1, .defined (nanOf f sign[0]! ff p))])
      return out
  let sign ← coin 0
  let quieting ← coin 1
  let unchanged ← coin 2
  clause #[-quieting.v, -unchanged.v]
  -- The index counts the operands that are NaNs.
  let index := #[← coin 3, ← coin 4]
  let special ← Bit.or quieting unchanged
  let mut seen := bits 2 0
  let mut kind := tt
  let mut load := bits (f.frac - 1) 0
  let mut hit := ff
  for (n, q, p) in ins do
    let here ← allB #[n, special, ← equal seen index]
    kind ← Bit.mux here q kind
    load ← select here p load
    hit ← Bit.or hit here
    seen ← add seen #[n, ff]
  clause #[-(← special.may), ← hit.may]
  let quiet ← anyB #[kind, quieting, (← anyB load).not]
  return #[(1, .defined (nanOf f sign quiet load))]

/-- Join a number and the NaN results. -/
def outcome (f : FPFormat) (ins : Array NaNOperand) (coin : Coin) (r : Outcome) : M Alternatives := do
  let (bad, x) := r
  if bad == ff then return #[(1, .defined x)]
  (← nanResults f ins coin).mapM fun (l, v) => return (l, .defined (← Split.join ⟨f.frac, bad, v.x, x⟩))

/-! ## Denormal modes -/

def subnormal (f : FPFormat) (x : Word) : M Bit := do
  Bit.and (← anyB (field f x)).not (← anyB (fraction f x))

def flushed (m : Flush) (f : FPFormat) (x : Word) : M Word := do
  if m == .ieee then return x
  select (← subnormal f x) (zeroOf f (if m == .preserveSign then msb x else ff)) x

/-- The result, and its flushed value if the mode permits it. -/
def outputs (m : Flush) (f : FPFormat) (coin : Coin) (index : Nat) (x : Word) : M (Array (Lit × Word)) := do
  if m == .ieee then return #[(1, x)]
  let low ← flushed m f x
  let some coin := coin
    | return #[(1, x), (← (← subnormal f x).may, low)]
  return #[(1, ← select (← coin index) low x)]

/-- `castValue`. -/
def castTo (a b : FPFormat) (x : Word) : M Word := castNumber a b x

def oddSingle (x r : Word) : M Word := do
  let again ← castTo .single .double r
  let up ← less (magnitude .double again) (magnitude .double x)
  let next ← select up (← plus r 1) (← plus r (-1))
  select (← Bit.or r[0]! (← equal again x)) r next

/-- `viaSingle`. -/
def viaSingle (stepped : Bool) (w u : Flush) (x : Word) (coin : Coin) : M (Array (Lit × Word)) := do
  let r ← castTo .double .single x
  (← outputs u .single coin 1 r).mapM fun (l, narrow) => do
    let kept ← equal (← flushed w .single narrow) r
    let odd ← select kept (← GMIR.Separate.oddSingle x r) (narrow.set! 0 tt)
    let direct ← select kept (← castTo .double .bfloat x) (← castTo .single .bfloat odd)
    if !stepped then return (l, direct)
    let read ← flushed w .single odd
    return (l, ← select (← equal read odd) direct (← castTo .single .bfloat read))

def distinctWords (xs : Array (Lit × Word)) : Array (Lit × Word) :=
  xs.foldl (init := #[]) fun out x => if out.contains x then out else out.push x

def castResults (i w u o : Flush) (a b : FPFormat) (x : Word) (coin : Coin) : M Alternatives := do
  let read ← flushed i a x
  let mut values := #[(1, ← castTo a b read)]
  if i != .ieee || w != .ieee || u != .ieee then
    if a == .double && b == .bfloat then
      for stepped in [false, true] do
        values := values ++ (← viaSingle stepped w u read coin)
    else
      values := values.push (1, ← castTo a b (← flushed w a x))
  let mut out := #[]
  for (l, v) in distinctWords values do
    out := out ++ (← (← outputs o b coin 0 v).mapM fun (k, r) => return (← andL l k, r))
  let nan ← isNaN a x
  let ins := #[(nan, quietBit a x, align (payload a x) (b.frac - 1))]
  let numbers ← onlyIf nan.not ((distinctWords out).map fun (l, r) => (l, .defined r))
  return numbers ++ (← onlyIf nan (← nanResults b ins coin))

/-- A canonical NaN is quiet. The environment selects its sign and payload. -/
def canonResults (i o : Flush) (f : FPFormat) (x : Word) (coin : Coin) : M Alternatives := do
  let mut out := #[]
  for same in [false, true] do
    let m (n : Flush) := if same then n.signed else n
    let y ← flushed (m i) f x
    out := (out ++ (← outputs (m o) f coin 0 y)).push (1, ← flushed (m o) f y)
  let nan ← isNaN f x
  let free ← choices f.frac
  let numbers ← onlyIf nan.not ((distinctWords out).map fun (l, r) => (l, .defined r))
  return numbers ++ (← onlyIf nan #[(1, .defined (nanOf f free[0]! tt (drop free 1)))])

/-! ## Minimum, maximum and selection -/

/-- `FPFormat.pick`. -/
def pick (max : Bool) (x y : Word) : M Word := do
  let small ← less y.pop x.pop
  let same ← Bit.mux (msb x) (← less x.pop y.pop).not small.not
  let le ← Bit.mux (← Bit.xor (msb x) (msb y)) (msb x) same
  if max then select le y x else select le x y

/-- `FPExtreme.outcomes`. A second result is a third or a fourth alternative. -/
def extremes (op : FPExtreme) (f : FPFormat) (x y : Word) (coin : Coin) :
    M (Array (Bit × Outcome)) := do
  let nx ← isNaN f x
  let ny ← isNaN f y
  let one ← Bit.xor nx ny
  let both ← Bit.and nx ny
  let quiet ← Bit.mux nx (quietBit f x) (quietBit f y)
  let number ← select nx y (← select ny x (← pick op.isMax x y))
  let signal ← Bit.and one quiet.not
  let bad ← match op.rule with
    | .propagate => Bit.or nx ny
    | .number | .num => pure both
    | .ieee => Bit.or both signal
  if op.rule != .num then return #[(tt, (bad, number))]
  let low ← match coin with | some c => c 0 | none => pure tt
  let high ← match coin with | some c => c f.coins | none => pure tt
  let zeros ← Bit.and (← isZero f x) (← isZero f y)
  return #[(tt, (bad, number)), (← Bit.and signal high, (tt, number)),
    (← Bit.and zeros low, (ff, ← pick (!op.isMax) x y))]

def leastNumber (priority : Bool) (f : FPFormat) (x y : Word) : M Word := do
  let nx ← isNaN f x
  let ny ← isNaN f y
  let both ← select ny (← if priority then pure x else quieten f x) y
  let r ← select nx both (← select ny x (← pick false x y))
  if !priority then return r
  let r ← select (← Bit.and ny (quietBit f y).not) (← quieten f y) r
  select (← Bit.and nx (quietBit f x).not) (← quieten f x) r

def median (m : AMDGPUFPMode) (number : Bool) (f : FPFormat) (x y z : Word) : M Word := do
  let lo := leastNumber (m.ieee && !number) f
  let nan ← anyB #[← isNaN f x, ← isNaN f y, ← isNaN f z]
  let mid ← pick true (← pick false x y) (← pick false (← pick true x y) z)
  select nan (← lo (← lo x y) z) mid

def saturated (m : AMDGPUFPMode) (f : FPFormat) (x : Word) : M Word := do
  let nan ← if m.dx10 then pure (bits f.width 0) else quieten f x
  select (← isNaN f x) nan
    (← pick false (← pick true x (bits f.width 0)) (bits f.width f.oneBits))

/-- Round to an integer in the direction `rm` of `FloatingFold.roundQuotient`. -/
def integralOf (rm : Nat) (f : FPFormat) (x : Word) : M Outcome := do
  let v ← unpack f x
  let whole ← slt v.e (exponent f.frac)
  let m ← jam (bits 2 0 ++ v.m) (← sub (exponent f.frac) v.e)
  let q := (drop m 2).push ff
  let neg := msb x
  let rest ← Bit.or m[0]! m[1]!
  let up ← match rm with
    | 0 => pure ff
    | 2 => Bit.and neg.not rest
    | 3 => Bit.and neg rest
    | 4 => pure m[1]!
    | _ => Bit.and m[1]! (← Bit.or m[0]! q[0]!)
  let r ← pack f neg (← normalize ⟨← add q (resize #[up] q.size), exponent (f.frac + 1)⟩)
  let keep ← anyB #[whole.not, ← allB (field f x), ← isZero f x]
  return (← isNaN f x, ← select keep x r)

/-- `FPIntegral.fractional`. The shift removes the integer bits. -/
def fractionOf (f : FPFormat) (x : Word) : M Outcome := do
  let v ← unpack f x
  let count ← plus v.e 1
  let m ← select (← less count (exponent v.m.size)) (← shiftBy v.m count) (bits v.m.size 0)
  let r ← pack f (msb x) (← normalize ⟨m, exponent (-1)⟩)
  let r ← select (← allB (field f x)) ((bits (f.width - 1) 0).push (msb x)) r
  return (← isNaN f x, ← select (msb v.e) x r)

def integrals (op : FPIntegral) (number : Bool) (f : FPFormat) (x y z : Word) : M Outcome := do
  match op with
  | .med3 m => return (ff, ← median m number f x y z)
  | .clamp m => return (ff, ← saturated m f x)
  | .ceil => integralOf 2 f x
  | .floor => integralOf 3 f x
  | .trunc | .modfInteger => integralOf 0 f x
  | .modfFraction => fractionOf f x
  | .round => integralOf 4 f x
  | .roundeven | .rint | .nearbyint => integralOf 1 f x

def moded (op : FPModed) (f : FPFormat) (x y z : Word) : M Outcome := do
  match op with
  | .arith op => arithmetic f op x y
  | .root => root f x
  | .fma => fused f x y z
  | .read => return (← isNaN f x, x)
  | .divFmas => throw "the scaled multiply and add has no circuit"

/-- `FPWide.outcomes`. -/
def wideOutcomes (o : FPWide) (x y z : Word) (coin : Coin) : M (Array (Bit × Outcome)) := do
  match o with
  | .extreme op f => extremes op f x y coin
  | .fma f =>
    let one ← fused f x y z
    if f != .bfloat then return #[(tt, one)]
    let wide := (bits 16 0 ++ ·)
    let (bad, r) ← fused .single (wide x) (wide y) (wide z)
    return #[(tt, one), (tt, (bad, ← castTo .single .bfloat r))]
  | .integral i _ op f =>
    let x ← flushed i f x
    let y ← flushed i f y
    let z ← flushed i f z
    let a ← integrals op false f x y z
    match op with
    | .med3 _ => return #[(tt, a), (tt, ← integrals op true f x y z)]
    | _ => return #[(tt, a)]
  | .extremeIn i o op f =>
    let raw ← extremes op f x y coin
    if i == .ieee && o == .ieee then return raw
    let read ← extremes op f (← flushed i f x) (← flushed i f y) coin
    let last ← match coin with | some c => c (f.coins + 1) | none => pure tt
    let low ← read.mapM fun (c, bad, r) => do
      return (← allB #[c, last, ← subnormal f r], bad, ← flushed o f r)
    return raw ++ read ++ (if o == .ieee then #[] else low)
  | .moded i o op f =>
    let raw ← moded op f x y z
    if i == .ieee && o == .ieee then return #[(tt, raw)]
    let mut read := #[raw]
    if i != .ieee then
      read := read.push (← moded op f (← flushed i f x) (← flushed i f y) (← flushed i f z))
    let last ← match coin with | some c => c (f.coins + 1) | none => pure tt
    let high ← match coin with | some c => c f.coins | none => pure tt
    let keep ← Bit.or last.not high
    let low ← read.mapM fun (bad, r) => return (last, bad, ← flushed o f r)
    return read.map (keep, ·) ++ low

def wideOperands (o : FPWide) (x y z : Word) : M (Array NaNOperand) := do
  let f := o.format
  match o with
  | .extreme op _ | .extremeIn _ _ op _ =>
    let ins ← nanOperands f #[x, y]
    return if op.rule == .ieee then ins.map fun (n, _, p) => (n, tt, p) else ins
  | .fma _ | .moded _ _ .fma _ | .moded _ _ .divFmas _ | .integral _ _ (.med3 _) _ => nanOperands f #[x, y, z]
  | .moded _ _ (.arith _) _ => nanOperands f #[x, y]
  | .moded .. | .integral .. => nanOperands f #[x]

/-- The flips that the driver adds to the old side for a result with `nsz` (`splitSigns` in Canonicalize.cpp and `FlowSigns` in
    Licence.cpp) write a register from `FirstSplit` to `FirstAdded` of Licence.h, or a register that other blocks or the
    observation read. The flips for the operands of an instruction with `nsz` write other registers. -/
def isAddedFlip (dst : Nat) : Bool := (2 ^ 14 ≤ dst && dst < 2 ^ 15) || 2 ^ 18 ≤ dst

/-- In the form of this query, this `flip` of the old side reads no zero. `zero` says that its operand is one. -/
def needsNumber (dst : Nat) (zero : Bit) : M Bool := do
  match (← get).signs with
  | .apart => return isAddedFlip dst
  | .numbers => return isAddedFlip dst || (← zero.must) != 1
  | _ => return false

/-- The results of a floating-point instruction that is not `base`, for its
    operands. `none` is an instruction whose results are not known. -/
def siteResults (i : FPInst) (read : Reader) (coin : Coin) : M Alternatives := do
  let guarded (vs : Array Val) (xs : Alternatives) : M Alternatives := do
    let ok ← allB (vs.map Val.ok)
    xs.mapM fun (l, v) => return (l, ← v.when ok)
  match i with
  | .base _ => throw "base instruction"
  | .cast a b _ s => do
    let x ← read a.width s
    guarded #[x] (← castResults .ieee .ieee .ieee .ieee a b x.x coin)
  | .castIn i w u o a b _ s => do
    let x ← read a.width s
    guarded #[x] (← castResults i w u o a b x.x coin)
  | .canon f _ s => do
    let x ← read f.width s
    guarded #[x] (← canonResults .ieee .ieee f x.x coin)
  | .canonIn i o f _ s => do
    let x ← read f.width s
    guarded #[x] (← canonResults i o f x.x coin)
  | .int s v f _ r => do
    let x ← read v r
    guarded #[x] #[(1, .defined (← fromInteger f x.x s))]
  | .arith op f _ a b => do
    let x ← read f.width a
    let y ← read f.width b
    guarded #[x, y]
      (← outcome f (← nanOperands f #[x.x, y.x]) coin (← arithmetic f op x.x y.x))
  | .root f _ s => do
    let x ← read f.width s
    guarded #[x] (← outcome f (← nanOperands f #[x.x]) coin (← root f x.x))
  | .wide o _ a b c => do
    let f := o.format
    let x ← read f.width a
    let y ← read f.width b
    let z ← read f.width c
    let ins ← wideOperands o x.x y.x z.x
    let mut out := #[]
    for (c, r) in distinctOutcomes (← wideOutcomes o x.x y.x z.x coin) do
      out := out ++ (← onlyIf c (← outcome f ins coin r))
    guarded #[x, y, z] out
  | .mark (.flip f) d s => do
    let x ← read f.width s
    let zero ← isZero f x.x
    if coin.isNone then
      if ← needsNumber d zero then return #[(1, x)]
    let other := x.x.pop.push (msb x.x).not
    match coin with
    | none =>
      if (← get).signs == .loose then
        return #[(1, { x with x := x.x.pop.push (← Bit.mux zero (← choices 1)[0]! (msb x.x)) })]
      return #[(1, x), (← zero.may, { x with x := other })]
    | some c => return #[(1, { x with x := ← select (← Bit.and zero (← c 0)) other x.x })]
  | .mark (.hole _ f) _ s => return #[(1, ← read f.width s)]
  | .rewrite R .. => return #[(1, ⟨unknown, Array.replicate R.f.width unknown⟩)]
where
  distinctOutcomes (xs : Array (Bit × Outcome)) : Array (Bit × Outcome) :=
    xs.foldl (init := #[]) fun out x => if out.contains x then out else out.push x

end GMIR.Separate
