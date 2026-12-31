import GMIR.Separate.Circuit
import GMIR.FPArith

/-!
Floating-point arithmetic as circuits. A finite magnitude is a pair of a
significand `m` and an exponent `e` with the value `m * 2^(e + 1 - m.size)`. The
high bit of `m` is set unless `m` is zero.
-/

namespace GMIR.Separate
open Bit

structure Magnitude where
  m : Word
  e : Word

def expBits : Nat := 14
def exponent (n : Int) : Word := bitsInt expBits n
def slt (x y : Word) : M Bit := do
  less ((take x (x.size-1)).push (msb x).not) ((take y (y.size-1)).push (msb y).not)

section
variable (f : FPFormat)

def bias : Nat := 2 ^ (f.width - f.frac - 2) - 1
def field (x : Word) : Word := x.extract f.frac (f.width - 1)
def fraction (x : Word) : Word := take x f.frac
def magnitude (x : Word) : Word := take x (f.width - 1)
def isNaN (x : Word) : M Bit := do Bit.and (← allB (field f x)) (← anyB (fraction f x))
def isInf (x : Word) : M Bit := do Bit.and (← allB (field f x)) (← anyB (fraction f x)).not
def isZero (x : Word) : M Bit := return (← anyB (magnitude f x)).not
def infinity (sign : Bit) : Word :=
  (bits f.frac 0 ++ Array.replicate (f.width - 1 - f.frac) tt).push sign
def zeroOf (sign : Bit) : Word := (bits (f.width - 1) 0).push sign
end

/-- The parts of a word. A result of an operation has its parts already. Its `number` has no choice bit of a NaN, so the
    circuit of the next operation is small, and all choices of the NaN share it. -/
def split (f : FPFormat) (x : Word) : M Split := do
  if let some s := (← get).splits[x]? then
    if s.frac == f.frac then return s
  return ⟨f.frac, ← isNaN f x, x, x⟩

/-- Select the parts, and record them for the operations that read the word. -/
def Split.join (s : Split) : M Word := do
  let x ← select s.bad s.nan s.number
  modify fun t => { t with splits := t.splits.insert x s }
  return x

def normalize (x : Magnitude) : M Magnitude := do
  let mut m := x.m
  let mut e := x.e
  for i in (List.range ((m.size - 1).log2 + 1)).reverse do
    let n := 2 ^ i
    if n < m.size then
      let up := (← anyB (drop m (m.size - n))).not
      m ← select up (bits n 0 ++ take m (m.size - n)) m
      e ← select up (← plus e (-n)) e
  return ⟨m, e⟩

def unpack (f : FPFormat) (x : Word) : M Magnitude := do
  let normal ← anyB (field f x)
  let e ← select normal (resize (field f x) expBits) (exponent 1)
  normalize ⟨(fraction f x).push normal, ← plus e (-(bias f : Int))⟩

/-- Shift right. The low bit keeps the disjunction of all lost bits. -/
def jam (x count : Word) : M Word := do
  let mut x := x
  for h : i in [0:count.size] do
    let n := 2 ^ i
    if n ≥ x.size then
      return ← select (← anyB (drop count i)) (#[← anyB x] ++ bits (x.size - 1) 0) x
    x ← select count[i] (#[← anyB (take x (n+1))] ++ resize (drop x (n+1)) (x.size - 1)) x
  return x

/-- Round to nearest even. A subnormal result shifts before the only rounding. -/
def pack (f : FPFormat) (sign : Bit) (x : Magnitude) : M Word := do
  let biased ← plus x.e (bias f)
  let small ← slt biased (exponent 1)
  let distance ← select small (← sub (exponent 1) biased) (exponent 0)
  let field ← select small (exponent 0) biased
  let m := if x.m.size < f.frac + 3 then align x.m (f.frac + 3) else x.m
  let m ← jam m distance
  let tail := take m (m.size - f.frac - 1)
  let kept := drop m (m.size - f.frac - 1)
  let up ← Bit.and (msb tail) (← Bit.or kept[0]! (← anyB (tail.pop)))
  let mag := kept.pop ++ take field (f.width - 1 - f.frac)
  let mag ← add mag (resize #[up] mag.size)
  let finite ← less field (exponent (2 * bias f + 1))
  let mag ← select finite mag (infinity f sign).pop
  return (← select (← anyB m) mag (bits (f.width - 1) 0)).push sign

/-- The conversion of a number. The result for a NaN has no meaning. -/
def castNumber (a b : FPFormat) (x : Word) : M Word := do
  select (← isInf a x) (infinity b (msb x)) (← pack b (msb x) (← unpack a x))

def fromInteger (f : FPFormat) (x : Word) (signed : Bool) : M Word := do
  let neg := if signed then msb x else ff
  let m ← select neg (← negate x) x
  -- One bit is enough for the value, but not for the distances in `normalize`.
  let m := resize m (max m.size 2)
  pack f neg (← normalize ⟨m, exponent (m.size - 1)⟩)

/-- Round toward zero. The second result is true if the value is not in range. -/
def toInteger (f : FPFormat) (x : Word) (w : Nat) (signed saturate : Bool) : M (Word × Bit) := do
  let v ← unpack f x
  let sign := msb x
  let shift ← plus v.e (1 - (v.m.size : Int))
  let n := max v.m.size (w + 1)
  let m := resize v.m n
  let mag ← select (msb shift) (← shiftBy m (← negate shift) true) (← shiftBy m shift)
  let mag ← select (msb v.e) (bits n 0) mag
  let lo := if signed then 2 ^ (w - 1) else 0
  let hi := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  let bound ← select sign (bits n lo) (bits n hi)
  let large ← Bit.and (← anyB m) (← slt v.e (exponent w)).not
  let bad ← anyB #[← allB (field f x), ← less bound mag, large]
  let result := take (← select sign (← negate mag) mag) w
  if !saturate then return (result, bad)
  let limit ← select sign (bitsInt w (-(lo : Int))) (bits w hi)
  return (← select (← isNaN f x) (bits w 0) (← select bad limit result), ff)

/-- The exact sum. A cancellation of more than one bit has an exact alignment. -/
def sumOf (f : FPFormat) (s : Bit) (a : Magnitude) (t : Bit) (b : Magnitude) : M Word := do
  let n := max a.m.size b.m.size + 3
  let x := align a.m n
  let y := align b.m n
  let smaller ← anyB #[(← anyB x).not, ← slt a.e b.e, ← Bit.and (← equal a.e b.e) (← less x y)]
  let swap ← Bit.and (← anyB y) smaller
  let large ← select swap y x
  let small ← select swap x y
  let high ← select swap b.e a.e
  let low ← select swap a.e b.e
  let small ← jam small (← sub high low)
  let diff ← Bit.xor s t
  let (out, carry) ← adder large small diff
  let out := out.push (← Bit.and diff.not carry)
  let sign ← Bit.and (← Bit.mux swap t s) (← Bit.or diff.not (← anyB out))
  pack f sign (← normalize ⟨out, ← plus high 1⟩)

def productOf (a b : Magnitude) : M Magnitude := do
  let n := a.m.size + b.m.size
  let m ← product (resize a.m n) (resize b.m n)
  let e ← add a.e b.e
  return ⟨← select (msb m) m (#[ff] ++ m.pop), ← select (msb m) (← plus e 1) e⟩

def quotientOf (a b : Magnitude) : M Magnitude := do
  let n := a.m.size
  let mut rem := resize a.m (n + 1)
  let den := resize b.m (n + 1)
  let mut q := #[]
  for _ in [0:n + 2] do
    let (reduced, borrow) ← adder rem den tt
    q := q.push borrow.not
    rem := #[ff] ++ (← select borrow rem reduced).pop
  let m := #[← anyB rem] ++ q.reverse
  let e ← sub a.e b.e
  let m ← select (← anyB a.m) m (bits m.size 0)
  return ⟨← select (msb m) m (#[ff] ++ m.pop), ← select (msb m) e (← plus e (-1))⟩

/-- The root digits of `x` and the final remainder. -/
def squareRootOf (x : Word) : M (Word × Word) := do
  let mut q : Word := #[]
  let mut rem : Word := #[]
  for i in (List.range (x.size / 2)).reverse do
    rem := x.extract (2*i) (2*i + 2) ++ rem
    let trial := resize (#[tt, ff] ++ q) rem.size
    let (reduced, borrow) ← adder rem trial tt
    q := #[borrow.not] ++ q
    rem := take (← select borrow rem reduced) (q.size + 1)
  return (q, rem)

/-- An invalid operation or a NaN operand, and the number for the other operands. -/
abbrev Outcome := Bit × Word

def root (f : FPFormat) (x : Word) : M Outcome := do
  let ⟨_, nx, _, x⟩ ← split f x
  let v ← unpack f x
  let rad := (align v.m (2 * (v.m.size + 1) - 1)).push ff
  let (q, rem) ← squareRootOf (← select v.e[0]! (#[ff] ++ rad.pop) rad)
  let result ← pack f ff ⟨#[← anyB rem] ++ q, (drop v.e 1).push (msb v.e)⟩
  let some' ← anyB (magnitude f x)
  let invalid ← Bit.or nx (← Bit.and (msb x) some')
  return (invalid, ← select (← Bit.or (← isInf f x) some'.not) x result)

/-- The IEEE remainder of truncated division. One step for each exponent. -/
def remainder (f : FPFormat) (x y : Word) : M Word := do
  let a ← unpack f x
  let b ← unpack f y
  let n := a.m.size
  let mut rem := resize a.m (n + 1)
  let den := resize b.m (n + 1)
  let distance ← sub a.e b.e
  for i in (List.range (2 ^ (f.width - f.frac - 1) + f.frac)).reverse do
    -- `rem` is the significand at the exponent `b.e + i` while `i ≤ distance`.
    let active ← Bit.and (msb distance).not (← less distance (exponent i)).not
    let (reduced, borrow) ← adder rem den tt
    let next ← select borrow rem reduced
    let next := if i == 0 then next else #[ff] ++ next.pop
    rem ← select active next rem
  let result ← pack f (msb x) (← normalize ⟨resize rem (n + 1), ← plus b.e 1⟩)
  let result ← select (← anyB rem) result (zeroOf f (msb x))
  select (msb distance) x result

def arithmetic (f : FPFormat) (op : FPArithOp) (x y : Word) : M Outcome := do
  let ⟨_, nx, _, x⟩ ← split f x
  let ⟨_, ny, _, y⟩ ← split f y
  let a ← unpack f x
  let b ← unpack f y
  let ix ← isInf f x
  let iy ← isInf f y
  let zx ← isZero f x
  let zy ← isZero f y
  let bad ← Bit.or nx ny
  let s := msb x
  let sign ← Bit.xor s (msb y)
  match op with
  | .add | .sub =>
    let t := if op == .sub then (msb y).not else msb y
    let bad ← Bit.or bad (← allB #[ix, iy, ← Bit.xor s t])
    return (bad, ← select ix x (← select iy (infinity f t) (← sumOf f s a t b)))
  | .mul =>
    let bad ← anyB #[bad, ← Bit.and ix zy, ← Bit.and iy zx]
    return (bad, ← select (← Bit.or ix iy) (infinity f sign) (← pack f sign (← productOf a b)))
  | .div =>
    let bad ← anyB #[bad, ← Bit.and ix iy, ← Bit.and zx zy]
    let r ← select iy (zeroOf f sign) (← pack f sign (← quotientOf a b))
    return (bad, ← select (← Bit.or ix zy) (infinity f sign) r)
  | .rem =>
    if f.width > 32 then throw "remainder at 64 bits"
    let bad ← anyB #[bad, ix, zy]
    return (bad, ← select (← Bit.or iy zx) x (← remainder f x y))

def fused (f : FPFormat) (x y z : Word) : M Outcome := do
  let ⟨_, nx, _, x⟩ ← split f x
  let ⟨_, ny, _, y⟩ ← split f y
  let ⟨_, nz, _, z⟩ ← split f z
  let ix ← isInf f x
  let iy ← isInf f y
  let iz ← isInf f z
  let infinite ← Bit.or ix iy
  let sign ← Bit.xor (msb x) (msb y)
  let bad ← anyB #[nx, ny, nz, ← Bit.and ix (← isZero f y),
    ← Bit.and iy (← isZero f x), ← allB #[infinite, iz, ← Bit.xor sign (msb z)]]
  let p ← productOf (← unpack f x) (← unpack f y)
  let r ← sumOf f sign p (msb z) (← unpack f z)
  return (bad, ← select infinite (infinity f sign) (← select iz z r))

/-- The ten classes of `FPBits.classBit`. -/
def classes (f : FPFormat) (x : Word) : M Word := do
  let nan ← isNaN f x
  let inf ← isInf f x
  let zero ← isZero f x
  let small ← Bit.and (← anyB (field f x)).not zero.not
  let normal := (← anyB #[nan, inf, zero, small]).not
  let quiet := x[f.frac - 1]!
  let neg := msb x
  return #[← Bit.and nan quiet.not, ← Bit.and nan quiet, ← Bit.and inf neg, ← Bit.and normal neg,
    ← Bit.and small neg, ← Bit.and zero neg, ← Bit.and zero neg.not, ← Bit.and small neg.not,
    ← Bit.and normal neg.not, ← Bit.and inf neg.not]

/-- `FPBits.orderBit`: equal, greater, less and unordered. -/
def ordering (f : FPFormat) (x y : Word) : M Word := do
  let nan ← Bit.or (← isNaN f x) (← isNaN f y)
  let same ← Bit.or (← equal x y) (← Bit.and (← isZero f x) (← isZero f y))
  let lt ← less x y
  let lt ← Bit.mux (← Bit.xor (msb x) (msb y)) (msb x) (← Bit.xor (msb x) lt)
  let number ← Bit.and nan.not same.not
  return #[← Bit.and nan.not same, ← Bit.and number lt.not, ← Bit.and number lt, nan]

/-- `FPBits.resize`: a NaN is quiet and keeps the high end of its payload. -/
def convertFormat (a b : FPFormat) (x : Word) : M Word := do
  let payload := align (fraction a x) b.frac
  let quiet := ((take payload (b.frac - 1)) ++ Array.replicate (b.width - b.frac) tt).push (msb x)
  select (← isNaN a x) quiet (← castNumber a b x)

def ieeeFormat (w : Nat) : M FPFormat :=
  match w with
  | 16 => return .half
  | 32 => return .single
  | 64 => return .double
  | _ => throw s!"floating-point width {w}"

/-- The mantissa in `[1/2, 1)` and the exponent. -/
def splitNumber (x : Word) (w : Nat) : M (Word × Word) := do
  let f ← ieeeFormat x.size
  let v ← unpack f x
  let special ← Bit.or (← allB (field f x)) (← isZero f x)
  let mantissa := (v.m.pop ++ bits (f.width - 1 - f.frac) (bias f - 1)).push (msb x)
  let quiet := x.set! (f.frac - 1) tt
  let same ← select (← isNaN f x) quiet x
  let e ← select special (exponent 0) (← plus v.e 1)
  return (← select special same mantissa, resize e w true)

/-- `llvm.ldexp`. A distance above 4096 has the result of 4096. -/
def scaleBy (x count : Word) : M Word := do
  let f ← ieeeFormat x.size
  let c := resize count (max count.size (expBits + 1)) true
  let high ← slt (bits c.size 4096) c
  let low ← slt c (bitsInt c.size (-4096))
  let c ← select high (bits c.size 4096) (← select low (bitsInt c.size (-4096)) c)
  let v ← unpack f x
  let r ← pack f (msb x) ⟨v.m, ← add v.e (take c expBits)⟩
  select (← Bit.or (← allB (field f x)) (← isZero f x)) x r

end GMIR.Separate
