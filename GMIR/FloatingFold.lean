import GMIR.Overflow
import GMIR.FPBits

/- Concrete APFloat fold observations for the pinned consumer. The exception
   bits describe one operation. They do not authorize motion across effects. -/
namespace GMIR.FloatingFold
open FPBits

variable {w : Nat}

def fraction (w : Nat) := if w == 16 then 10 else if w == 32 then 23 else 52
def hidden (w : Nat) := 2 ^ fraction w
def infinity (w : Nat) := 2^(w-1) - hidden w

/-- The reciprocal of the least subnormal. -/
def scale (w : Nat) := 2^(2^(w - fraction w - 2) - 2 + fraction w)

def units (x : BitVec w) : Nat :=
  let h := hidden w
  let m := magnitude x
  if m < h then m else (h + m % h) <<< (m / h - 1)

def withSign (neg : Bool) (n : Nat) : BitVec w :=
  BitVec.ofNat w (if neg then n + 2^(w-1) else n)

def quiet (x : BitVec w) := x ||| BitVec.ofNat w (hidden w / 2)
def nan (x : BitVec w) := decide (classBit x ≤ 2)
def inf (x : BitVec w) := magnitude x == infinity w
def zero (x : BitVec w) := magnitude x == 0

abbrev Observation (w : Nat) := BitVec w × Nat

def invalid (w : Nat) : Observation w :=
  (BitVec.ofNat w (infinity w + hidden w / 2), 1)

/-- LLVM rounding modes 0..4 are toward zero, nearest even, upward,
    downward and nearest with ties away. -/
def roundQuotient (rm : Nat) (neg : Bool) (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  let up := match rm with
    | 0 => false
    | 2 => !neg
    | 3 => neg
    | _ => 2*r > b || (2*r == b && (rm == 4 || q % 2 == 1))
  if r != 0 && up then q+1 else q

/-- Round the exact magnitude a/b in least-subnormal units. Match the
    compiler's status for overflow to finite and tininess after rounding. -/
def pack (w rm : Nat) (neg : Bool) (a b : Nat) : Observation w :=
  let shift := (a / b).log2 - fraction w
  let d := b <<< shift
  let bits := shift * hidden w + roundQuotient rm neg a d
  if bits ≥ infinity w then
    if rm == 0 || (rm == 2 && neg) || (rm == 3 && !neg) then
      (withSign neg (infinity w - 1), 16)
    else (withSign neg (infinity w), 20)
  else (withSign neg bits, if a % d == 0 then 0 else if bits < hidden w then 24 else 16)

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

def addExact (w rm : Nat) (s t : Bool) (a b d : Nat) : Observation w :=
  let n := signed s a + signed t b
  let neg := if n == 0 then (if s == t then s else rm == 3) else decide (n < 0)
  pack w rm neg n.natAbs d

def propagate (x y : BitVec w) : Observation w :=
  (quiet (if nan x then x else y), if classBit x == 1 || classBit y == 1 then 1 else 0)

def binary (op : String) (rm : Nat) (x y : BitVec w) : Observation w := Id.run do
  if nan x || nan y then return propagate x y
  let neg := x.msb != y.msb
  let i := infinity w
  let a := units x
  let b := units y
  if op == "FADD" || op == "FSUB" then
    let t := y.msb != (op == "FSUB")
    if inf x && inf y && x.msb != t then return invalid w
    if inf x then return (x,0)
    if inf y then return (withSign t i,0)
    return addExact w rm x.msb t a b 1
  if op == "FMUL" then
    if (inf x && zero y) || (inf y && zero x) then return invalid w
    if inf x || inf y then return (withSign neg i,0)
    return pack w rm neg (a*b) (scale w)
  if op == "FDIV" then
    if (inf x && inf y) || (zero x && zero y) then return invalid w
    if inf x then return (withSign neg i,0)
    if zero y then return (withSign neg i,2)
    if inf y then return (withSign neg 0,0)
    return pack w rm neg (a * scale w) b
  -- FREM uses a quotient truncated toward zero.
  if inf x || zero y then return invalid w
  if inf y then return (x,0)
  return pack w rm x.msb (a % b) 1

def fused (rm : Nat) (x y z : BitVec w) : Observation w := Id.run do
  if nan x || nan y then
    let (n,s) := propagate x y
    return (n, if classBit z == 1 then 1 else s)
  if (inf x && zero y) || (inf y && zero x) then return invalid w
  if nan z then return propagate z z
  let neg := x.msb != y.msb
  if inf x || inf y then
    if inf z && neg != z.msb then return invalid w
    return (withSign neg (infinity w),0)
  if inf z then return (z,0)
  let d := scale w
  return addExact w rm neg z.msb (units x * units y) (units z * d) d

def ldexp (rm : Nat) (x : BitVec w) (e : Int) : Observation w :=
  if nan x then propagate x x
  else if inf x || zero x then (x,0)
  else
    -- Beyond this bound every supported finite nonzero input overflows
    -- or lies strictly below half the smallest representable magnitude.
    let k := min 4096 e.natAbs
    if e < 0 then pack w rm x.msb (units x) (2^k)
    else pack w rm x.msb (units x <<< k) 1

def compareStrict (signaling : Bool) (p : Nat) (x y : BitVec w) : Observation 1 :=
  let limit := if signaling then 2 else 1
  (BitVec.ofBool (orderBit x y &&& p != 0),
   if classBit x ≤ limit ∨ classBit y ≤ limit then 1 else 0)

/-- The pinned consumer calls APFloat minnum/maxnum for both spellings. -/
def pinnedMinmax (op : String) (x y : BitVec w) : BitVec w := Id.run do
  let maximum := ["FMAXNUM","FMAXNUM_IEEE","FMAXIMUM","FMAXIMUMNUM"].contains op
  if op == "FMINIMUM" || op == "FMAXIMUM" then
    if nan x then return quiet x
    if nan y then return quiet y
  else
    if op != "FMINIMUMNUM" && op != "FMAXIMUMNUM" then
      if classBit x == 1 then return quiet x
      if classBit y == 1 then return quiet y
    if nan x then return if nan y then quiet y else y
    if nan y then return x
  if zero x && zero y then return if x.msb == maximum then y else x
  return if orderBit x y == (if maximum then 4 else 2) then y else x

/-- GenericOpcode.md requires the numeric input even for a single signaling
    NaN. Keep the consumer's choice of payload and signed zero where allowed. -/
def minmax (op : String) (x y : BitVec w) : BitVec w :=
  if (op == "FMINNUM" || op == "FMAXNUM") && nan x != nan y then
    if nan x then y else x
  else pinnedMinmax op x y

def resize (v : Nat) (x : BitVec w) : BitVec v :=
  if nan x then
    let payload := (magnitude (quiet x) % hidden w) * hidden v / hidden w
    withSign x.msb (infinity v + payload)
  else if inf x then withSign x.msb (infinity v)
  else (pack v 1 x.msb (units x * scale v) (scale w)).1

def integral (rm : Nat) (x : BitVec w) : BitVec w :=
  if nan x then quiet x
  else if inf x then x
  else (pack w rm x.msb (roundQuotient rm x.msb (units x) (scale w) * scale w) 1).1

def toInt (v mode : Nat) (x : BitVec w) : Int :=
  signed x.msb (if inf x then 2^v else roundQuotient mode x.msb (units x) (scale w))

def saturatingInteger (v : Nat) (s : Bool) (x : BitVec w) : BitVec v :=
  if nan x then 0 else sat v s (toInt v 0 x)

def integer (v : Nat) (op : String) (x : BitVec w) : Option (BitVec v) :=
  let s := op != "FPTOUI" && op != "FPTOUI_SAT"
  if op == "FPTOSI_SAT" || op == "FPTOUI_SAT" then some (saturatingInteger v s x)
  else if nan x then none
  else
    let mode := if op == "FPTOSI" || op == "FPTOUI" then 0
                else if op == "LROUND" || op == "LLROUND" then 4 else 1
    let n := toInt v mode x
    let result := sat v s n
    if (if s then result.toInt else (result.toNat : Int)) == n then some result else none

end GMIR.FloatingFold
