import GMIR.Scalar

namespace GMIR

/-- Binary16/32/64 non-strict integer conversion, nearest with ties to even.
    A nonzero integer cannot produce a subnormal. Adding the rounded
    significand to the biased exponent minus one handles a carry into it. -/
def fromInteger (w : Nat) (x : Int) : BitVec w := Id.run do
  if x == 0 then return 0
  let f := if w == 16 then 10 else if w == 32 then 23 else 52
  let bias := 2 ^ (w - f - 2) - 1
  let n := x.natAbs
  let e := n.log2
  let scale := 2 ^ (e - f)
  let q := n / scale
  let rem := 2 * (n % scale)
  let rounded := if rem > scale || (rem == scale && q % 2 == 1) then q + 1 else q
  let sig := rounded * 2 ^ (f - e)
  let sign := if x < 0 then 2 ^ (w - 1) else 0
  let inf := (2 * bias + 1) * 2 ^ f
  return BitVec.ofNat w (sign + min inf ((bias + e - 1) * 2 ^ f + sig))

def convert {v w : Nat} (signed : Bool) : Value v → Value w
  | .poison => .poison
  | .val x => .val (fromInteger w (if signed then x.toInt else x.toNat))

end GMIR

namespace GMIR.Binary32

def sign := 2^31
def unit := 2^23

def magnitude (x : BitVec 32) := x.toNat % sign

/-- Finite magnitudes at least one, in units of 2^-23. -/
def scaled (a : Nat) := (unit + a % unit) * 2^(a / unit - 127)

def integral : Value 32 → Bool
  | .poison => true
  | .val x =>
    let a := magnitude x
    x == 0 || (127 * unit ≤ a && a < 255 * unit && scaled a % unit == 0)

def decodeInt (x : BitVec 32) : Int :=
  let a := magnitude x
  let n := if a < 127 * unit then 0 else scaled a / unit
  if x.toNat < sign then n else -(n : Int)

/-- Round toward zero. NaNs, infinities and out-of-range results are poison. -/
def toInteger (s : Bool) : Value 32 → Value 32
  | .poison => .poison
  | .val x =>
    let i := decodeInt x
    let lo : Int := if s then -2147483648 else 0
    let hi : Int := if s then 2147483648 else 4294967296
    if magnitude x < 255 * unit ∧ lo ≤ i ∧ i < hi then .val (BitVec.ofInt 32 i)
    else .poison

end GMIR.Binary32
