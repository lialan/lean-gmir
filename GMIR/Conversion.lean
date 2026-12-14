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
