import GMIR.Scalar

namespace GMIR.FPBits

variable {w v : Nat}

def supported (w : Nat) := [16,32,64].contains w

def magnitude (x : BitVec w) := x.toNat % 2^(w-1)

/-- The ten LLVM FPClassTest bits, including signaling and quiet NaNs.
    Binary16, binary32 and binary64, preserving subnormal inputs. -/
def classBit (x : BitVec w) : Nat :=
  let f := if w == 16 then 10 else if w == 32 then 23 else 52
  let inf := 2^(w-1) - 2^f
  let m := magnitude x
  if m > inf then if x.getLsbD (f-1) then 2 else 1
  else if m == inf then if x.msb then 4 else 512
  else if m == 0 then if x.msb then 32 else 64
  else if m < 2^f then if x.msb then 16 else 128
  else if x.msb then 8 else 256

def classify (mask : Nat) : Value w → Value 1
  | .val x => .val (BitVec.ofBool (classBit x &&& mask != 0))
  | .poison => .poison

def signOp (neg : Bool) : Value w → Value w
  | .val x => .val (if neg then x ^^^ BitVec.intMin w else x &&& ~~~(BitVec.intMin w))
  | .poison => .poison

def copySign : Value w → Value v → Value w
  | .val x, .val y =>
    .val ((x &&& ~~~(BitVec.intMin w)) ||| (if y.msb then BitVec.intMin w else 0))
  | _, _ => .poison

/-- Predicate indices are bit sets over EQ, GT, LT and UNORDERED. -/
def predicates := ["false","oeq","ogt","oge","olt","ole","one","ord",
                   "uno","ueq","ugt","uge","ult","ule","une","true"]

def orderBit (x y : BitVec w) : Nat :=
  if classBit x ≤ 2 || classBit y ≤ 2 then 8
  else if x == y || (magnitude x == 0 && magnitude y == 0) then 1
  else if x.msb != y.msb then if x.msb then 4 else 2
  else if x.ult y != x.msb then 4 else 2

def compare (p : Nat) : Value w → Value w → Value 1
  | .val x, .val y => .val (BitVec.ofBool (orderBit x y &&& p != 0))
  | _, _ => .poison

theorem doubleNeg (x : Value w) : signOp true (signOp true x) = x := by
  cases x <;> simp [signOp,BitVec.xor_assoc]

theorem absNeg (x : Value w) : signOp false (signOp true x) = signOp false x := by
  cases x with
  | poison => rfl
  | val x =>
    simp only [signOp, Bool.false_eq_true, ite_false, ite_true, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    grind

end GMIR.FPBits
