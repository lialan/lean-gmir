import GMIR.Decode

/-! Target-specific sampling adapter, separate from target-independent GMIR. -/
namespace AMDGCN
open Lean GMIR

def names := ["mul.u24","mul.i24","ubfe","sbfe","class","frexp.mant","frexp.exp","cvt.off.f32.i4"]

def supports (op : String) (w : Nat) (ws : List Nat) : Bool :=
  match op, ws with
  | "mul.u24", [32,32] | "mul.i24", [32,32] => w == 32 || w == 64
  | "ubfe", [v,32,32] | "sbfe", [v,32,32] => w == v && (w == 32 || w == 64)
  | "class", [v,32] => w == 1 && FPBits.supported v
  | "frexp.mant", [v] => w == v && FPBits.supported v
  | "frexp.exp", [v] => w == min v 32 && FPBits.supported v
  | "cvt.off.f32.i4", [32] => w == 32
  | _, _ => false

/-- Gradual underflow. The exponent for infinities and NaNs is zero.
    Mantissa NaNs are quieted. No status flags are observed. -/
def splitFP {w : Nat} (x : BitVec w) : BitVec w × Int := Id.run do
  let f := if w == 16 then 10 else if w == 32 then 23 else 52
  let bias := 2^(w-f-2) - 1
  let m := FPBits.magnitude x
  let e := m >>> f
  if m == 0 then return (x, 0)
  if e == 2*bias+1 then
    return (if m % 2^f == 0 then x else x ||| BitVec.ofNat w (2^(f-1)), 0)
  let k := if e == 0 then f - m.log2 else 0
  let fraction := (m <<< k) % 2^f
  let sign := x.toNat - m
  return (BitVec.ofNat w (sign + (bias-1)*2^f + fraction), (max e 1 : Nat) + 1 - (bias : Int) - k)

def eval (op : String) (w : Nat) (ws xs : List Nat) : Result (BitVec w) := do
  match op, ws, xs with
  | "mul.u24", _, [a,b] | "mul.i24", _, [a,b] =>
    let low := fun x =>
      let y := BitVec.ofNat 24 x
      if op == "mul.i24" then y.signExtend w else y.setWidth w
    return low a * low b
  | "ubfe", _, [a,o,n] | "sbfe", _, [a,o,n] =>
    let start := o % w
    let size := min (n % w) (w - start)
    if size == 0 then return 0
    let field := BitVec.ofNat size (a >>> start)
    return if op == "sbfe" then field.signExtend w else field.setWidth w
  | "class", [v,_], [a,b] =>
    return if FPBits.classBit (BitVec.ofNat v a) &&& b != 0 then 1 else 0
  | "frexp.mant", _, [a] => return (splitFP (BitVec.ofNat w a)).1
  | "frexp.exp", [v], [a] => return BitVec.ofInt w (splitFP (BitVec.ofNat v a)).2
  | "cvt.off.f32.i4", _, [a] =>
    let x := (BitVec.ofNat 4 a).toInt
    -- Division by 16 is exact on this nonzero integer range.
    return if x == 0 then 0 else fromInteger w x - BitVec.ofNat w (4 * 2^23)
  | _, _, _ => throw "unsupported"

def request (j : Json) : Result Json := do
  let name ← j.getObjValAs? String "op"
  let w ← width (← j.getObjVal? "width")
  let ws ← (← j.getObjVal? "inputs").getArr? >>= fun a => a.toList.mapM width
  let values ← j.getObjValAs? (List String) "values"
  let op := (name.drop "llvm.amdgcn.".length).toString
  if !supports op w ws || j != Json.mkObj [
      ("target", .str "amdgcn-amd-amdhsa"), ("cpu", .str "gfx1100"), ("mode", .str "ieee-preserve"),
      ("op", .str ("llvm.amdgcn." ++ op)), ("width", toJson w), ("inputs", toJson ws),
      ("values", toJson values)] then throw "unsupported"
  if values.length != ws.length then throw "arity"
  let xs ← (ws.zip values).mapM fun (v,x) => do
    if x == "poison" then return 0
    return (← hex v x).toNat
  let out ← eval op w ws xs
  return Json.mkObj [("value", .str (if values.contains "poison" then "poison" else out.toHex))]

end AMDGCN
