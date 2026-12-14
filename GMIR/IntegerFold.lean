import GMIR.Decode

namespace GMIR.IntegerFold
open Lean

/-- A missing fold includes possible traps. It says nothing about refinement. -/
def response {w : Nat} (v : BitVec w) : Json := toJson [Json.str v.toHex, toJson 0]
def absent : Json := toJson [Json.null,toJson 0]

def request (op : String) {w : Nat} (a : BitVec w) (out slot : Nat)
    (attr : Json) (rest : List (Nat × Nat)) : Result Json := do
  if let some f := Carry.all.find? (·.name == "G_" ++ op) then
    let [(v,y),(1,c)] := rest | throw "carry arguments"
    if v != w || attr != .null || slot > 1 || out != (if slot == 0 then w else 1) then
      throw "carry result"
    let (.val low, .val flag) := f.eval (.val a) (.val (BitVec.ofNat w y)) (.val (BitVec.ofNat 1 c))
      | return absent
    return if slot == 0 then response low else response flag
  if slot != 0 then throw "result index"
  if ["TRUNC_SSAT_S","TRUNC_SSAT_U","TRUNC_USAT_U"].contains op then
    if out ≥ w || !rest.isEmpty || attr != .null then throw "truncation"
    return response (sat out (op.endsWith "_S") (if op == "TRUNC_USAT_U" then a.toNat else a.toInt))
  if let some f := Count.all.find? (·.name == "G_" ++ op) then
    if !rest.isEmpty || attr != .null || 2^out ≤ w then throw "count operands"
    let .val b := (f.eval (.val a) : Value out) | return absent
    return response b
  if out != w then throw "integer result width"
  if op == "INSERT" then
    let [(v,y)] := rest | throw "insert"
    let i ← attr.getNat?
    if i + v > w then return absent
    let mask := BitVec.ofNat w (2^v - 1) <<< i
    return response ((a &&& ~~~mask) ||| (BitVec.ofNat w y <<< i))
  if op.startsWith "ASSERT_" then
    let k ← attr.getNat?
    if !rest.isEmpty || k == 0 then throw "assertion"
    if op == "ASSERT_ALIGN" then
      if k > 2^63 || k &&& (k-1) != 0 then throw "alignment"
      return if a.toNat % k == 0 then response a else absent
    if k > w || (op != "ASSERT_SEXT" && op != "ASSERT_ZEXT") then throw "extension assertion"
    let low := a.setWidth k
    let ext := if op == "ASSERT_SEXT" then low.signExtend w else low.setWidth w
    return if ext == a then response a else absent
  if attr != .null then throw "unexpected attribute"
  match rest with
  | [] =>
    if op != "BSWAP" && op != "BITREVERSE" then throw "unary operation"
    if op == "BSWAP" && w % 16 != 0 then return absent
    let .val b := reverseVal (op == "BSWAP") (.val a) | return absent
    return response b
  | [(v,y)] =>
    if v != w || !["UDIV","SDIV","UREM","SREM"].contains op then throw "division"
    let b := BitVec.ofNat w y
    if y == 0 || (op.startsWith "S" && a.toNat == 2^(w-1) && b.toInt == -1) then return absent
    return response (match op with
      | "UDIV" => a / b
      | "UREM" => a % b
      | "SDIV" => a.sdiv b
      | _ => a.srem b)
  | [(v,y),(k,z)] =>
    if op == "SBFX" || op == "UBFX" then
      if z == 0 || y + z > w then return absent
      let field := (a >>> y).setWidth z
      return response (if op == "SBFX" then field.signExtend w else field.setWidth w)
    if v != w || (op != "FSHL" && op != "FSHR") then throw "funnel shift"
    let .val b := funnel (op == "FSHL") (.val a) (.val (BitVec.ofNat w y)) (.val (BitVec.ofNat k z))
      | return absent
    return response b
  | _ => throw "operand count"

end GMIR.IntegerFold
