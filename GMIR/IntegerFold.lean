import GMIR.Decode

namespace GMIR.IntegerFold
open Lean

/-- A missing fold includes possible traps. It says nothing about refinement. -/
def response {w : Nat} (v : BitVec w) : Json := toJson [Json.str v.toHex, toJson 0]
def absent : Json := toJson [Json.null,toJson 0]

def request (op : String) {w : Nat} (a : BitVec w) (out slot : Nat)
    (attr : Json) (rest : List (Nat × Nat)) : Result Json := do
  if ["UADDE","USUBE","SADDE","SSUBE"].contains op then
    let [(v,y),(1,c)] := rest | throw "carry arguments"
    if v != w || attr != .null || slot > 1 || out != (if slot == 0 then w else 1) then
      throw "carry result"
    let read (x : BitVec w) : Int := if op.startsWith "S" then x.toInt else x.toNat
    let rhs := read (BitVec.ofNat w y) + c
    let exact := read a + (if op.endsWith "SUBE" then -rhs else rhs)
    let low := BitVec.ofInt w exact
    return if slot == 0 then response low else response (BitVec.ofBool (read low != exact))
  if slot != 0 then throw "result index"
  if ["TRUNC_SSAT_S","TRUNC_SSAT_U","TRUNC_USAT_U"].contains op then
    if out ≥ w || !rest.isEmpty || attr != .null then throw "truncation"
    return response (sat out (op.endsWith "_S") (if op == "TRUNC_USAT_U" then a.toNat else a.toInt))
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
    match op with
    | "CTLZ" => return response a.clz
    | "CTTZ" => return response a.ctz
    | "CTPOP" => return response a.cpop
    | "CTLS" => return response ((if a.msb then ~~~a else a).clz - 1)
    | "BITREVERSE" => return response a.reverse
    | "BSWAP" =>
      if w % 16 != 0 then return absent
      return response ((List.range (w / 8)).foldl (fun b i =>
        (b <<< 8) ||| ((a >>> (8*i)) &&& 255)) (0 : BitVec w))
    | _ => throw "unary operation"
  | [(v,y)] =>
    if v != w || !["UDIV","SDIV","UREM","SREM"].contains op then throw "division"
    let b := BitVec.ofNat w y
    if y == 0 || (op.startsWith "S" && a.toNat == 2^(w-1) && b.toInt == -1) then return absent
    return response (match op with
      | "UDIV" => a / b
      | "UREM" => a % b
      | "SDIV" => a.sdiv b
      | _ => a.srem b)
  | [(v,y),(_,z)] =>
    if op == "SBFX" || op == "UBFX" then
      if z == 0 || y + z > w then return absent
      let field := (a >>> y).setWidth z
      return response (if op == "SBFX" then field.signExtend w else field.setWidth w)
    if v != w then throw "funnel shift"
    let b := BitVec.ofNat w y
    let i := z % w
    if op == "FSHL" then return response ((a <<< i) ||| (b >>> (w-i)))
    if op == "FSHR" then return response ((a <<< (w-i)) ||| (b >>> i))
    throw "ternary operation"
  | _ => throw "operand count"

end GMIR.IntegerFold
