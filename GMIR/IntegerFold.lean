import GMIR.Decode

namespace GMIR.IntegerFold
open Lean

/-- A missing fold includes possible traps. It says nothing about refinement. -/
def response {w : Nat} (v : BitVec w) : Json := toJson [Json.str v.toHex, toJson 0]
def absent : Json := toJson [Json.null,toJson 0]

def request (op : String) {w : Nat} (a : BitVec w) (out slot : Nat)
    (attr : Option Nat) (rest : List (Nat × Nat)) : Result Json := do
  if let some f := Carry.all.find? (·.name == op) then
    let [(v,y),(1,c)] := rest | throw "carry arguments"
    if v != w || attr.isSome || slot > 1 || out != (if slot == 0 then w else 1) then
      throw "carry result"
    let (.val low, .val flag) := f.eval (.val a) (.val (BitVec.ofNat w y)) (.val (BitVec.ofNat 1 c))
      | return absent
    return if slot == 0 then response low else response flag
  if slot != 0 then throw "result index"
  if let some f := SaturatingTrunc.all.find? (·.name == op) then
    if out ≥ w || !rest.isEmpty || attr.isSome then throw "truncation"
    let .val b := (f.eval (.val a) : Value out) | return absent
    return response b
  if let some f := Count.all.find? (·.name == op) then
    if !rest.isEmpty || attr.isSome then throw "count operands"
    if 2^out ≤ w && !f.fits out a then return absent
    let .val b := (f.eval (.val a) : Value out) | return absent
    return response b
  if out != w then throw "integer result width"
  if op == "G_INSERT" then
    let [(v,y)] := rest | throw "insert"
    let some i := attr | throw "missing offset"
    if v ≥ w || i + v > w then return absent
    let .val b := insertBits i (.val a) (.val (BitVec.ofNat v y)) | return absent
    return response b
  if ["G_ASSERT_SEXT","G_ASSERT_ZEXT","G_ASSERT_ALIGN"].contains op then
    let some k := attr | throw "missing assertion"
    if !rest.isEmpty || k == 0 then throw "assertion"
    if op == "G_ASSERT_ALIGN" then
      if k ≥ 2^63 || k &&& (k-1) != 0 then throw "alignment"
      return if a.toNat % k == 0 then response a else absent
    if k ≥ w then throw "extension assertion"
    let low := a.setWidth k
    let ext := if op == "G_ASSERT_SEXT" then low.signExtend w else low.setWidth w
    return if ext == a then response a else absent
  if attr.isSome then throw "unexpected attribute"
  match rest with
  | [] =>
    if op != "G_BSWAP" && op != "G_BITREVERSE" then throw "unary operation"
    if op == "G_BSWAP" && w % 16 != 0 then return absent
    let .val b := reverseVal (op == "G_BSWAP") (.val a) | return absent
    return response b
  | [(v,y)] =>
    if v != w || !["G_UDIV","G_SDIV","G_UREM","G_SREM"].contains op then throw "division"
    let b := BitVec.ofNat w y
    let signed := op == "G_SDIV" || op == "G_SREM"
    if y == 0 || (signed && a.toNat == 2^(w-1) && b.toInt == -1) then return absent
    let qr := divRem signed a b
    return response (if op == "G_SREM" || op == "G_UREM" then qr.2 else qr.1)
  | [(v,y),(k,z)] =>
    if op == "G_SBFX" || op == "G_UBFX" then
      if v != k then throw "bitfield index widths"
      if z == 0 || y + z > w then return absent
      let .val b := bitField (op == "G_SBFX") y z (.val a) | return absent
      return response b
    if v != w || (op != "G_FSHL" && op != "G_FSHR") then throw "funnel shift"
    let .val b := funnel (op == "G_FSHL") (.val a) (.val (BitVec.ofNat w y)) (.val (BitVec.ofNat k z))
      | return absent
    return response b
  | _ => throw "operand count"

end GMIR.IntegerFold
