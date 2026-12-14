import GMIR.FloatingFold
import GMIR.IntegerFold
import GMIR.Decode

namespace GMIR.FoldRequest
open Lean FloatingFold

def observed {w : Nat} (r : Observation w) : Json :=
  toJson [Json.str r.1.toHex, toJson r.2]

/-- Concrete compiler probes only. A response is never a proof or a refutation. -/
def request (j : Json) : Result Json := do
  let [.str name,r,ty,attr,slot,args] := (← j.getArr?).toList | throw "fold fields"
  let out ← width ty
  let rm ← r.getNat?
  let ps ← (← args.getArr?).toList.mapM fun a => do
    let [bits,.str v] := (← a.getArr?).toList | throw "fold argument"
    let n ← width bits
    return (n, (← hex n v).toNat)
  let (w,x) :: rest := ps | throw "empty operands"
  let a := BitVec.ofNat w x
  let strictMode := name.startsWith "G_STRICT_"
  let op := (name.drop (if strictMode then 9 else 2)).toString
  if !name.startsWith "G_" || rm > 4 || (!strictMode && rm != 1) then throw "fold profile"
  if !strictMode && (!op.startsWith "F" || op == "FSHL" || op == "FSHR") && !op.startsWith "INTRINSIC_" &&
     op != "LLROUND" && op != "LROUND" then
    return ← IntegerFold.request op a out (← slot.getNat?) attr rest
  if !FPBits.supported w || slot != toJson 0 then throw "fold profile"
  if strictMode && (op == "FCMP" || op == "FCMPS") then
    let [(v,y)] := rest | throw "comparison"
    let p := FPBits.predicates.idxOf (← attr.getStr?)
    if v != w || out != 1 || p ≥ 16 then throw "comparison type"
    return observed (compareStrict (op == "FCMPS") p a (BitVec.ofNat w y))
  if !strictMode && rest.isEmpty && attr == .null then
    if ["FPTOSI","FPTOUI","FPTOSI_SAT","FPTOUI_SAT","LLROUND","LROUND",
        "INTRINSIC_LRINT","INTRINSIC_LLRINT"].contains op then
      if w == 32 && out == 32 && (op == "FPTOSI" || op == "FPTOUI") then
        match Binary32.toInteger (op == "FPTOSI") (.val (a.setWidth 32)) with
        | .val b => return observed (b,0)
        | .poison => return toJson [Json.null,toJson 0]
      return toJson [toJson ((integer out op a).map BitVec.toHex),toJson 0]
    if FPBits.supported out && ((op == "FPTRUNC" && w > out) || (op == "FPEXT" && w < out)) then
      return observed (resize out a,0)
    if out != w then throw "conversion width"
    if op == "FCANONICALIZE" then return observed ((if nan a then quiet a else a),0)
    let some mode := [("FFLOOR",3),("FCEIL",2),("INTRINSIC_TRUNC",0),("FRINT",1),
                      ("FNEARBYINT",1),("INTRINSIC_ROUNDEVEN",1),("INTRINSIC_ROUND",4)].lookup op
      | throw "unsupported"
    return observed (integral mode a,0)
  if out != w || attr != .null then throw "fold result"
  if op == "FLDEXP" then
    let [(v,y)] := rest | throw "ldexp"
    if v != 32 && v != 64 then throw "exponent type"
    return observed (ldexp rm a (BitVec.ofNat v y).toInt)
  if !rest.all (·.1 == w) then throw "mixed operands"
  match rest.map (fun p => BitVec.ofNat w p.2) with
  | [b] =>
    if !strictMode && ["FMINNUM","FMAXNUM","FMINNUM_IEEE","FMAXNUM_IEEE","FMINIMUM",
                      "FMAXIMUM","FMINIMUMNUM","FMAXIMUMNUM"].contains op then
      return observed (minmax op a b,0)
    if !["FADD","FSUB","FMUL","FDIV","FREM"].contains op then throw "unsupported"
    return observed (binary op rm a b)
  | [b,c] =>
    if op == "FMA" then return observed (fused rm a b c)
    if !strictMode && op == "FMAD" then
      return observed (binary "FADD" rm (binary "FMUL" rm a b).1 c)
    throw "unsupported"
  | _ => throw "fold arity"
end GMIR.FoldRequest
