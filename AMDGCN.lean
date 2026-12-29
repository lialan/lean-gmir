import GMIR.Quote

/-! Target-specific scalar adapter, separate from target-independent GMIR. -/
namespace AMDGCN
open Lean GMIR

open GMIR.FloatingFold

/-- The machine exponent agrees with the source specialization, including subnormals. -/
theorem splitExponent (x : BitVec w) (hw : w = 16 ∨ w = 32 ∨ w = 64) :
    (splitFP x).2 = frexpExp x := by
  have bound := Nat.mod_lt x.toNat (Nat.two_pow_pos (w - 1))
  change FPBits.magnitude x < _ at bound
  have sub : FPBits.magnitude x ≠ 0 → FPBits.magnitude x < hidden w → (FPBits.magnitude x).log2 < fraction w :=
    fun h nz => (Nat.log2_lt h).mpr nz
  rcases hw with rfl|rfl|rfl <;>
    simp [splitFP, frexpExp, fraction, infinity, hidden, Nat.shiftRight_eq_div_pow] at * <;>
    repeat' (first | omega | split | simp_all)

/-- Choose the quieted mantissa payload and zero exponent for non-finite inputs. -/
theorem frexpSpecialize (x : BitVec w) (k : Nat) :
    frexpResult x (splitFP x).1 (splitFP x).1 (0 : BitVec k) =
      ((splitFP x).1, BitVec.ofInt k (frexpExp x)) := by
  by_cases h : infinity w ≤ FPBits.magnitude x
  · simp [frexpResult, frexpExp, h]
  · simp [frexpResult, h]

def names := ["mul.u24","mul.i24","mulhi.u24","mulhi.i24","ubfe","sbfe",
              "class","frexp.mant","frexp.exp","cvt.off.f32.i4"]

def supports (op : String) (w : Nat) (ws : List Nat) : Bool :=
  match op, ws with
  | "mul.u24", [32,32] | "mul.i24", [32,32] => w == 32 || w == 64
  | "mulhi.u24", [32,32] | "mulhi.i24", [32,32] => w == 32
  | "ubfe", [v,32,32] | "sbfe", [v,32,32] => w == v && (w == 32 || w == 64)
  | "class", [v,32] => w == 1 && FPBits.supported v
  | "frexp.mant", [v] => w == v && FPBits.supported v
  | "frexp.exp", [v] => w == min v 32 && FPBits.supported v
  | "cvt.off.f32.i4", [32] => w == 32
  | _, _ => false

def eval (op : String) (w : Nat) (ws xs : List Nat) : Result (BitVec w) := do
  match op, ws, xs with
  | "mul.u24", _, [a,b] | "mul.i24", _, [a,b] =>
    let low := fun x =>
      let y := BitVec.ofNat 24 x
      if op == "mul.i24" then y.signExtend w else y.setWidth w
    return low a * low b
  | "mulhi.u24", _, [a,b] | "mulhi.i24", _, [a,b] =>
    let extend := fun x =>
      let y := BitVec.ofNat 24 x
      if op == "mulhi.i24" then y.signExtend 64 else y.setWidth 64
    return ((extend a * extend b) >>> 32).setWidth w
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

def opcodePrefix := "G_INTRINSIC:amdgcn-amd-amdhsa:gfx1100:ieee-preserve:llvm.amdgcn."

def instruction (g : Guard) (name : String) (ws : List Nat) (args : List GMIR.Term) : Result (List GMIR.Term) := do
  if !name.startsWith opcodePrefix then return ← GMIR.instruction g name ws args
  let op := (name.drop opcodePrefix.length).toString
  if !names.contains op then throw "unsupported intrinsic"
  let [w] := ws | throw "intrinsic result"
  if !supports op w (args.map GMIR.Term.w) then throw "intrinsic signature"
  let cost := 1 + (args.map GMIR.Term.cost).sum
  if cost > 256 then throw "expression budget"
  match op, args with
  | "mul.u24", [a,b] | "mul.i24", [a,b] | "mulhi.u24", [a,b] | "mulhi.i24", [a,b] =>
    let x ← a.atWidth 32
    let y ← b.atWidth 32
    return [⟨w,.mulLow name (op.endsWith ".i24") (op.startsWith "mulhi.") x y,cost⟩]
  | "ubfe", [a,o,n] | "sbfe", [a,o,n] =>
    return [⟨w,.maskedField name (op == "sbfe") (← a.atWidth w) (← o.atWidth 32) (← n.atWidth 32),cost⟩]
  | "class", [a,m] => return [⟨1,.classMask name a.term (← m.atWidth 32),cost⟩]
  | "frexp.mant", [a] => return [⟨w,.fraction name (← a.atWidth w),cost⟩]
  | "frexp.exp", [a] => return [⟨w,.exponent name a.term,cost⟩]
  | "cvt.off.f32.i4", [a] => return [⟨32,.scaledNibble name (← a.atWidth 32),cost⟩]
  | _, _ => throw "unsupported intrinsic"

def decode := decodeWith instruction

elab "gfx1100% " input:str : term => do
  let .ok j := Json.parse input.getString | throwError "invalid GMIR JSON"
  let .ok r := AMDGCN.decode j | throwError "invalid gfx1100 DAG"
  return toExpr r

end AMDGCN
