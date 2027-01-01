import GMIR.Traps
namespace GMIR
open Lean

abbrev Result := Except String

def hex (w : Nat) (s : String) : Result (BitVec w) := do
  if s.length != (w + 3) / 4 then throw "hex width"
  let mut n := 0
  for c in s.toList do
    let d := "0123456789abcdef".toList.idxOf c
    if d ≥ 16 then throw "hex digit"
    n := 16 * n + d
  if n ≥ 2^w then throw "literal overflow"
  return BitVec.ofNat w n

structure Term where
  w : Nat
  term : Expr w
  cost : Nat := 1

def Term.atWidth (t : Term) (w : Nat) : Result (Expr w) :=
  if h : t.w = w then .ok (h ▸ t.term) else .error "operand width"

def boundedWidth (limit : Nat) (j : Json) : Result Nat := do
  let w ← j.getNat?
  if w == 0 || w > limit then throw "width"
  return w

def width := boundedWidth 256

def ref (limit : Nat) (ws : Array Nat) (ns : Array (List Term)) (j : Json) : Result Term := do
  match (← j.getArr?).toList with
  | [.str "in", i, w] =>
    let k ← i.getNat?
    let n ← boundedWidth limit w
    if ws[k]? != some n then throw "input"
    return ⟨n, .input k, 1⟩
  | [.str "lit", w, .str x] =>
    let n ← boundedWidth limit w
    return ⟨n, .lit (← hex n x), 1⟩
  | [.str "n", i, slot] =>
    let some results := ns[← i.getNat?]? | throw "forward reference"
    let some t := results[← slot.getNat?]? | throw "slot"
    return t
  | _ => throw "reference"

def operations : List Op :=
  [.and,.or,.xor,.add,.sub,.mul,.smax,.smin,.umax,.umin,
   .uaddsat,.saddsat,.usubsat,.ssubsat,.umulh,.smulh,.uavgfloor,.uavgceil,
   .savgfloor,.savgceil,.abds,.abdu,.clmul,.clmulh,.clmulr,.pext,.pdep]

def offsetOf (op : String) : Result Nat := do
  let field := (op.dropWhile (· != ':')).drop 1 |>.toString
  if field.length > 3 then throw "field offset"
  let some i := field.toNat? | throw "field offset"
  return i

/-- Match the exact input pair or its low parts, in operand order. -/
def Guard.permitsDiv (s : Bool) {n : Nat} (a b : Expr n) : Guard → Bool
  | .conj l r => l.permitsDiv s a b || r.permitsDiv s a b
  | .divFits signed w k i j =>
    signed == s && match a, b with
    | .input x, .input y => n == w && x == i && y == j
    | @Expr.part u _ (.input x) 0, @Expr.part v _ (.input y) 0
    | @Expr.resize u _ false (.input x), @Expr.resize v _ false (.input y) =>
      n == k && u == w && v == w && x == i && y == j
    | _, _ => false
  | _ => false

/-- The condition that a division of a local statement does not trap, or none if the
    literals or the guard already show it. -/
def Guard.trapNeed (g : Guard) : {w : Nat} → Expr w → Option (Expr 1)
  | w, .division signed paired rem a b =>
    let safe := match b with
      | .lit y => y != 0 && (!(signed && y == BitVec.allOnes w) ||
          match a with
          | .lit x => x != BitVec.intMin w
          | _ => false)
      | _ => g.permitsDiv signed a b
    if safe then none else (Expr.division signed paired rem a b).runs
  | _, _ => none

/-- The conditions of `(Expr.lit 1).under cs`. -/
def conditionsOf : Expr 1 → Option (List (Expr 1))
  | .lit x => if x = 1 then some [] else none
  | .requireBit c x => (conditionsOf x).map (c :: ·)
  | _ => none

/-- The first `n` conditions of `x.under cs`. -/
def firstConditions : Nat → {w : Nat} → Expr w → List (Expr 1)
  | n+1, _, .requireBit c x => c :: firstConditions n x
  | _, _, _ => []

/-- The nodes that one side of the outputs uses. A node refers to earlier nodes only. -/
def usedNodes (nodes : Array Json) (roots : List Json) : Array Bool := Id.run do
  let mark := fun (seen : Array Bool) (r : Json) =>
    match r.getArr?.toOption.map (·.toList) with
    | some [.str "n", i, _] => (i.getNat?.toOption.map fun k => seen.setIfInBounds k true).getD seen
    | _ => seen
  let mut seen := roots.foldl mark (.replicate nodes.size false)
  for k in (List.range nodes.size).reverse do
    if seen[k]! then
      if let some args := (nodes[k]!.getArr?.toOption.bind (·[2]?)).bind (·.getArr?.toOption) then
        seen := args.foldl mark seen
  return seen

/-- A division that can trap needs the form of `guardRule`: the last output lists the conditions of
    both sides, and each other output has the conditions of the source. `needS` and `needT` are the
    conditions of the divisions that the source and the target use. -/
def coversTraps (needS needT : List (Expr 1)) (outputs : List Output) : Bool :=
  let show_ := fun (c : Expr 1) => let (r, nodes) := c.emit.run #[]; (toJson [r, toJson nodes]).compress
  needS.isEmpty && needT.isEmpty ||
  match outputs.getLast? with
  | some ⟨1, s, t⟩ =>
    match conditionsOf s, conditionsOf t with
    | some cs, some ct =>
      let names := cs.map show_
      needS.all (fun c => names.contains (show_ c)) && needT.all (fun c => (ct.map show_).contains (show_ c)) &&
        outputs.dropLast.all fun o => (firstConditions cs.length o.src).map show_ == names
    | _, _ => false
  | _ => false

/-- The key of a fixed-point operation: `NAME:SCALE` or `NAME:SCALE:edge`. -/
def fixOf (op : String) : Option (FixOp × Nat × Bool) := do
  let name :: scale :: rest := op.splitOn ":" | none
  let f ← FixOp.all.find? (·.name == name)
  if scale.length > 3 then none
  let n ← scale.toNat?
  if toString n != scale then none
  match rest with
  | [] => some (f, n, false)
  | ["edge"] => some (f, n, true)
  | _ => none

def instructionBounded (maxCost : Nat) (_ : Guard) (op : String) (ws : List Nat) (args : List Term) : Result (List Term) := do
  let cost := 1 + (args.map Term.cost).sum
  if cost > maxCost then throw "expression budget"
  if ["G_SDIV","G_UDIV","G_SREM","G_UREM","G_SDIVREM","G_UDIVREM"].contains op then
    let [a,b] := args | throw "division arity"
    let paired := op.endsWith "DIVREM"
    let signed := op.startsWith "G_S"
    if ws != (if paired then [a.w,a.w] else [a.w]) then throw "division result"
    let d ← b.atWidth a.w
    let term := fun rem => Term.mk a.w (.division signed paired rem a.term d) cost
    return if paired then [term false, term true] else [term (op.endsWith "REM")]
  if op == "G_FFREXP" then
    let [w,k] := ws | throw "frexp results"
    let [a] := args | throw "frexp operand"
    if !FPBits.supported w then throw "floating width"
    let x ← a.atWidth w
    return [⟨w,.frexpMant k x,cost⟩, ⟨k,.frexpExp x,cost⟩]
  if op == "G_MERGE_VALUES" then
    let [w] := ws | throw "merge result"
    let a :: rest := args.reverse | throw "missing pieces"
    if rest.isEmpty || args.length > 64 || w != a.w * args.length then throw "merge shape"
    let mut xs := Pieces.last a.term
    for b in rest do xs := .more (← b.atWidth a.w) xs
    return [⟨w,.merge xs,cost⟩]
  match ws, args with
  | [1], [a,b,lo,hi] =>
    if op != "within" then throw "bounds opcode"
    return [⟨1,.within a.term (← b.atWidth a.w) (← lo.atWidth a.w) (← hi.atWidth a.w),cost⟩]
  | w :: _ :: _, [a] =>
    if op != "G_UNMERGE_VALUES" || ws.length > 64 || a.w != w * ws.length ||
       !ws.all (· == w) then throw "unmerge shape"
    return (List.range ws.length).map fun i => ⟨w,.part a.term i,cost⟩
  | [w,1], [a,b,c] =>
    let some f := Carry.all.find? (·.name == op) | throw "carry opcode"
    let x ← a.atWidth w
    let y ← b.atWidth w
    let z ← c.atWidth 1
    return [⟨w,.carryLow f x y z,cost⟩, ⟨1,.carryOut f x y z,cost⟩]
  | [w,1], [a,b] =>
    let some f := Overflow.all.find? (·.name == op) | throw "multi-result opcode"
    let x ← a.atWidth w
    let y ← b.atWidth w
    return [⟨w,.wrapped f x y,cost⟩, ⟨1,.overflow f x y,cost⟩]
  | [w], [a,b] =>
    if op == "require" then
      return [⟨w,.requireBit (← a.atWidth 1) (← b.atWidth w),cost⟩]
    if op.startsWith "G_INSERT:" then
      let i ← offsetOf op
      if b.w ≥ w || i + b.w > w then throw "insert range"
      return [⟨w,.insert i (← a.atWidth w) b.term,cost⟩]
    if op == "G_FLDEXP" then
      if !FPBits.supported w then throw "floating width"
      return [⟨w,.ldexp (← a.atWidth w) b.term,cost⟩]
    if op == "G_FCOPYSIGN" then
      if !FPBits.supported w || !FPBits.supported b.w then throw "floating width"
      return [⟨w,.copySign (← a.atWidth w) b.term,cost⟩]
    if op.startsWith "G_FCMP:" then
      let p := FPBits.predicates.idxOf (op.drop 7).toString
      if w != 1 || !FPBits.supported a.w || p ≥ 16 then throw "floating predicate"
      return [⟨1,.fcmp p a.term (← b.atWidth a.w),cost⟩]
    if op == "G_ROTL" || op == "G_ROTR" then
      return [⟨w,.rotateBy (op == "G_ROTL") (← a.atWidth w) b.term,cost⟩]
    if op == "G_SSHLSAT" || op == "G_USHLSAT" then
      return [⟨w,.shlSat (op == "G_SSHLSAT") (← a.atWidth w) b.term,cost⟩]
    if op == "G_SCMP" || op == "G_UCMP" then
      if w < 2 then throw "three-way comparison result"
      return [⟨w,.cmp3 (op == "G_SCMP") a.term (← b.atWidth a.w),cost⟩]
    if op == "G_SHL" then return [⟨w,.shl (← a.atWidth w) b.term,cost⟩]
    if op == "G_LSHR" then return [⟨w,.lshr (← a.atWidth w) b.term,cost⟩]
    if op == "G_ASHR" then return [⟨w,.ashr (← a.atWidth w) b.term,cost⟩]
    if let some f := operations.find? (·.name == op) then
      return [⟨w,.bin f (← a.atWidth w) (← b.atWidth w),cost⟩]
    let some p := [Pred.eq,.ne,.slt,.sgt,.ugt,.ult,.sge,.sle,.uge,.ule].find? ("G_ICMP:" ++ ·.name == op)
      | throw "unsupported"
    if w != 1 then throw "comparison width"
    return [⟨1,.cmp p a.term (← b.atWidth a.w),cost⟩]
  | [w], [a] =>
    if let some f := SaturatingTrunc.all.find? (·.name == op) then
      if w ≥ a.w then throw "saturating truncation"
      return [⟨w,.truncSat f a.term,cost⟩]
    if op.startsWith "G_EXTRACT:" then
      let i ← offsetOf op
      if w ≥ a.w || i + w > a.w then throw "extract range"
      return [⟨w,.extract i a.term,cost⟩]
    if let some f := Count.all.find? (·.name == op) then
      let largest := match f with
        | .leadingNZ | .trailingNZ | .sign => a.w - 1
        | _ => a.w
      if 2^w ≤ largest then
        let .lit x := a.term | throw "count result too narrow"
        if !f.fits w x then throw "count result too narrow"
      return [⟨w,.count f a.term,cost⟩]
    if op == "G_ORC_B" then
      if w != 32 && w != 64 then throw "ORC.B width"
      return [⟨w,.orc (← a.atWidth w),cost⟩]
    if op == "G_BSWAP" || op == "G_BITREVERSE" then
      if op == "G_BSWAP" && w % 16 != 0 then throw "byte swap width"
      return [⟨w,.reverse (op == "G_BSWAP") (← a.atWidth w),cost⟩]
    if op.startsWith "G_SEXT_INREG:" then
      let field := op.drop "G_SEXT_INREG:".length
      if field.toString.length > 3 then throw "in-register width"
      let some k := field.toString.toNat? | throw "in-register width"
      if k == 0 || k ≥ w then throw "in-register width"
      return [⟨w,.sextInReg k (← a.atWidth w),cost⟩]
    if op.startsWith "G_IS_FPCLASS:" then
      let field := (op.drop "G_IS_FPCLASS:".length).toString
      if w != 1 || !FPBits.supported a.w || field.length > 4 then throw "floating class"
      let some mask := field.toNat? | throw "floating class"
      if mask ≥ 1024 then throw "floating class"
      return [⟨1,.fpClass mask a.term,cost⟩]
    if op == "TRUTH" then
      if w != 1 || a.w < 2 then throw "truth value"
      return [⟨1,.truth a.term,cost⟩]
    if op == "G_FNEG" || op == "G_FABS" then
      if !FPBits.supported w then throw "floating width"
      return [⟨w,.fpSign (op == "G_FNEG") (← a.atWidth w),cost⟩]
    if op == "G_ABS" then return [⟨w,.abs (← a.atWidth w),cost⟩]
    if op == "G_FPEXT" || op == "G_FPTRUNC" then
      if !FPBits.supported w || !FPBits.supported a.w then throw "unsupported"
      if (if op == "G_FPEXT" then a.w ≥ w else a.w ≤ w) then throw "floating cast"
      return [⟨w,.fpResize a.term,cost⟩]
    if op == "G_FPTOSI_SAT" || op == "G_FPTOUI_SAT" then
      if !FPBits.supported a.w then throw "unsupported"
      return [⟨w,.fromFPSat (op == "G_FPTOSI_SAT") a.term,cost⟩]
    if op == "G_FPTOSI" || op == "G_FPTOUI" then
      if !FPBits.supported a.w then throw "unsupported"
      return [⟨w,.fromFP (op == "G_FPTOSI") a.term,cost⟩]
    if op == "G_SITOFP" || op == "G_UITOFP" then
      if ![16,32,64].contains w || a.w > 64 then throw "unsupported"
      return [⟨w,.toFP (op == "G_SITOFP") a.term,cost⟩]
    if !(op == "G_TRUNC" && w < a.w ||
         (op == "G_ZEXT" || op == "G_SEXT") && w > a.w) then throw "cast"
    return [⟨w,.resize (op == "G_SEXT") a.term,cost⟩]
  | [w], [c,a,b] =>
    -- `b` is the rounding direction. A division can trap, and `Guard.trapNeed` does not cover it.
    if let some (f, scale, edge) := fixOf op then
      if f.div then throw "unsupported"
      if !f.scaleOK w scale then throw "fixed-point scale"
      return [⟨w,.fix f scale edge false (← c.atWidth w) (← a.atWidth w) (← b.atWidth 1),cost⟩]
    if op == "G_SBFX" || op == "G_UBFX" then
      let size ← b.atWidth a.w
      let literals := match a.term, size with
        | .lit _, .lit _ => true
        | _, _ => false
      if !literals then
        return [⟨w,.field (op == "G_SBFX") false (← c.atWidth w) a.term size,cost⟩]
      -- The LLVM operand contract requires an in-bounds, nonempty range.
      let .lit i := a.term | throw "unsupported"
      let .lit k := (← b.atWidth a.w) | throw "unsupported"
      if k.toNat == 0 || i.toNat + k.toNat > w then throw "bitfield range"
      return [⟨w,.bfx (op == "G_SBFX") (← c.atWidth w) i k,cost⟩]
    if op == "G_FSHL" || op == "G_FSHR" then
      return [⟨w,.funnelShift (op == "G_FSHL") (← c.atWidth w) (← a.atWidth w) b.term,cost⟩]
    if op != "G_SELECT" then throw "select"
    return [⟨w,.select (← c.atWidth 1) (← a.atWidth w) (← b.atWidth w),cost⟩]
  | _, _ => throw "arity"

def instruction := instructionBounded 256

/-- `maxWidth` is the width limit of the inputs. Only `defined` can have an input of
    more than 256 bits, because it does not read the bits. -/
def decodeAtom (ws : Array Nat) (g : Json) (maxWidth : Nat := 256) : Result Guard := do
  match (← g.getArr?).toList with
  | [.str "defined",w,i] =>
    let n ← boundedWidth maxWidth w
    let k ← i.getNat?
    if ws[k]? != some n then throw "guard operand"
    return .defined n k
  | [.str "fits32",.bool s] =>
    if ws != #[32] then throw "integer conversion guard"
    return .fits s
  | [.str "integral32"] =>
    if ws != #[32] then throw "floating conversion guard"
    return .integral
  | [.str "cover",w,i,j] | [.str "trailComplement",w,i,j] =>
    let n ← width w
    let a ← i.getNat?
    let b ← j.getNat?
    if ws[a]? != some n || ws[b]? != some n then throw "mask operands"
    return if (← g.getArr?)[0]! == .str "cover" then .cover n a b else .trailComplement n a b
  | [.str "high",w,k,i,.bool o] =>
    let n ← width w
    let m ← width k
    let a ← i.getNat?
    if ws[a]? != some n || m ≥ n then throw "high"
    return .high n m a o
  | [.str "trailing",w,i,v,j,.bool o] =>
    let n ← width w
    let m ← width v
    let a ← i.getNat?
    let b ← j.getNat?
    if ws[a]? != some n || ws[b]? != some m then throw "trailing"
    return .trailing n a m b o
  | [.str "bound",w,v,j,.bool lt] =>
    let n ← width w
    let m ← width v
    let b ← j.getNat?
    if ws[0]? != some n || ws[b]? != some m then throw "bound"
    return .bound n m b lt
  | [.str "true"] => return .always
  | [.str "boundedOnes",w,v] =>
    let n ← width w
    let m ← width v
    if ws != #[n,m] || m ≥ n then throw "boundedOnes"
    return .boundedOnes n m
  | [.str "lowBits",w,k,.bool o] =>
    let n ← width w
    let m ← width k
    if ws != (if o then #[n,n] else #[n]) || m ≥ n then throw "lowBits"
    return .lowBits n m o
  | [.str "shiftAtLeast",w,k] =>
    let n ← width w
    let m ← width k
    if ws != #[n,n] || m ≥ n then throw "shiftAtLeast"
    return .shiftAtLeast n m
  | [.str "active",w,v,i] =>
    let n ← width w
    let m ← width v
    let j ← i.getNat?
    if ws[j]? != some n || ws[1]? != some m then throw "active"
    return .active n m j
  | [.str "signZero",w] =>
    let n ← width w
    if ws[0]? != some n then throw "signZero"
    return .signZero n
  | [.str "leadingZeros",w,v] =>
    let n ← width w
    let m ← width v
    if ws != #[n,m] then throw "leadingZeros"
    return .leadingZeros n m
  | [.str "ult",w,i,j] =>
    let n ← width w
    let l ← i.getNat?
    let r ← j.getNat?
    if ws[l]? != some n || ws[r]? != some n then throw "range"
    return .ult n l r
  | [.str "ashrMask",w,v] =>
    let n ← width w
    let m ← width v
    if ws != #[n,m,n] then throw "ashrMask"
    return .ashrMask n m
  | [.str "absRange",w] =>
    let n ← width w
    if ws != #[n,n] then throw "absRange"
    return .absRange n
  | [.str "shlMask",w] | [.str "doubleShift",w] =>
    let n ← width w
    if ws != #[n,n,n] then throw "shift guard"
    return if (← g.getArr?)[0]! == .str "shlMask" then .shlMask n else .doubleShift n
  | [.str "both",w] =>
    let n ← width w
    if ws != #[n,n] then throw "both"
    return .both n
  | [.str "subset",w] =>
    let n ← width w
    if ws != #[n,n,n] then throw "subset"
    return .subset n
  | [.str "low",w,k] =>
    let n ← width w
    let m ← width k
    if ws != #[m,n] || m ≥ n then throw "low"
    return .low n m
  | [.str op, w, i] =>
    let n ← width w
    let k ← i.getNat?
    if ws[k]? != some n then throw "guard operand"
    match op with
    | "nonzero" => return .fact n k .nonzero
    | "powerof2" => return .fact n k .powerOfTwo
    | "ones" => return .ones n k
    | "zero" => return .zero n k
    | _ => throw "guard"
  | [.str op,w,i,a] =>
    let n ← width w
    let k ← i.getNat?
    if ws[k]? != some n then throw "guard operand"
    match op with
    | "signbits" =>
      let count ← width a
      if count > n then throw "sign bit count"
      return .fact n k (.signBits count)
    | "signbit" => return .fact n k (.signBit (← a.getBool?))
    | "fpclasses" =>
      let mask ← a.getNat?
      if !FPBits.supported n || mask > 1023 then throw "FP classes"
      return .fact n k (.fpClasses mask)
    | "ranges" =>
      let bounds ← a.getArr?
      if bounds.isEmpty || bounds.size % 2 != 0 then throw "range pairs"
      let mut pairs := []
      for i in [0:bounds.size:2] do
        let lo ← hex n (← bounds[i]!.getStr?)
        let hi ← hex n (← bounds[i+1]!.getStr?)
        pairs := (lo,hi) :: pairs
      return .fact n k (.intervals pairs.reverse)
    | "align" =>
      let m ← hex n (← a.getStr?)
      if m &&& (m+1) != 0 then throw "alignment mask"
      return .fact n k (.aligned m)
    | "required" => return .required n k (← hex n (← a.getStr?))
    | _ => throw "guard"
  | [.str op,w,i,j,.num k] =>
    if op != "sdivfits" && op != "udivfits" then throw "guard"
    let n ← width w
    let m ← width (.num k)
    let x ← i.getNat?
    let y ← j.getNat?
    if m > n || ws[x]? != some n || ws[y]? != some n then throw "division guard"
    return .divFits (op == "sdivfits") n m x y
  | [.str "knownbits",w,i,.str zero,.str one] =>
    let n ← width w
    let k ← i.getNat?
    if ws[k]? != some n then throw "guard operand"
    let z ← hex n zero
    let o ← hex n one
    if z &&& o != 0 then throw "conflicting known bits"
    return .knownBits n k z o
  | [.str op,w,i,.str lo,.str hi] =>
    let n ← width w
    let k ← i.getNat?
    if ws[k]? != some n then throw "guard operand"
    let a ← hex n lo
    let b ← hex n hi
    let signed := op == "srange"
    if !signed && op != "urange" then throw "range"
    if (if signed then b.slt a else b.ult a) then throw "empty range"
    return .fact n k (.range signed a b)
  | [.str "masks",w,i,j,.bool o] =>
    let n ← width w
    let k ← i.getNat?
    let l ← j.getNat?
    if ws[k]? != some n || ws[l]? != some n then throw "guard operands"
    return .masks n k l o
  | _ => throw "guard shape"

/-- Vector guards expand to one scalar atom per lane, in input order. -/
def decodeGuard (ws : Array Nat) (g : Json) (limit : Nat := 256) (maxWidth : Nat := 256) :
    Result Guard := do
  match limit, (← g.getArr?).toList with
  | fuel+1, [.str "and",l,r] =>
    return .conj (← decodeAtom ws l maxWidth) (← decodeGuard ws r fuel maxWidth)
  | 0, _ => throw "too many guards"
  | _, _ => decodeAtom ws g maxWidth

def decodeBounded (maxInputs maxNodes maxWidth : Nat)
    (decodeNode : Guard → String → List Nat → List Term → Result (List Term))
    (j : Json) : Result Rule := do
  let ws ← (← (← j.getObjVal? "inputs").getArr?).mapM (boundedWidth maxWidth)
  let nodes ← (← j.getObjVal? "nodes").getArr?
  let outputs ← (← j.getObjVal? "outputs").getArr?
  if ws.size > maxInputs || nodes.size > maxNodes || outputs.isEmpty || outputs.size > 64 then throw "size"
  let g ← decodeGuard ws (← j.getObjVal? "guard") (maxWidth := maxWidth)
  let mut ns := #[]
  for n in nodes do
    let [.str op, .arr widths, .arr args] := (← n.getArr?).toList | throw "node"
    let ts ← decodeNode g op (← widths.toList.mapM (boundedWidth maxWidth))
      (← args.toList.mapM (ref maxWidth ws ns))
    ns := ns.push ts
  let mut os := []
  -- Preserve the previous worst case of eight pairs of 256-term expressions.
  let mut cost := 0
  for o in outputs do
    let [s,t] := (← o.getArr?).toList | throw "output"
    let x ← ref maxWidth ws ns s
    let y ← ref maxWidth ws ns t
    cost := cost + x.cost + y.cost
    if cost > 4096 then throw "expression budget"
    os := os ++ [Output.mk x.w x.term (← y.atWidth x.w)]
  let r := Rule.mk ws.toList g os
  -- `Expr.eval` gives an arbitrary value to a division that traps, so the statement must exclude it.
  let needs := ns.map fun ts => ts.findSome? fun t => g.trapNeed t.term
  let needed := fun (side : Nat) =>
    let used := usedNodes nodes (outputs.toList.filterMap fun o => (o.getArr?.toOption).bind (·[side]?))
    (List.range nodes.size).filterMap fun k => if used[k]! then needs[k]! else none
  if !coversTraps (needed 0) (needed 1) os then throw "unsupported divisor"
  if r.json != j then throw "noncanonical DAG"
  return r

def decodeWith := decodeBounded 16 64 256
def decode := decodeWith instruction

end GMIR
