import GMIR.Conversion
import GMIR.FloatScale
import GMIR.BitOps
import GMIR.BitRange
import GMIR.FixedPoint
import Lean.Data.Json

namespace GMIR
open Lean

inductive Op where
  | «and» | «or» | xor | add | sub | mul | smax | smin | umax | umin
  | uaddsat | saddsat | usubsat | ssubsat | umulh | smulh | uavgfloor | uavgceil
  | savgfloor | savgceil | abds | abdu | clmul | clmulh | clmulr | pext | pdep
  deriving Repr, DecidableEq

def Op.name : Op → String
  | .and => "G_AND" | .or => "G_OR" | .xor => "G_XOR"
  | .add => "G_ADD" | .sub => "G_SUB" | .mul => "G_MUL"
  | .smax => "G_SMAX" | .smin => "G_SMIN"
  | .umax => "G_UMAX" | .umin => "G_UMIN"

  | .uaddsat => "G_UADDSAT"
  | .saddsat => "G_SADDSAT"
  | .usubsat => "G_USUBSAT"
  | .ssubsat => "G_SSUBSAT"
  | .umulh => "G_UMULH"
  | .smulh => "G_SMULH"
  | .uavgfloor => "G_UAVGFLOOR"
  | .uavgceil => "G_UAVGCEIL"
  | .savgfloor => "G_SAVGFLOOR"
  | .savgceil => "G_SAVGCEIL"
  | .abds => "G_ABDS"
  | .abdu => "G_ABDU"
  | .clmul => "G_CLMUL"
  | .clmulh => "G_CLMULH"
  | .clmulr => "G_CLMULR"
  | .pext => "G_PEXT"
  | .pdep => "G_PDEP"

variable {w v : Nat}

def shift (fn : BitVec w → Nat → BitVec w) : Value w → Value v → Value w
  | .val x, .val y => if y.toNat < w then .val (fn x y.toNat) else .poison
  | _, _ => .poison

/-- Visit mask bits from low to high. The rank is the number of previously selected bits. -/
def maskedBits (deposit : Bool) (x mask : BitVec w) : BitVec w :=
  let state := (List.range w).foldl (fun (s : Nat × Nat) i =>
    if mask.getLsbD i then
      let fromBit := if deposit then s.1 else i
      let toBit := if deposit then i else s.1
      (s.1 + 1, if x.getLsbD fromBit then s.2 ||| (1 <<< toBit) else s.2)
    else s) (0, 0)
  BitVec.ofNat w state.2

def Op.eval : Op → Value w → Value w → Value w
  | .and => band | .or => bor | .xor => bxor | .add => GMIR.add | .sub => GMIR.sub
  | .mul => strict (· * ·)
  | .smax => strict fun x y => if x.slt y then y else x
  | .smin => strict fun x y => if x.slt y then x else y
  | .umax => strict fun x y => if x.ult y then y else x
  | .umin => strict fun x y => if x.ult y then x else y

  | .uaddsat => strict fun x y => sat w false (x.toNat + (y.toNat : Int))
  | .saddsat => strict fun x y => sat w true (x.toInt + y.toInt)
  | .usubsat => strict fun x y => sat w false (x.toNat - (y.toNat : Int))
  | .ssubsat => strict fun x y => sat w true (x.toInt - y.toInt)
  | .umulh => strict fun x y => BitVec.ofNat w ((x.toNat * y.toNat) >>> w)
  | .smulh => strict fun x y => BitVec.ofInt w ((x.toInt * y.toInt) / 2^w)
  | .uavgfloor => strict fun x y => BitVec.ofNat w ((x.toNat + y.toNat) / 2)
  | .uavgceil => strict fun x y => BitVec.ofNat w ((x.toNat + y.toNat + 1) / 2)
  | .savgfloor => strict fun x y => BitVec.ofInt w ((x.toInt + y.toInt) / 2)
  | .savgceil => strict fun x y => BitVec.ofInt w ((x.toInt + y.toInt + 1) / 2)
  | .abds => strict fun x y => BitVec.ofNat w (x.toInt - y.toInt).natAbs
  | .abdu => strict fun x y => BitVec.ofNat w (Int.ofNat x.toNat - y.toNat).natAbs
  | .pext => strict (maskedBits false)
  | .pdep => strict (maskedBits true)
  | .clmul => strict fun x y => BitVec.ofNat w (polynomialProduct x y)
  | .clmulh => strict fun x y => BitVec.ofNat w (polynomialProduct x y >>> w)
  | .clmulr => strict fun x y => BitVec.ofNat w (polynomialProduct x y >>> (w-1))

/-- Both the DAG decoder and concrete folds rule out division traps. -/
def divRem (signed : Bool) (a b : BitVec w) : BitVec w × BitVec w :=
  if signed then (a.sdiv b, a.srem b) else (a / b, a % b)

/-- Every bit of a byte is set iff at least one bit of that byte was set. -/
def orcWord (x : BitVec w) : BitVec w :=
  (BitVec.ofBoolListLE ((List.range w).map fun i =>
    x.extractLsb' (i / 8 * 8) 8 != 0)).setWidth w

def orcVal : Value w → Value w
  | .val x => .val (orcWord x)
  | .poison => .poison

def rotate (left : Bool) : Value w → Value v → Value w
  | .val x, .val n => .val (if left then x.rotateLeft n.toNat else x.rotateRight n.toNat)
  | _, _ => .poison

def threeWay (signed : Bool) : Value w → Value w → Value v
  | .val x, .val y =>
    let less := if signed then x.slt y else x.ult y
    .val (if x == y then 0 else if less then -1 else 1)
  | _, _ => .poison

inductive Pred where
  | eq | ne | slt | sgt | ugt | ult | sge | sle | uge | ule

def Pred.name : Pred → String
  | .slt => "slt" | .sge => "sge" | .sle => "sle" | .uge => "uge" | .ule => "ule"
  | .eq => "eq" | .ne => "ne" | .sgt => "sgt" | .ugt => "ugt" | .ult => "ult"

mutual
inductive Expr : Nat → Type where
  | input (id : Nat) : Expr n
  | lit (x : BitVec n) : Expr n
  | requireBit (c : Expr 1) (a : Expr n) : Expr n
  | within (a b lo hi : Expr n) : Expr 1
  | bin (op : Op) (a b : Expr n) : Expr n
  -- The extension decoder binds the full profile and opcode to a typed operation.
  | mulLow (name : String) (signed high : Bool) (a b : Expr 32) : Expr n
  | maskedField (name : String) (signed : Bool) (a : Expr n) (offset size : Expr 32) : Expr n
  | classMask (name : String) (a : Expr n) (mask : Expr 32) : Expr 1
  | fraction (name : String) (a : Expr n) : Expr n
  | exponent (name : String) (a : Expr m) : Expr n
  | scaledNibble (name : String) (a : Expr 32) : Expr 32
  | frexpMant (k : Nat) (a : Expr n) : Expr n
  | frexpExp (a : Expr m) : Expr n
  | ldexp (a : Expr n) (e : Expr m) : Expr n
  | orc (a : Expr n) : Expr n
  | division (signed paired remainder : Bool) (a b : Expr n) : Expr n
  | rotateBy (left : Bool) (a : Expr n) (b : Expr m) : Expr n
  | shlSat (signed : Bool) (a : Expr n) (b : Expr m) : Expr n
  | cmp3 (signed : Bool) (a b : Expr m) : Expr n
  | shl (a : Expr n) (b : Expr m) : Expr n
  | lshr (a : Expr n) (b : Expr m) : Expr n
  | ashr (a : Expr n) (b : Expr m) : Expr n
  | fpSign (neg : Bool) (a : Expr n) : Expr n
  | copySign (a : Expr n) (b : Expr m) : Expr n
  | fpClass (mask : Nat) (a : Expr n) : Expr 1
  | fcmp (p : Nat) (a b : Expr n) : Expr 1
  | fpResize (a : Expr m) : Expr n
  | fromFPSat (signed : Bool) (a : Expr m) : Expr n
  | fromFP (signed : Bool) (a : Expr m) : Expr n
  | toFP (signed : Bool) (a : Expr m) : Expr n
  | sextInReg (k : Nat) (a : Expr n) : Expr n
  | resize (signed : Bool) (a : Expr m) : Expr n
  -- The truth value that a register of more than one bit holds. A target with the content "zero or one" gives only
  -- 0 and 1 a meaning, so a claim must show that the register has no other value (GMIR/InRange.lean).
  | truth (a : Expr m) : Expr 1
  | cmp (pred : Pred) (a b : Expr n) : Expr 1
  | abs (x : Expr n) : Expr n
  | select (c : Expr 1) (a b : Expr n) : Expr n
  | truncSat (op : SaturatingTrunc) (a : Expr m) : Expr n
  | extract (offset : Nat) (a : Expr m) : Expr n
  | insert (offset : Nat) (a : Expr n) (b : Expr m) : Expr n
  | bfx (signed : Bool) (a : Expr n) (offset size : BitVec m) : Expr n
  -- The offset and the size come from registers. `bfx` is the form with two literals. With `ub`,
  -- operands outside the range are undefined behavior (GMIR/Reading.lean).
  | field (signed ub : Bool) (a : Expr n) (offset size : Expr m) : Expr n
  -- `up` is the rounding direction of this execution. With `ub`, a product that does not fit is
  -- undefined behavior. A quotient that does not fit always is.
  | fix (op : FixOp) (scale : Nat) (edge ub : Bool) (a b : Expr n) (up : Expr 1) : Expr n
  -- The condition that `fix` has no undefined behavior: a defined 1.
  | fixRuns (op : FixOp) (scale : Nat) (edge : Bool) (a b : Expr n) (up : Expr 1) : Expr 1
  | merge (xs : Pieces m) : Expr n
  | part (a : Expr m) (slot : Nat) : Expr n
  | count (op : Count) (a : Expr m) : Expr n
  | reverse (bytes : Bool) (a : Expr n) : Expr n
  | funnelShift (left : Bool) (a b : Expr n) (amount : Expr m) : Expr n
  | carryLow (op : Carry) (a b : Expr n) (c : Expr 1) : Expr n
  | carryOut (op : Carry) (a b : Expr n) (c : Expr 1) : Expr 1
  | wrapped (op : Overflow) (a b : Expr n) : Expr n
  | overflow (op : Overflow) (a b : Expr n) : Expr 1

/-- Equal-sized scalar operands, least significant first. -/
inductive Pieces : Nat → Type where
  | last (a : Expr n) : Pieces n
  | more (a : Expr n) (rest : Pieces n) : Pieces n
end

structure Env where
  read : (w id : Nat) → Value w
  facts : (w id : Nat) → Facts w

def resizeVal (signed : Bool) : Value v → Value w
  | .poison => .poison
  | .val x => .val (if signed then x.signExtend w else x.setWidth w)

def compareVal (p : Pred) : Value w → Value w → Value 1
  | .val a, .val b => .val (BitVec.ofBool (match p with
    | .slt => a.slt b | .sge => b.sle a | .sle => a.sle b | .uge => b.ule a | .ule => a.ule b
    | .eq => a == b | .ne => a != b | .sgt => b.slt a | .ugt => b.ult a | .ult => a.ult b))
  | _, _ => .poison

def choose : Value 1 → Value w → Value w → Value w
  | .val c, x, y => if c = 1 then x else y
  | .poison, _, _ => .poison

/-- Keep the binary32 round-trip theorems on their original definition. -/
def truncateFP (s : Bool) (a : Value v) : Value w :=
  if hv : v = 32 then
    if hw : w = 32 then hw.symm ▸ Binary32.toInteger s (hv ▸ a)
    else generic a
  else generic a
where
  generic : Value v → Value w
    | .poison => .poison
    | .val x =>
      match FloatingFold.integer w (if s then "FPTOSI" else "FPTOUI") x with
      | none => .poison
      | some y => .val y

def absVal : Value w → Value w
  | .poison => .poison
  | .val x => .val (if x.slt 0 then -x else x)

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

def mulLow24 (signed : Bool) (x y : Value 32) : Value w :=
  let low := fun (a : Value 32) => resizeVal (w := w) signed (resizeVal false a : Value 24)
  Op.mul.eval (low x) (low y)

def maskedField (signed : Bool) (a : Value w) : Value 32 → Value 32 → Value w
  | .val o, .val n =>
    let start := o.toNat % w
    let size := min (n.toNat % w) (w - start)
    bitField signed start size a
  | _, _ => .poison

def requireBit (c : Value 1) (a : Value w) := choose c a .poison

/-- The offset has a separate no-wrap check. Equal addresses then mean a
    zero displacement. An object interval includes its one-past address. -/
def within : Value w → Value w → Value w → Value w → Value 1
  | .val a, .val b, lo, hi =>
    if a == b then .val 1 else
    match lo, hi with
    | .val l, .val h =>
      .val (BitVec.ofBool (l != 0 && l.ule a && a.ule h && l.ule b && b.ule h))
    | _, _ => .val 0
  | _, _, _, _ => .poison

mutual
def Expr.eval (e : Env) : {w : Nat} → Expr w → Value w
  | _, .input i => e.read _ i
  | _, .lit x => .val x
  | _, .requireBit c a => GMIR.requireBit (c.eval e) (a.eval e)
  | _, .within a b lo hi => GMIR.within (a.eval e) (b.eval e) (lo.eval e) (hi.eval e)
  | _, .bin op a b => op.eval (a.eval e) (b.eval e)
  | _, .mulLow _ signed high a b =>
    if high then extractBits 32 (mulLow24 signed (a.eval e) (b.eval e) : Value 64)
    else mulLow24 signed (a.eval e) (b.eval e)
  | _, .maskedField _ signed a o n => GMIR.maskedField signed (a.eval e) (o.eval e) (n.eval e)
  | _, .classMask _ a mask =>
    match mask.eval e with
    | .val m => FPBits.classify m.toNat (a.eval e)
    | .poison => .poison
  | _, .fraction _ a =>
    match a.eval e with
    | .val x => .val (splitFP x).1
    | .poison => .poison
  | w, .exponent _ a =>
    match a.eval e with
    | .val x => .val (BitVec.ofInt w (splitFP x).2)
    | .poison => .poison
  | _, .scaledNibble _ a =>
    match a.eval e with
    | .val x => .val (FloatingFold.ldexp 1 (fromInteger 32 (x.setWidth 4).toInt) (-4)).1
    | .poison => .poison
  -- The scalar evaluator picks one permitted non-finite result. The
  -- legalization proof also checks arbitrary non-finite choices.
  | _, .frexpMant _ a =>
    match a.eval e with
    | .val x => .val (splitFP x).1
    | .poison => .poison
  | w, .frexpExp a =>
    match a.eval e with
    | .val x => .val (BitVec.ofInt w (FloatingFold.frexpExp x))
    | .poison => .poison
  | _, .ldexp a b =>
    match a.eval e, b.eval e with
    | .val x, .val y =>
      -- llvm.ldexp preserves its NaN operand, including the sign and payload.
      .val (if FloatingFold.nan x then x else (FloatingFold.ldexp 1 x y.toInt).1)
    | _, _ => .poison
  | _, .orc a => orcVal (a.eval e)
  | _, .division signed _ rem a b =>
    strict (fun x y => let qr := divRem signed x y; if rem then qr.2 else qr.1)
      (a.eval e) (b.eval e)
  | _, .rotateBy left a b => rotate left (a.eval e) (b.eval e)
  | w, .shlSat s a b =>
    shift (fun x n => sat w s ((if s then x.toInt else (x.toNat : Int)) * 2^n)) (a.eval e) (b.eval e)
  | _, .cmp3 s a b => threeWay s (a.eval e) (b.eval e)
  | _, .shl a b => shift (· <<< ·) (a.eval e) (b.eval e)
  | _, .lshr a b => shift (· >>> ·) (a.eval e) (b.eval e)
  | _, .ashr a b => shift BitVec.sshiftRight (a.eval e) (b.eval e)
  | _, .fpSign neg a => FPBits.signOp neg (a.eval e)
  | _, .copySign a b => FPBits.copySign (a.eval e) (b.eval e)
  | _, .fpClass mask a => FPBits.classify mask (a.eval e)
  | _, .fcmp p a b => FPBits.compare p (a.eval e) (b.eval e)
  | w, .fpResize a =>
    match a.eval e with
    | .poison => .poison
    | .val x => .val (FloatingFold.resize w x)
  | w, .fromFPSat s a =>
    match a.eval e with
    | .poison => .poison
    | .val x => .val (FloatingFold.saturatingInteger w s x)
  | _, .fromFP s a => truncateFP s (a.eval e)
  | _, .toFP s a => convert s (a.eval e)
  | _, .sextInReg k a => resizeVal true (resizeVal (w := k) false (a.eval e))
  | _, .resize s a => resizeVal s (a.eval e)
  | _, .truth a => resizeVal false (a.eval e)
  | _, .cmp p a b => compareVal p (a.eval e) (b.eval e)
  | _, .abs x => absVal (x.eval e)
  | _, .select c a b => choose (c.eval e) (a.eval e) (b.eval e)
  | _, .truncSat op a => op.eval (a.eval e)
  | _, .extract i a => extractBits i (a.eval e)
  | _, .insert i a b => insertBits i (a.eval e) (b.eval e)
  | _, .bfx signed a i k => bitField signed i.toNat k.toNat (a.eval e)
  | _, .field signed _ a o k => dynamicField signed (a.eval e) (o.eval e) (k.eval e)
  | _, .fix op scale edge _ a b up => op.value scale edge (a.eval e) (b.eval e) (up.eval e)
  | _, .fixRuns op scale edge a b up => op.runs scale edge (a.eval e) (b.eval e) (up.eval e)
  | _, .merge xs => xs.eval e
  | w, .part a i => extractBits (i * w) (a.eval e)
  | _, .count op a => op.eval (a.eval e)
  | _, .reverse bytes a => reverseVal bytes (a.eval e)
  | _, .funnelShift left a b c => funnel left (a.eval e) (b.eval e) (c.eval e)
  | _, .carryLow op a b c => (op.eval (a.eval e) (b.eval e) (c.eval e)).1
  | _, .carryOut op a b c => (op.eval (a.eval e) (b.eval e) (c.eval e)).2
  | _, .wrapped op a b => (op.eval (a.eval e) (b.eval e)).1
  | _, .overflow op a b => (op.eval (a.eval e) (b.eval e)).2

def Pieces.eval (e : Env) : {v w : Nat} → Pieces v → Value w
  | _, _, .last a => resizeVal false (a.eval e)
  | v, w, .more a rest =>
    match a.eval e, rest.eval (w := w) e with
    | .val x, .val y => .val (x.setWidth w ||| (y <<< v))
    | _, _ => .poison
end

/-- Hash-cons only pure deterministic nodes. Source and target share retained nodes. -/
abbrev Graph := StateM (Array Json) Json

def node (op : String) (widths : List Nat) (args : List Json) (slot := 0) : Graph := do
  let n := toJson [toJson op, toJson widths, toJson args]
  let ns ← get
  let i := ns.idxOf n
  if i == ns.size then set (ns.push n)
  return toJson [toJson "n", toJson i, toJson slot]

mutual
def Expr.emit : {w : Nat} → Expr w → Graph
  | w, .input i => pure (toJson [toJson "in", toJson i, toJson w])
  | w, .lit x => pure (toJson [toJson "lit", toJson w, toJson x.toHex])
  | w, .requireBit c a => do node "require" [w] [← c.emit, ← a.emit]
  | _, .within a b lo hi => do node "within" [1] [← a.emit, ← b.emit, ← lo.emit, ← hi.emit]
  | w, .bin op a b => do node op.name [w] [← a.emit, ← b.emit]
  | w, .mulLow op _ _ a b => do node op [w] [← a.emit, ← b.emit]
  | w, .maskedField op _ a o n => do node op [w] [← a.emit, ← o.emit, ← n.emit]
  | _, .classMask op a b => do node op [1] [← a.emit, ← b.emit]
  | w, .fraction op a => do node op [w] [← a.emit]
  | w, .exponent op a => do node op [w] [← a.emit]
  | _, .scaledNibble op a => do node op [32] [← a.emit]
  | w, .frexpMant k a => do node "G_FFREXP" [w,k] [← a.emit]
  | k, @Expr.frexpExp w _ a => do node "G_FFREXP" [w,k] [← a.emit] 1
  | w, .ldexp a b => do node "G_FLDEXP" [w] [← a.emit, ← b.emit]
  | w, .orc a => do node "G_ORC_B" [w] [← a.emit]
  | w, .division signed paired rem a b => do
    let op := (if signed then "G_S" else "G_U") ++
      (if paired then "DIVREM" else if rem then "REM" else "DIV")
    node op (if paired then [w,w] else [w]) [← a.emit, ← b.emit]
      (if paired && rem then 1 else 0)
  | w, .rotateBy left a b => do node (if left then "G_ROTL" else "G_ROTR") [w] [← a.emit, ← b.emit]
  | w, .shlSat s a b => do node (if s then "G_SSHLSAT" else "G_USHLSAT") [w] [← a.emit, ← b.emit]
  | w, .cmp3 s a b => do node (if s then "G_SCMP" else "G_UCMP") [w] [← a.emit, ← b.emit]
  | w, .shl a b => do node "G_SHL" [w] [← a.emit, ← b.emit]
  | w, .lshr a b => do node "G_LSHR" [w] [← a.emit, ← b.emit]
  | w, .ashr a b => do node "G_ASHR" [w] [← a.emit, ← b.emit]
  | w, .fpSign neg a => do node (if neg then "G_FNEG" else "G_FABS") [w] [← a.emit]
  | w, .copySign a b => do node "G_FCOPYSIGN" [w] [← a.emit, ← b.emit]
  | _, .fpClass mask a => do node ("G_IS_FPCLASS:" ++ toString mask) [1] [← a.emit]
  | _, .fcmp p a b => do node ("G_FCMP:" ++ FPBits.predicates[p]!) [1] [← a.emit, ← b.emit]
  | w, @Expr.fpResize v _ a => do node (if v < w then "G_FPEXT" else "G_FPTRUNC") [w] [← a.emit]
  | w, .fromFPSat s a => do node (if s then "G_FPTOSI_SAT" else "G_FPTOUI_SAT") [w] [← a.emit]
  | w, .fromFP s a => do node (if s then "G_FPTOSI" else "G_FPTOUI") [w] [← a.emit]
  | w, .toFP s a => do node (if s then "G_SITOFP" else "G_UITOFP") [w] [← a.emit]
  | w, .sextInReg k a => do node ("G_SEXT_INREG:" ++ toString k) [w] [← a.emit]
  | w, @Expr.resize v _ s a => do
    node (if v > w then "G_TRUNC" else if s then "G_SEXT" else "G_ZEXT") [w] [← a.emit]
  | _, .truth a => do node "TRUTH" [1] [← a.emit]
  | _, .cmp p a b => do node ("G_ICMP:" ++ p.name) [1] [← a.emit, ← b.emit]
  | w, .abs x => do node "G_ABS" [w] [← x.emit]
  | w, .select c a b => do node "G_SELECT" [w] [← c.emit, ← a.emit, ← b.emit]
  | w, .truncSat op a => do node op.name [w] [← a.emit]
  | w, .extract i a => do node ("G_EXTRACT:" ++ toString i) [w] [← a.emit]
  | w, .insert i a b => do node ("G_INSERT:" ++ toString i) [w] [← a.emit, ← b.emit]
  | w, .bfx signed a i k => do
    node (if signed then "G_SBFX" else "G_UBFX") [w] [← a.emit, ← (Expr.lit i).emit, ← (Expr.lit k).emit]
  | w, .field signed ub a o k => do
    node ((if signed then "G_SBFX" else "G_UBFX") ++ (if ub then ":ub" else "")) [w] [← a.emit, ← o.emit, ← k.emit]
  | w, .fix op scale edge ub a b up => do
    node (op.name ++ ":" ++ toString scale ++ (if edge then ":edge" else "") ++ (if ub then ":ub" else "")) [w]
      [← a.emit, ← b.emit, ← up.emit]
  | _, .fixRuns op scale edge a b up => do
    node (op.name ++ ":" ++ toString scale ++ (if edge then ":edge" else "") ++ ":runs") [1]
      [← a.emit, ← b.emit, ← up.emit]
  | w, .merge xs => do node "G_MERGE_VALUES" [w] (← xs.emit)
  | w, @Expr.part v _ a i => do
    node "G_UNMERGE_VALUES" (List.replicate (v / w) w) [← a.emit] i
  | w, .count op a => do node op.name [w] [← a.emit]
  | w, .reverse bytes a => do node (if bytes then "G_BSWAP" else "G_BITREVERSE") [w] [← a.emit]
  | w, .funnelShift left a b c => do
    node (if left then "G_FSHL" else "G_FSHR") [w] [← a.emit, ← b.emit, ← c.emit]
  | w, .carryLow op a b c => do node op.name [w,1] [← a.emit, ← b.emit, ← c.emit]
  | _, @Expr.carryOut v op a b c => do node op.name [v,1] [← a.emit, ← b.emit, ← c.emit] 1
  | w, .wrapped op a b => do node op.name [w,1] [← a.emit, ← b.emit]
  | _, @Expr.overflow v op a b => do node op.name [v,1] [← a.emit, ← b.emit] 1

def Pieces.emit : {v : Nat} → Pieces v → StateM (Array Json) (List Json)
  | _, .last a => do return [← a.emit]
  | _, .more a rest => do return (← a.emit) :: (← rest.emit)
end

def Facts.max (f : Facts w) := (~~~f.zero).toNat
def Facts.min (f : Facts w) := f.one.toNat

def top (x : BitVec w) (n : Nat) :=
  decide (n ≤ w) && (List.range w).all fun i => decide (i + n < w) || x.getLsbD i

def bottom (x : BitVec w) (n : Nat) :=
  decide (n ≤ w) && (List.range w).all fun i => decide (n ≤ i) || x.getLsbD i

/-- Largest possible absolute value from the two signed endpoints. -/
def Binary32.limit (s : Bool) (f : Facts 32) :=
  if !s || f.max < Binary32.sign then f.max
  else if Binary32.sign ≤ f.min then 2^32 - f.min
  else max (Binary32.sign - f.min) (f.max - Binary32.sign)

def Binary32.fits (s : Bool) (f : Facts 32) :=
  (List.range 34).any fun n =>
    decide (limit s f ≤ 2^n) && f.zero.toNat % 2^(n-24) == 2^(n-24)-1

/-- Both operands are defined, representable at k bits and safe to divide
    at both widths. No trap is represented as a poison value. -/
def divFits (signed : Bool) (k : Nat) : Value w → Value w → Bool
  | .val x, .val y =>
    let a := x.setWidth k
    let b := y.setWidth k
    y != 0 && b != 0 &&
      if signed then
        x.toInt == a.toInt && y.toInt == b.toInt &&
        !(x == BitVec.intMin w && y == -1) && !(a == BitVec.intMin k && b == -1)
      else x.toNat == a.toNat && y.toNat == b.toNat
  | _, _ => false

/-- Constraints on the payload of each non-poison lane. Unlike KnownBits,
    these do not require a separate mask witness in the input environment. -/
inductive ValueFact (w : Nat) where
  | signBits (count : Nat)
  | nonzero
  | signBit (negative : Bool)
  | fpClasses (mask : Nat)
  | range (signed : Bool) (lo hi : BitVec w)
  | intervals (pairs : List (BitVec w × BitVec w))
  | powerOfTwo
  | aligned (mask : BitVec w)

def ValueFact.test (x : BitVec w) : ValueFact w → Bool
  | .signBits n => (x.setWidth (w+1-n)).signExtend w == x
  | .nonzero => x != 0
  | .signBit negative => x.msb == negative
  | .fpClasses mask => FPBits.classBit x &&& mask != 0
  | .range signed lo hi =>
    if signed then lo.sle x && x.sle hi else lo.ule x && x.ule hi
  | .intervals pairs => pairs.any fun (lo, hi) =>
    if lo.ult hi then lo.ule x && x.ult hi else lo.ule x || x.ult hi
  | .powerOfTwo => x != 0 && (x &&& (x - 1)) == 0
  | .aligned mask => (x &&& mask) == 0

def ValueFact.holds (f : ValueFact w) : Value w → Bool
  | .poison => true
  | .val x => f.test x

inductive Guard where
  | fact (w i : Nat) (f : ValueFact w)
  | divFits (signed : Bool) (w k i j : Nat)
  | fits (s : Bool)
  | integral
  | conj (left right : Guard)
  | cover (w i j : Nat)
  | high (w k i : Nat) (ones : Bool)
  | trailing (w i v j : Nat) (ones : Bool)
  | trailComplement (w i j : Nat)
  | bound (w v j : Nat) (lt : Bool)
  | boundedOnes (w v : Nat)
  | lowBits (w k : Nat) (ones : Bool)
  | shiftAtLeast (w k : Nat)
  | active (w v i : Nat)
  | signZero (w : Nat)
  | leadingZeros (w v : Nat)
  | ult (w i j : Nat)
  | ashrMask (w v : Nat)
  | shlMask (w : Nat)
  | doubleShift (w : Nat)
  | absRange (w : Nat)
  | always
  | both (w : Nat)
  | ones (w i : Nat)
  | low (w small : Nat)
  | subset (w : Nat)
  | knownBits (w i : Nat) (zero one : BitVec w)
  | required (w i : Nat) (mask : BitVec w)
  | zero (w i : Nat)
  | masks (w i j : Nat) (ones : Bool)
  | defined (w i : Nat)

def Guard.holds (e : Env) : Guard → Bool
  | .fact w i f => f.holds (e.read w i)
  | .divFits s w k i j => GMIR.divFits s k (e.read w i) (e.read w j)
  | .fits s => Binary32.fits s (e.facts 32 0)
  | .integral => Binary32.integral (e.read 32 0)
  | .conj l r => l.holds e && r.holds e
  | .cover w i j => (e.facts w i).one ||| (e.facts w j).one == BitVec.allOnes w
  | .high w k i o =>
    top (if o then (e.facts w i).one else (e.facts w i).zero) (w-k)
  | .trailing w i v j o =>
    bottom (if o then (e.facts w i).one else (e.facts w i).zero) (e.facts v j).max
  | .trailComplement w i j => bottom (e.facts w i).zero (w - (e.facts w j).min)
  | .bound w v j lt =>
    if lt then decide ((e.facts w 0).max < (e.facts v j).min)
    else decide ((e.facts w 0).max ≤ (e.facts v j).min)
  | .boundedOnes w v =>
    (e.facts v 1).one == BitVec.allOnes v && decide ((e.facts v 1).max < w)
  | .lowBits w k o => bottom (if o then (e.facts w 1).one else (e.facts w 0).zero) k
  | .shiftAtLeast w k => decide (k ≤ (e.facts w 1).min)
  | .active w v i => top (e.facts w i).zero (w - (e.facts v 1).min)
  | .signZero w => (e.facts w 0).zero.msb
  | .leadingZeros w v => top (e.facts w 0).zero (e.facts v 1).max
  | .ult w i j => decide ((e.facts w i).max < (e.facts w j).min)
  | .ashrMask w v =>
    top (e.facts w 2).zero (e.facts v 1).max &&
    bottom (e.facts w 2).one (w - (e.facts v 1).min)
  | .shlMask w => bottom (e.facts w 1).one (w - (e.facts w 2).min)
  | .doubleShift w =>
    bottom (e.facts w 2).one (e.facts w 1).max &&
    bottom (e.facts w 1).zero (w - (e.facts w 2).min)
  | .absRange w =>
    top (e.facts w 1).zero (e.facts w 0).max &&
    decide ((e.facts w 0).max ≤ (e.facts w 1).min)
  | .always => true
  | .both w => e.read w 0 != .poison && e.read w 1 != .poison
  | .ones w i => (e.facts w i).one == BitVec.allOnes w
  | .low w small =>
    let mask := (BitVec.allOnes small).setWidth w
    (e.facts w 1).one == mask && (e.facts w 1).zero == ~~~mask
  | .subset w =>
    (e.facts w 0).one ||| (e.facts w 2).zero == BitVec.allOnes w &&
    (e.facts w 1).zero ||| (e.facts w 2).one == BitVec.allOnes w
  | .knownBits w i z o =>
    ((e.facts w i).zero &&& z == z) && ((e.facts w i).one &&& o == o)
  | .required w i mask => (e.facts w i).zero &&& mask == mask
  | .zero w i => (e.facts w i).zero == BitVec.allOnes w
  | .masks w i j useOnes =>
    let f := e.facts w j
    (e.facts w i).zero ||| (if useOnes then f.one else f.zero) == BitVec.allOnes w
  | .defined w i => e.read w i != .poison

def Guard.json : Guard → Json
  | .fact w i f =>
    let entry := fun (op : String) (args : List Json) => toJson (toJson op :: toJson w :: toJson i :: args)
    match f with
    | .signBits n => entry "signbits" [toJson n]
    | .nonzero => entry "nonzero" []
    | .signBit b => entry "signbit" [toJson b]
    | .fpClasses m => entry "fpclasses" [toJson m]
    | .range s lo hi => entry (if s then "srange" else "urange") [toJson lo.toHex, toJson hi.toHex]
    | .intervals pairs => entry "ranges" [toJson (pairs.flatMap fun (a,b) => [a.toHex,b.toHex])]
    | .powerOfTwo => entry "powerof2" []
    | .aligned m => entry "align" [toJson m.toHex]
  | .divFits s w k i j =>
    toJson [toJson (if s then "sdivfits" else "udivfits"), toJson w, toJson i, toJson j, toJson k]
  | .fits s => toJson [toJson "fits32",toJson s]
  | .integral => toJson ["integral32"]
  | .conj l r => toJson [toJson "and",l.json,r.json]
  | .cover w i j => toJson [toJson "cover",toJson w,toJson i,toJson j]
  | .high w k i o => toJson [toJson "high",toJson w,toJson k,toJson i,toJson o]
  | .trailing w i v j o =>
    toJson [toJson "trailing",toJson w,toJson i,toJson v,toJson j,toJson o]
  | .trailComplement w i j => toJson [toJson "trailComplement",toJson w,toJson i,toJson j]
  | .bound w v j lt => toJson [toJson "bound",toJson w,toJson v,toJson j,toJson lt]
  | .boundedOnes w v => toJson [toJson "boundedOnes",toJson w,toJson v]
  | .lowBits w k o => toJson [toJson "lowBits",toJson w,toJson k,toJson o]
  | .shiftAtLeast w k => toJson [toJson "shiftAtLeast",toJson w,toJson k]
  | .active w v i => toJson [toJson "active",toJson w,toJson v,toJson i]
  | .signZero w => toJson [toJson "signZero",toJson w]
  | .leadingZeros w v => toJson [toJson "leadingZeros",toJson w,toJson v]
  | .ult w i j => toJson [toJson "ult",toJson w,toJson i,toJson j]
  | .ashrMask w v => toJson [toJson "ashrMask",toJson w,toJson v]
  | .shlMask w => toJson [toJson "shlMask",toJson w]
  | .doubleShift w => toJson [toJson "doubleShift",toJson w]
  | .absRange w => toJson [toJson "absRange",toJson w]
  | .both w => toJson [toJson "both",toJson w]
  | .ones w i => toJson [toJson "ones",toJson w,toJson i]
  | .low w k => toJson [toJson "low",toJson w,toJson k]
  | .subset w => toJson [toJson "subset",toJson w]
  | .always => toJson ["true"]
  | .knownBits w i z o =>
    toJson [toJson "knownbits", toJson w, toJson i, toJson z.toHex, toJson o.toHex]
  | .required w i mask => toJson [toJson "required", toJson w, toJson i, toJson mask.toHex]
  | .zero w i => toJson [toJson "zero", toJson w, toJson i]
  | .masks w i j o => toJson [toJson "masks", toJson w, toJson i, toJson j, toJson o]
  | .defined w i => toJson [toJson "defined", toJson w, toJson i]

structure Output where
  width : Nat
  src : Expr width
  dst : Expr width

structure Rule where
  inputs : List Nat
  guard : Guard
  outputs : List Output

def Rule.json (r : Rule) : Json :=
  let (refs, ns) := (r.outputs.mapM fun (o : Output) => do
    pure (toJson [← o.src.emit, ← o.dst.emit])).run #[]
  Json.mkObj [("inputs", toJson r.inputs), ("guard", r.guard.json), ("nodes", toJson ns),
              ("outputs", toJson refs)]

def Env.Sound (e : Env) := ∀ w i, (e.facts w i).Contains (e.read w i)

def Rule.Valid (r : Rule) := ∀ e : Env, e.Sound → r.guard.holds e →
  ∀ o ∈ r.outputs, Refines (o.src.eval e) (o.dst.eval e)

structure Checked where
  rule : Rule
  lemmaName : String
  proof : rule.Valid

end GMIR
