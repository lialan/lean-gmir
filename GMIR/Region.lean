import GMIR.Scalar
import Lean.Data.Json

namespace GMIR
open Lean

inductive Op where
  | «and» | «or» | xor | add | sub | mul | smax | smin
  deriving Repr, DecidableEq

def Op.name : Op → String
  | .and => "G_AND" | .or => "G_OR" | .xor => "G_XOR"
  | .add => "G_ADD" | .sub => "G_SUB" | .mul => "G_MUL"
  | .smax => "G_SMAX" | .smin => "G_SMIN"

variable {w v : Nat}

def shift (fn : BitVec w → Nat → BitVec w) : Value w → Value v → Value w
  | .val x, .val y => if y.toNat < w then .val (fn x y.toNat) else .poison
  | _, _ => .poison

def Op.eval : Op → Value w → Value w → Value w
  | .and => band | .or => bor | .xor => bxor | .add => GMIR.add | .sub => GMIR.sub
  | .mul => strict (· * ·)
  | .smax => strict fun x y => if x.slt y then y else x
  | .smin => strict fun x y => if x.slt y then x else y

inductive Pred where
  | eq | ne | sgt | ugt | ult

def Pred.name : Pred → String
  | .eq => "eq" | .ne => "ne" | .sgt => "sgt" | .ugt => "ugt" | .ult => "ult"

inductive Expr : Nat → Type where
  | input (id : Nat) : Expr n
  | lit (x : BitVec n) : Expr n
  | bin (op : Op) (a b : Expr n) : Expr n
  | shl (a : Expr n) (b : Expr m) : Expr n
  | lshr (a : Expr n) (b : Expr m) : Expr n
  | ashr (a : Expr n) (b : Expr m) : Expr n
  | resize (signed : Bool) (a : Expr m) : Expr n
  | cmp (pred : Pred) (a b : Expr n) : Expr 1
  | select (c : Expr 1) (a b : Expr n) : Expr n
  | sum (a b : Expr n) : Expr n
  | carry (a b : Expr n) : Expr 1

structure Env where
  read : (w id : Nat) → Value w
  facts : (w id : Nat) → Facts w

def resizeVal (signed : Bool) : Value v → Value w
  | .poison => .poison
  | .val x => .val (if signed then x.signExtend w else x.setWidth w)

def compareVal (p : Pred) : Value w → Value w → Value 1
  | .val a, .val b => .val (BitVec.ofBool (match p with
    | .eq => a == b | .ne => a != b | .sgt => b.slt a | .ugt => b.ult a | .ult => a.ult b))
  | _, _ => .poison

def choose : Value 1 → Value w → Value w → Value w
  | .val c, x, y => if c = 1 then x else y
  | .poison, _, _ => .poison

def Expr.eval (e : Env) : {w : Nat} → Expr w → Value w
  | _, .input i => e.read _ i
  | _, .lit x => .val x
  | _, .bin op a b => op.eval (a.eval e) (b.eval e)
  | _, .shl a b => shift (· <<< ·) (a.eval e) (b.eval e)
  | _, .lshr a b => shift (· >>> ·) (a.eval e) (b.eval e)
  | _, .ashr a b => shift BitVec.sshiftRight (a.eval e) (b.eval e)
  | _, .resize s a => resizeVal s (a.eval e)
  | _, .cmp p a b => compareVal p (a.eval e) (b.eval e)
  | _, .select c a b => choose (c.eval e) (a.eval e) (b.eval e)
  | _, .sum a b => (uaddo (a.eval e) (b.eval e)).1
  | _, .carry a b => (uaddo (a.eval e) (b.eval e)).2

/-- Hash-cons only pure deterministic nodes. Source and target share retained nodes. -/
abbrev Graph := StateM (Array Json) Json

def node (op : String) (widths : List Nat) (args : List Json) (slot := 0) : Graph := do
  let n := toJson [toJson op, toJson widths, toJson args]
  let ns ← get
  let i := ns.idxOf n
  if i == ns.size then set (ns.push n)
  return toJson [toJson "n", toJson i, toJson slot]

def Expr.emit : {w : Nat} → Expr w → Graph
  | w, .input i => pure (toJson [toJson "in", toJson i, toJson w])
  | w, .lit x => pure (toJson [toJson "lit", toJson w, toJson x.toHex])
  | w, .bin op a b => do node op.name [w] [← a.emit, ← b.emit]
  | w, .shl a b => do node "G_SHL" [w] [← a.emit, ← b.emit]
  | w, .lshr a b => do node "G_LSHR" [w] [← a.emit, ← b.emit]
  | w, .ashr a b => do node "G_ASHR" [w] [← a.emit, ← b.emit]
  | w, @Expr.resize v _ s a => do
    node (if v > w then "G_TRUNC" else if s then "G_SEXT" else "G_ZEXT") [w] [← a.emit]
  | _, .cmp p a b => do node ("G_ICMP:" ++ p.name) [1] [← a.emit, ← b.emit]
  | w, .select c a b => do node "G_SELECT" [w] [← c.emit, ← a.emit, ← b.emit]
  | w, .sum a b => do node "G_UADDO" [w,1] [← a.emit, ← b.emit]
  | _, @Expr.carry v a b => do node "G_UADDO" [v,1] [← a.emit, ← b.emit] 1

inductive Guard where
  | always
  | both (w : Nat)
  | ones (w i : Nat)
  | low (w small : Nat)
  | subset (w : Nat)
  | required (w i : Nat) (mask : BitVec w)
  | zero (w i : Nat)
  | masks (w i j : Nat) (ones : Bool)
  | defined (w i : Nat)

def Guard.holds (e : Env) : Guard → Bool
  | .always => true
  | .both w => e.read w 0 != .poison && e.read w 1 != .poison
  | .ones w i => (e.facts w i).one == BitVec.allOnes w
  | .low w small =>
    let mask := (BitVec.allOnes small).setWidth w
    (e.facts w 1).one == mask && (e.facts w 1).zero == ~~~mask
  | .subset w =>
    (e.facts w 0).one ||| (e.facts w 2).zero == BitVec.allOnes w &&
    (e.facts w 1).zero ||| (e.facts w 2).one == BitVec.allOnes w
  | .required w i mask => (e.facts w i).zero &&& mask == mask
  | .zero w i => (e.facts w i).zero == BitVec.allOnes w
  | .masks w i j useOnes =>
    let f := e.facts w j
    (e.facts w i).zero ||| (if useOnes then f.one else f.zero) == BitVec.allOnes w
  | .defined w i => e.read w i != .poison

def Guard.json : Guard → Json
  | .both w => toJson [toJson "both",toJson w]
  | .ones w i => toJson [toJson "ones",toJson w,toJson i]
  | .low w k => toJson [toJson "low",toJson w,toJson k]
  | .subset w => toJson [toJson "subset",toJson w]
  | .always => toJson ["true"]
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
