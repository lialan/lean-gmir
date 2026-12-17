import GMIR.Quote

namespace GMIR.WordSym

/-- Symbolic words preserve input identities and operand order. -/
inductive NF (w : Nat) where
  | input (id : Nat)
  | lit (x : BitVec w)
  | bin (op : Op) (a b : NF w)
  deriving DecidableEq

variable {w : Nat}

def NF.eval (e : Env) : NF w → Value w
  | .input i => e.read w i
  | .lit c => .val c
  | .bin op a b => op.eval (a.eval e) (b.eval e)

-- Keep a zero mask to propagate poison from the masked expression.
def mask (x : NF w) (m : BitVec w) : NF w :=
  if Op.and.rightUnit m then x else .bin .and x (.lit m)

def mkBin (op : Op) (a b : NF w) : NF w :=
  match op, a, b with
  | _, .lit x, .lit y =>
    match op.eval (.val x) (.val y) with
    | .val c => .lit c
    | .poison => .bin op a b
  | .and, .bin .and x (.lit m), .lit n => mask x (m &&& n)
  | _, x, .lit c => if op.rightUnit c then x else .bin op a b
  | _, .lit c, y => if op.leftUnit c then y else .bin op a b
  | _, _, _ => .bin op a b

def supported : Op → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def norm? : {w : Nat} → Expr w → Option (NF w)
  | _, .input i => some (.input i)
  | _, .lit c => some (.lit c)
  | _, .bin op a b => do
    guard (supported op)
    return mkBin op (← norm? a) (← norm? b)
  | _, _ => none

def same (o : Output) : Bool :=
  match norm? o.src, norm? o.dst with
  | some a, some b => decide (a = b)
  | _, _ => false

def check (r : Rule) : Bool := r.outputs.all same

end GMIR.WordSym
