import GMIR.WordSymSound
import GMIR.MaskFolds

namespace GMIR.WordSym

variable {w : Nat}

/-- Select an atom from either side of a conjunction. -/
def findFact? (f : Guard → Option α) : Guard → Option α
  | .conj a b => findFact? f a <|> findFact? f b
  | g => f g

def definedAt (w i : Nat) : Guard → Option Unit
  | .defined v j => if w = v ∧ i = j then some () else none
  | _ => none

def disjointAt (w i j : Nat) : Guard → Option Unit
  | .masks v k l false => if w = v ∧ i = k ∧ j = l then some () else none
  | _ => none

def maskedAt (i : Nat) (m : BitVec w) : Guard → Option (BitVec w)
  | .knownBits v j z o =>
    if h : v = w then
      if i = j ∧ m &&& ((z ||| o).cast h) = m then some (m &&& o.cast h) else none
    else none
  | _ => none

-- Inspect the original operands so input facts never describe intermediate nodes.
def guardedBin (g : Guard) (op : Op) (a b : Expr w) (x y : NF w) : NF w :=
  let fallback := mkBin op x y
  match op, a, b with
  | .add, .input i, .input j =>
    if findFact? (disjointAt w i j) g = some () then .bin .or (.input i) (.input j)
    else fallback
  | .xor, .input i, .input j =>
    if i = j ∧ findFact? (definedAt w i) g = some () then .lit 0 else fallback
  | .and, .input i, .lit m | .and, .lit m, .input i =>
    match findFact? (maskedAt i m) g with
    | some c => if findFact? (definedAt w i) g = some () then .lit c else fallback
    | none => fallback
  | _, _, _ => fallback

def guardNorm? (g : Guard) : {w : Nat} → Expr w → Option (NF w)
  | _, .input i => some (.input i)
  | _, .lit c => some (.lit c)
  | _, .bin op a b => do
    guard (supported op)
    return guardedBin g op a b (← guardNorm? g a) (← guardNorm? g b)
  | _, _ => none

def guardOutput (g : Guard) (o : Output) : Bool :=
  match guardNorm? g o.src, guardNorm? g o.dst with
  | some a, some b => decide (a = b)
  | _, _ => false

def checkGuard (r : Rule) : Bool := r.outputs.all (guardOutput r.guard)

end GMIR.WordSym
