import GMIR.WordSymSound

namespace GMIR.WordSym

variable {w : Nat}

/-- Only the source may discard a poison dependency. -/
def reduceBin (op : Op) (a b : NF w) : NF w :=
  if op = .xor ∧ a = b then .lit 0
  else if (op = .and ∨ op = .mul) ∧ (a = .lit 0 ∨ b = .lit 0) then .lit 0
  else mkBin op a b

def reduceSrc : NF w → NF w
  | .bin op a b => reduceBin op (reduceSrc a) (reduceSrc b)
  | x => x

def refinesOutput (o : Output) : Bool :=
  match norm? o.src, norm? o.dst with
  | some a, some b => decide (a = b) || decide (reduceSrc a = b)
  | _, _ => false

def checkRefine (r : Rule) : Bool := r.outputs.all refinesOutput

end GMIR.WordSym
