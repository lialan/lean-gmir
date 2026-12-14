import GMIR.Catalog

namespace GMIR

def countRules (w : Nat) : List Checked :=
  let a : Expr w := .input 0
  let count (op : Count) : Expr w := .count op a
  [⟨single [w] .always (count .leadingNZ) (count .leading), "dropLeadingZeroPoison", by
      apply singleProof
      exact fun e _ _ => (Count.dropZeroPoison (v := w) (e.read w 0)).1⟩,
   ⟨single [w] .always (count .trailingNZ) (count .trailing), "dropTrailingZeroPoison", by
      apply singleProof
      exact fun e _ _ => (Count.dropZeroPoison (v := w) (e.read w 0)).2⟩]

end GMIR
