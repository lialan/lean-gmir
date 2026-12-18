import GMIR.MaskFolds

namespace GMIR
open Expr
variable {w : Nat}

theorem covered {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : f.one ||| g.one = BitVec.allOnes w) : x ||| y = BitVec.allOnes w := by
  wordEq

def coverFolds (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let ab := bin .and a b
  let s := bin .and (bin .xor a b) (bin .xor a c)
  [⟨single [w,w] .always (bin .add ab (bin .or a b)) (bin .add a b), "andOrSum", by wordRule w 2⟩,
   ⟨single [w,w,w] (.cover w 1 2) (bin .or ab c) (bin .or a c), "coverOr", by wordRule w 3⟩,
   ⟨single [w,w,w] (.masks w 0 1 true) s (bin .and (bin .sub b a) c), "subsetDifference", by wordRule w 3⟩,
   ⟨single [w,w,w] (.masks w 2 1 true) (bin .xor ab (bin .and a c))
      (bin .and (bin .sub b c) a), "maskedDifference", by wordRule w 3⟩,
   ⟨single [w,w,w] (.conj (.masks w 2 1 true) (.masks w 0 2 true))
      (bin .and (bin .xor a b) c) (bin .sub c a), "nestedDifference", by wordRule w 3⟩] ++
  ([true,false].map fun useOnes =>
    let g := fun i => if useOnes then Guard.cover w i 2 else Guard.masks w i 2 true
    ⟨single [w,w,w] (.conj (g 0) (g 1)) s (bin .and (bin .sub (lit (BitVec.allOnes w)) a) b),
      "coveredDifference", by cases useOnes <;> wordRule w 3⟩)

end GMIR
