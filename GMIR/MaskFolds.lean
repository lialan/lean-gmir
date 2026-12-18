import GMIR.Bounds

namespace GMIR
open Expr
variable {w : Nat}

theorem disjoint {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : f.zero ||| g.zero = BitVec.allOnes w) : x &&& y = 0 := by
  wordEq

theorem contained {x y : BitVec w} {f g : Facts w}
    (hx : f.Contains (.val x)) (hy : g.Contains (.val y))
    (h : g.zero ||| f.one = BitVec.allOnes w) : y &&& x = y := by
  wordEq

theorem disjointXor {x y : BitVec w} (h : x &&& y = 0) : x ^^^ y = x ||| y := by
  wordEq

def maskedPair (w : Nat) (g : Guard) (s t : Op) (name : String)
    (proof : ∀ e : Env, e.Sound → g.holds e → ∀ x y : BitVec w,
      e.read w 0 = .val x → e.read w 1 = .val y →
      s.eval (.val x) (.val y) = t.eval (.val x) (.val y)) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  ⟨single [w,w] g (bin s a b) (bin t a b), name, by
    apply singleProof
    intro e he hg
    simp only [a,b,Expr.eval]
    cases ha : e.read w 0 <;> cases hb : e.read w 1
    · rw [proof e he hg _ _ ha hb]
      apply selfRefines
    all_goals cases s <;> trivial⟩

def disjointFolds (w : Nat) : List Checked :=
  let g := Guard.masks w 0 1 false
  let p := Guard.masks w 1 0 true
  let a : Expr w := input 0
  let b : Expr w := input 1
  let ab := bin .and a b
  let u := bin .or a b
  [⟨single [w,w] g (bin .add a b) (bin .xor a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g (bin .xor a b) (bin .add a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g (bin .add a b) (bin .or a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g (bin .or a b) (bin .add a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g (bin .or a b) (bin .xor a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g (bin .xor a b) (bin .or a b), "disjointPair", by wordRule w 2⟩,
   ⟨single [w,w] g ab (lit 0), "disjointAnd", by wordRule w 2⟩,
   ⟨single [w,w] p u a, "subsetOr", by wordRule w 2⟩,
   ⟨single [w,w] (.masks w 0 1 true) ab a, "subsetAnd", by wordRule w 2⟩,
   ⟨single [w,w] .always (bin .xor ab u) (bin .xor a b), "xorAndOr", by wordRule w 2⟩,
   ⟨single [w,w] .always (bin .sub u ab) (bin .xor a b), "subAndOr", by wordRule w 2⟩]

theorem allOnesSub (x : BitVec w) : BitVec.allOnes w - x = ~~~x := by
  rw [← BitVec.neg_one_eq_allOnes,BitVec.sub_eq_add_neg,BitVec.add_comm,
      ← BitVec.sub_eq_add_neg,BitVec.not_eq_neg_add]

def moreFolds (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let n := lit (BitVec.allOnes w)
  let p := Guard.masks w 1 0 true
  let u := bin .or a b
  let ab := bin .and a b
  let x := bin .xor a b
  [⟨single [w,w] p (bin .sub a b) x, "subsetSubXor", by wordRule w 2⟩,
   ⟨single [w,w] p x (bin .sub a b), "subsetXorSub", by wordRule w 2⟩,
   ⟨single [w,w] (.ones w 1) x (bin .sub n a), "xorAllOnes", by wordRule w 2⟩,
   ⟨single [w,w] (.ones w 1) (bin .add a b) (bin .add n a), "addAllOnes", by wordRule w 2⟩,
   ⟨single [w,w] .always (bin .or ab a) a, "orAbsorb", by wordRule w 2⟩,
   ⟨single [w,w] .always (bin .and u a) a, "andAbsorb", by wordRule w 2⟩,
   ⟨single [w,w] (.masks w 0 1 false) (bin .or (bin .add a b) a) u, "orDisjointSum", by wordRule w 2⟩,
   ⟨single [w,w,w] (.masks w 1 2 false) (bin .and u c) (bin .and a c), "disjointOrAnd", by wordRule w 3⟩,
   ⟨single [w,w,w] (.masks w 2 1 true) (bin .and u c) c, "subsetOrAnd", by wordRule w 3⟩]

def booleanFolds : List Checked :=
  let a : Expr 1 := input 0
  let b : Expr 1 := input 1
  [⟨single [1,1] .always (bin .add a b) (bin .xor a b), "boolAdd", by wordRule 1 2⟩,
   ⟨single [1,1] .always (bin .xor a b) (bin .add a b), "boolXor", by wordRule 1 2⟩,
   ⟨single [1,1] .always (bin .xor a b) (bin .sub a b), "boolSub", by wordRule 1 2⟩,
   ⟨single [1,1] .always (bin .add a b) (bin .sub a b), "boolAddSub", by wordRule 1 2⟩]

def maskFolds := booleanFolds ++ [1,8,16,32,64].flatMap fun w => disjointFolds w ++ moreFolds w

end GMIR
