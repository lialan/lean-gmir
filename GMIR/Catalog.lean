import GMIR.Region
import GMIR.Logic

namespace GMIR
open Expr
variable {w : Nat}

theorem cancelAdd (x y z : Value w) :
    Refines (sub (add x y) (add x z)) (sub y z) := by
  cases x <;> cases y <;> cases z <;> wordRefine

theorem disjointAdd (a b : Value w) (f g : Facts w)
    (ha : f.Contains a) (hb : g.Contains b)
    (hg : f.zero ||| g.zero = BitVec.allOnes w) :
    Refines (bor (add a b) a) (bxor a b) := by
  cases a <;> cases b <;> wordRefine

def single (inputs : List Nat) (g : Guard) (src dst : Expr w) : Rule :=
  ⟨inputs, g, [⟨w, src, dst⟩]⟩

theorem singleProof (inputs : List Nat) (g : Guard) (src dst : Expr w)
    (h : ∀ e : Env, e.Sound → g.holds e → Refines (src.eval e) (dst.eval e)) :
    (single inputs g src dst).Valid := by
  intro e he hg o ho
  obtain rfl := List.mem_singleton.mp ho
  exact h e he hg

/-- Split a scalar rule by output and poison cases for its n same-width inputs.
    Each branch retains the soundness of the corresponding KnownBits facts. -/
macro "wordInputs " w:term:max n:num : tactic => do
  let mut split ← `(tactic| wordEval)
  for i in (List.range n.getNat).reverse do
    let j := Lean.quote i
    split ← `(tactic| (have hf := he $w $j; cases h : e.read $w $j <;> $split))
  `(tactic| (
    intro e he hg
    simp +zetaDelta only [single, Guard.holds, Bool.false_eq_true, ite_false, ite_true,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      Expr.eval, Op.eval] at hg ⊢
    repeat' apply And.intro
    all_goals ($split:tactic)))

macro "wordRule " w:term:max n:num : tactic =>
  `(tactic| (wordInputs $w $n <;> wordEq))

def logic (w : Nat) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let ab := bin .xor a b
  let ac := bin .xor a c
  let p := bin .and a b
  let q := bin .and a c
  let two := [w,w]
  let three := [w,w,w]
  [⟨single two (.zero w 1) ab a, "xorZero.left", by wordRule w 2⟩,
   ⟨single two (.zero w 1) (bin .xor b a) a, "xorZero.right", by wordRule w 2⟩,
   ⟨single two .always (bin .xor ab a) b, "xorCancel", by wordRule w 2⟩,
   ⟨single two .always (bin .or ab a) (bin .or a b), "orXor", by wordRule w 2⟩,
   ⟨single three .always (bin .or (bin .and p c) a) a, "absorb", by wordRule w 3⟩,
   ⟨single three .always (bin .or p q) (bin .and (bin .or b c) a), "orDist", by wordRule w 3⟩,
   ⟨single three .always (bin .xor p q) (bin .and (bin .xor b c) a), "xorDist", by wordRule w 3⟩,
   ⟨single three (.masks w 0 1 true) (bin .and ab ac) (bin .and ab c), "maskedAnd", by wordRule w 3⟩,
   ⟨single three .always (bin .sub (bin .add a b) (bin .add a c)) (bin .sub b c),
      "cancelAdd", by wordRule w 3⟩,
   ⟨single two (.masks w 0 1 false) (bin .or (bin .add a b) a) ab, "disjointAdd", by wordRule w 2⟩]

def joint : Checked :=
  let x : Expr 64 := input 0
  let m := bin .and (.lit 15) x
  ⟨⟨[64], .defined 64 0, [⟨64,m,m⟩, ⟨64,bin .sub x m,bin .xor x m⟩]⟩, "andSub", by wordRule 64 1⟩

def carryRule (w : Nat) : Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let s := bin .add a b
  ⟨⟨[w,w], .always, [⟨w,s,wrapped .uadd a b⟩, ⟨1,cmp .ult s a,overflow .uadd a b⟩]⟩, "sumAndCarry", by
    intro e _ _ o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;>
      simp only [s,a,b,Expr.eval,Op.eval] <;>
      cases e.read w 0 <;> cases e.read w 1 <;>
      first | exact (sumAndCarry _ _).1 | exact (sumAndCarry _ _).2 | trivial⟩

def catalog : List Checked :=
  [joint, carryRule 32] ++ [1,8,16,32,64].flatMap fun w =>
    (logic w).filter fun r => w != 1 || r.lemmaName == "xorCancel"

end GMIR
