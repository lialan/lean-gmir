import GMIR.Region
import GMIR.Logic
import GMIR.Joint

namespace GMIR
open Expr
variable {w : Nat}

theorem cancelAdd (x y z : Value w) :
    Refines (sub (add x y) (add x z)) (sub y z) := by
  cases x <;> cases y <;> cases z <;> simp [Refines, add, sub, strict]
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.add_assoc, BitVec.add_comm (_ - _), BitVec.add_assoc, BitVec.sub_add_cancel]

theorem disjointAdd (a b : Value w) (f g : Facts w)
    (ha : f.Contains a) (hb : g.Contains b)
    (hg : f.zero ||| g.zero = BitVec.allOnes w) :
    Refines (bor (add a b) a) (bxor a b) := by
  cases a <;> cases b <;> simp [Refines, add, bor, bxor, strict]
  rw [BitVec.add_eq_or_of_and_eq_zero]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm := congrArg (·.getLsbD i) hg
    have hx := congrArg (fun x : BitVec w => x.getLsbD i) ha.2.1
    have hy := congrArg (fun x : BitVec w => x.getLsbD i) hb.2.1
    simp [hi] at hm hx hy ⊢
    grind

def single (inputs : List Nat) (g : Guard) (src dst : Expr w) : Rule :=
  ⟨inputs, g, [⟨w, src, dst⟩]⟩

theorem singleProof (inputs : List Nat) (g : Guard) (src dst : Expr w)
    (h : ∀ e : Env, e.Sound → g.holds e → Refines (src.eval e) (dst.eval e)) :
    (single inputs g src dst).Valid := by
  intro e he hg o ho
  obtain rfl := List.mem_singleton.mp ho
  exact h e he hg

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
  [⟨single two (.zero w 1) ab a, "xorZero.left", by
      apply singleProof
      intro e he hg
      exact (xorZero (e.read w 0) _ _ (he w 1) (eq_of_beq hg)).1⟩,
   ⟨single two (.zero w 1) (bin .xor b a) a, "xorZero.right", by
      apply singleProof
      intro e he hg
      exact (xorZero (e.read w 0) _ _ (he w 1) (eq_of_beq hg)).2⟩,
   ⟨single two .always (bin .xor ab a) b, "xorCancel", by
      apply singleProof
      exact fun e _ _ => xorCancel (e.read w 0) (e.read w 1)⟩,
   ⟨single two .always (bin .or ab a) (bin .or a b), "orXor", by
      apply singleProof
      exact fun e _ _ => orXor (e.read w 0) (e.read w 1)⟩,
   ⟨single three .always (bin .or (bin .and p c) a) a, "absorb", by
      apply singleProof
      exact fun e _ _ => absorb (e.read w 0) (e.read w 1) (e.read w 2)⟩,
   ⟨single three .always (bin .or p q) (bin .and (bin .or b c) a), "orDist", by
      apply singleProof
      exact fun e _ _ => orDist (e.read w 0) (e.read w 1) (e.read w 2)⟩,
   ⟨single three .always (bin .xor p q) (bin .and (bin .xor b c) a), "xorDist", by
      apply singleProof
      exact fun e _ _ => xorDist (e.read w 0) (e.read w 1) (e.read w 2)⟩,
   ⟨single three (.masks w 0 1 true) (bin .and ab ac) (bin .and ab c), "maskedAnd", by
      apply singleProof
      intro e he hg
      exact maskedAnd _ _ (e.read w 2) _ _ (he w 0) (he w 1) (eq_of_beq hg)⟩,
   ⟨single three .always (bin .sub (bin .add a b) (bin .add a c)) (bin .sub b c),
      "cancelAdd", by
      apply singleProof
      exact fun e _ _ => cancelAdd (e.read w 0) (e.read w 1) (e.read w 2)⟩,
   ⟨single two (.masks w 0 1 false) (bin .or (bin .add a b) a) ab, "disjointAdd", by
      apply singleProof
      intro e he hg
      exact disjointAdd _ _ _ _ (he w 0) (he w 1) (eq_of_beq hg)⟩]

def joint : Checked :=
  let x : Expr 64 := input 0
  let m := bin .and (.lit 15) x
  ⟨⟨[64], .defined 64 0, [⟨64,m,m⟩, ⟨64,bin .sub x m,bin .xor x m⟩]⟩, "andSub", by
    intro e _ hg o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    change (e.read 64 0 != .poison) = true at hg
    cases hx : e.read 64 0 with
    | poison => simp [hx] at hg
    | val a =>
      rcases ho with rfl | rfl <;> simp only [m,x,Expr.eval,hx]
      · exact (andSub a).1
      · exact (andSub a).2⟩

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
