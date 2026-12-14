import GMIR.Integer

namespace GMIR
open Expr

theorem oneBit (a : BitVec 1) : a = 0 ∨ a = 1 := by
  have h : ∀ b : BitVec 1, b = 0 ∨ b = 1 := by decide
  exact h a

theorem shiftOne {w : Nat} (x : BitVec w) : x <<< 1 = x + x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have h : BitVec.twoPow w 1 = 2#w := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.twoPow, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h,BitVec.mul_two]

def products (w : Nat) (hw : 1 < w) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let one : Expr w := lit 1
  let aa := bin .mul a a
  let ab := bin .mul a b
  let p := bin .mul b (bin .add one a)
  let q := bin .mul (bin .sub a b) (bin .add a b)
  [⟨⟨[w,w], .both w, [⟨w,p,bin .add b ab⟩,
       ⟨w,bin .sub p (shl b one),bin .sub ab b⟩]⟩, "mulIncrement", by
      intro e _ _ o ho
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl <;>
        simp only [Expr.eval,one,a,b,ab,p] <;>
        cases e.read w 0 <;> cases e.read w 1 <;>
        simp [Op.eval,add,sub,strict,Refines,shift,BitVec.toNat_one (by omega : 0 < w),hw,shiftOne] <;>
        grind⟩,
   ⟨⟨[w,w], .both w, [⟨w,aa,aa⟩, ⟨w,q,bin .sub aa (bin .mul b b)⟩]⟩,
     "differenceOfSquares", by
      intro e _ _ o ho
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl
      · apply selfRefines
      simp only [a,b,q,aa,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;>
        simp [Op.eval,add,sub,strict,Refines] <;> grind⟩]

def booleanRules (w : Nat) (hw : 1 < w) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr 1 := input 2
  let t : Expr 1 := resize false a
  let one : Expr 1 := lit 1
  let cond : Expr 1 := input 0
  let x : Expr 1 := input 1
  let inv := lshr (lit 1 : Expr w) cond
  let ones : Expr w := lit (BitVec.allOnes w)
  have flip (v : Value 1) :
      Refines (resizeVal false (bxor v (.val 1)) : Value w)
        (shift (· >>> ·) (.val 1) v) := by
    cases v with
    | poison => trivial
    | val n =>
      rcases oneBit n with rfl | rfl <;>
        simp [Refines,resizeVal,bxor,strict,shift,hw,show 0 < w by omega] <;>
        apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_one (by omega : 0 < w)] <;> omega
  [⟨single [w] .always (bin .xor one (bin .xor one t)) t, "invertTwice", by
      apply singleProof
      intro e _ _
      simp only [t,one,a,Expr.eval]
      cases e.read w 0 <;> simp [Op.eval,bxor,strict,resizeVal,Refines,← BitVec.xor_assoc]⟩,
   ⟨single [1] .always (resize false (bin .xor cond one)) inv, "invertBit", by
      apply singleProof
      exact fun e _ _ => flip (e.read 1 0)⟩,
   ⟨single [1,1] (.ones 1 1) (resize false (bin .xor cond x)) inv, "invertKnown", by
      apply singleProof
      intro e he hg
      have hx := he 1 1
      simp only [cond,x,inv,Expr.eval,Op.eval]
      cases h : e.read 1 1 with
      | poison => cases e.read 1 0 <;> trivial
      | val n =>
        rw [h] at hx
        rw [allOne hx (eq_of_beq hg)]
        exact flip _⟩,
   ⟨single [1,w] .always (select cond (bin .add b (lit 1)) b) (bin .add b (resize false cond)),
      "conditionalIncrement", by
      apply singleProof
      intro e _ _
      simp only [b,cond,Expr.eval]
      cases e.read 1 0 with
      | poison => trivial
      | val n =>
        rcases oneBit n with rfl | rfl <;> cases e.read w 1 <;>
          simp [choose,resizeVal,Op.eval,add,strict,Refines]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth_of_le (by omega),BitVec.toNat_one (by omega),BitVec.toNat_one (by decide)]⟩,
   ⟨single [w,w] .always (bin .sub (bin .add a ones) b) (bin .add a (bin .sub ones b)),
      "associateSub", by
      apply singleProof
      intro e _ _
      simp only [a,b,ones,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> simp [Op.eval,add,sub,strict,Refines] <;> grind⟩,
   ⟨single [w,w,1] .always (bin .and c (cmp .ult a b)) (bin .and c (cmp .ugt b a)),
      "reverseUlt", by
      apply singleProof
      intro e _ _
      simp only [a,b,c,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> apply selfRefines⟩]

def jointWidths (w : Nat) (hw : 1 < w) := products w hw ++ booleanRules w hw

def tuples := jointWidths 8 (by decide) ++ jointWidths 16 (by decide) ++
  jointWidths 32 (by decide) ++ jointWidths 64 (by decide)

end GMIR
