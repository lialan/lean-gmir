import GMIR.Bounds

namespace GMIR
open Expr
variable {w v : Nat}

theorem clearSign {x : BitVec w} {f : Facts w} (hx : f.Contains (.val x))
    (h : f.zero.msb) : x.msb = false := by
  rw [BitVec.msb_eq_getLsbD_last] at h ⊢
  exact bitZero hx h

theorem sameRightShift (x : Value w) (y : Value v) (f : Facts w) (g : Facts v)
    (hx : f.Contains x) (hy : g.Contains y)
    (h : f.zero.msb ∨ top f.zero g.max) :
    shift (· >>> ·) x y = shift BitVec.sshiftRight x y := by
  cases x with
  | poison => rfl
  | val a =>
    cases y with
    | poison => rfl
    | val b =>
      simp only [shift]
      split
      · by_cases hb : b.toNat = 0
        · simp [hb]
        have hm : f.zero.msb := by
          rcases h with h | h
          · exact h
          have := upper hy
          rw [BitVec.msb_eq_getLsbD_last]
          exact topBit h (by omega) (by omega)
        rw [BitVec.sshiftRight_eq_of_msb_false (clearSign hx hm)]
      · rfl

def shiftFolds (w v : Nat) : List Checked :=
  let x : Expr w := input 0
  let y : Expr v := input 1
  [⟨single [w,v] (.signZero w) (lshr x y) (ashr x y), "logicalToArithmetic", by
      apply singleProof
      intro e he hg
      simp only [x,y,Expr.eval]
      rw [sameRightShift _ _ _ _ (he w 0) (he v 1) (.inl hg)]
      apply selfRefines⟩,
   ⟨single [w,v] (.signZero w) (ashr x y) (lshr x y), "arithmeticToLogical", by
      apply singleProof
      intro e he hg
      simp only [x,y,Expr.eval]
      rw [sameRightShift _ _ _ _ (he w 0) (he v 1) (.inl hg)]
      apply selfRefines⟩,
   ⟨single [w,v] (.leadingZeros w v) (lshr x y) (ashr x y), "shiftKnownZeros", by
      apply singleProof
      intro e he hg
      simp only [x,y,Expr.eval]
      rw [sameRightShift _ _ _ _ (he w 0) (he v 1) (.inr hg)]
      apply selfRefines⟩]

theorem truncSub (x y : BitVec w) (h : v ≤ w) :
    x.setWidth v - y.setWidth v = (x - y).setWidth v := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.setWidth_add _ _ h,BitVec.sub_add_cancel]

def truncFolds (v w : Nat) (h : v < w) : List Checked :=
  let a : Expr w := input 0
  let b : Expr w := input 1
  let c : Expr w := input 2
  let x : Expr v := resize false a
  let y : Expr v := resize false b
  let z : Expr v := resize false c
  let p : Expr v := input 0
  let q := bin .mul a b
  [⟨single [w,w] .always (bin .add x y) (resize false (bin .add a b)), "truncateSum", by
      apply singleProof
      intro e _ _
      simp only [x,y,a,b,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;>
        simp [Op.eval,resizeVal,Refines,add,strict,BitVec.setWidth_add _ _ (Nat.le_of_lt h)]⟩,
   ⟨single [w,w] .always (bin .sub x y) (resize false (bin .sub a b)), "truncateDifference", by
      apply singleProof
      intro e _ _
      simp only [x,y,a,b,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;>
        simp [Op.eval,resizeVal,Refines,sub,strict,truncSub _ _ (Nat.le_of_lt h)]⟩,
   ⟨single [w,w] .always (bin .mul x y) (resize false q), "truncateProduct", by
      apply singleProof
      intro e _ _
      simp only [x,y,a,b,q,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;>
        simp [Op.eval,resizeVal,Refines,strict,BitVec.setWidth_mul _ _ (Nat.le_of_lt h)]⟩,
   ⟨single [w,w,w] .always (bin .add (bin .mul x y) z) (resize false (bin .add q c)),
      "truncateMulAdd", by
      apply singleProof
      intro e _ _
      simp only [x,y,z,a,b,c,q,Expr.eval]
      cases e.read w 0 <;> cases e.read w 1 <;> cases e.read w 2 <;>
        simp [Op.eval,resizeVal,Refines,add,strict,BitVec.setWidth_add _ _ (Nat.le_of_lt h),
              BitVec.setWidth_mul _ _ (Nat.le_of_lt h)]⟩,
   ⟨single [w] .always (resize false x : Expr w)
      (bin .and (resize false (lit (BitVec.allOnes v))) a), "truncateMask", by
      apply singleProof
      intro e _ _
      simp only [x,a,Expr.eval]
      cases e.read w 0 <;> simp [Op.eval,resizeVal,Refines,band,strict]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]⟩,
   ⟨single [v] (.signZero v) (resize true p : Expr w) (resize false p), "sextNonnegative", by
      apply singleProof
      intro e he hg
      have hp := he v 0
      simp only [p,Expr.eval]
      cases h' : e.read v 0 <;> simp [resizeVal,Refines]
      rw [h'] at hp
      exact BitVec.signExtend_eq_setWidth_of_msb_false (clearSign hp hg)⟩,
   ⟨single [v] (.signZero v) (resize false p : Expr w) (resize true p), "zextNonnegative", by
      apply singleProof
      intro e he hg
      have hp := he v 0
      simp only [p,Expr.eval]
      cases h' : e.read v 0 <;> simp [resizeVal,Refines]
      rw [h'] at hp
      exact (BitVec.signExtend_eq_setWidth_of_msb_false (clearSign hp hg)).symm⟩,
   ⟨single [v] (.zero v 0) (resize false p : Expr w) (lit 0), "extendZero", by
      apply singleProof
      intro e he hg
      have hp := he v 0
      simp only [p,Expr.eval]
      cases h' : e.read v 0 <;> simp [resizeVal,Refines]
      rw [h'] at hp
      rw [maskZero _ _ hp (eq_of_beq hg)]
      simp⟩]

def extended : List Checked :=
  ([(8,8),(16,16),(32,32),(64,64),(11,16),(8,11),(8,16),(8,32),(8,64),(11,32),
    (11,64),(16,32),(13,16),(64,32),(16,8),(32,8),(64,8),(32,16),(64,16)].flatMap
    fun (w,v) => shiftFolds w v) ++
  ([(1,8),(1,16),(1,32),(1,64),(8,16),(8,32),(8,64),(16,32),(16,64),(32,64),
    (24,32),(26,32),(63,64)].flatMap fun (v,w) =>
    if h : v < w then truncFolds v w h else [])

end GMIR
