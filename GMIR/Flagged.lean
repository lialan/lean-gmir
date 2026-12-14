import GMIR.Integer

namespace GMIR
open Expr

def subNSW {w : Nat} : Value w → Value w → Value w
  | .val x, .val y => if x.ssubOverflow y then .poison else .val (x - y)
  | _, _ => .poison

def shlNUW {w v : Nat} : Value w → Value v → Value w
  | .val x, .val y =>
    if y.toNat < w && (x <<< y.toNat) >>> y.toNat == x then .val (x <<< y.toNat) else .poison
  | _, _ => .poison

theorem dropNSW {w : Nat} (a b : Value w) : Refines (subNSW a b) (sub a b) := by
  cases a <;> cases b <;> simp only [subNSW,sub,strict] <;> first | trivial | split <;> trivial

theorem dropNUW {w v : Nat} (a : Value w) (b : Value v) :
    Refines (shlNUW a b) (shift (· <<< ·) a b) := by
  cases a <;> cases b <;> simp only [shlNUW,shift] <;> try trivial
  split
  · rename_i h
    rw [ite_eq_left (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)]
    trivial
  · trivial

theorem negShift (a : Value 32) :
    Refines (shift (· <<< ·) (sub (.val 0) a) (.val 2#32))
      (sub (.val 0) (shift (· <<< ·) a (.val 2#32))) := by
  cases a <;> simp [shift,sub,strict,Refines]
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,BitVec.neg_mul]

theorem orShift (a b c : Value 32) :
    Refines (bor (bor a b) (shift (· <<< ·) c (.val 24#32)))
      (bor b (bor a (shift (· <<< ·) c (.val 24#32)))) := by
  cases a <;> cases b <;> cases c <;> simp [shift,bor,strict,Refines]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or]
  grind

theorem negShiftNSW (a : Value 32) :
    Refines (shift (· <<< ·) (subNSW (.val 0) a) (.val 2#32))
      (sub (.val 0) (shift (· <<< ·) a (.val 2#32))) := by
  cases a <;> simp only [subNSW]
  · split
    · trivial
    · exact negShift (.val _)
  · trivial

theorem orShiftNUW (a b c : Value 32) :
    Refines (bor (bor a b) (shlNUW c (.val 24#32)))
      (bor b (bor a (shift (· <<< ·) c (.val 24#32)))) := by
  cases c with
  | poison => exact orShift a b .poison
  | val x =>
    simp only [shlNUW]
    split
    · exact orShift a b (.val x)
    · cases bor a b <;> trivial

def flagless : List Checked :=
  let a : Expr 32 := input 0
  let b : Expr 32 := input 1
  let c : Expr 32 := input 2
  let s := shl c (lit 24 : Expr 32)
  let n : Expr 32 := lit 2
  [⟨single [32] .always (shl (bin .sub (lit 0) a) n) (bin .sub (lit 0) (shl a n)),
     "negShift", by
      apply singleProof
      exact fun e _ _ => negShift (e.read 32 0)⟩,
   ⟨single [32,32,32] .always (bin .or (bin .or a b) s) (bin .or b (bin .or a s)),
     "orShift", by
      apply singleProof
      exact fun e _ _ => orShift (e.read 32 0) (e.read 32 1) (e.read 32 2)⟩]

end GMIR
