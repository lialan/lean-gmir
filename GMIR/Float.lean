import GMIR.Integer

namespace GMIR
open Expr

theorem convertExtended {v w f : Nat} (h : v ≤ w) (s : Bool) (x : Value v) :
    (convert s (resizeVal s x : Value w) : Value f) = convert s x := by
  cases x <;> cases s <;>
    simp only [resizeVal,convert,Bool.false_eq_true,ite_false,ite_true,
               BitVec.toInt_signExtend_of_le h,BitVec.toNat_setWidth_of_le h]

theorem convertZeroExtended {v w f : Nat} (h : v < w) (x : Value v) :
    (convert true (resizeVal false x : Value w) : Value f) = convert false x := by
  cases x with
  | poison => rfl
  | val a =>
    have hm : (a.setWidth w).msb = false := by
      simp [BitVec.msb_setWidth, BitVec.getLsbD_of_ge a _ (show v ≤ w - 1 by omega)]
    simp only [resizeVal, convert, Bool.false_eq_true, ite_false, ite_true,
      BitVec.toInt_eq_toNat_of_msb hm, BitVec.toNat_setWidth_of_le (Nat.le_of_lt h)]

def intToFloat (v w : Nat) (h : v < w) (signed : Bool) : Checked :=
  let x : Expr v := input 0
  let y : Expr w := resize signed x
  ⟨single [v] .always (toFP signed y : Expr w) (toFP signed x), "convertExtended", by
    apply singleProof
    intro e _ _
    simp only [Expr.eval,x,y,convertExtended (Nat.le_of_lt h)]
    cases (convert signed (e.read v 0) : Value w) <;> trivial⟩

def conversions := [true,false].flatMap fun s =>
  [intToFloat 8 16 (by decide) s, intToFloat 8 32 (by decide) s,
   intToFloat 8 64 (by decide) s, intToFloat 16 32 (by decide) s,
   intToFloat 16 64 (by decide) s, intToFloat 32 64 (by decide) s]

end GMIR
