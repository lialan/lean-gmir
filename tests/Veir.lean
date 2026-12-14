import GMIR.Scalar
import Veir.Data.LLVM.Int.Bitblast

open GMIR
abbrev V := Veir.Data.LLVM.Int

def convert {w : Nat} : Value w → V w
  | .val x => .val x
  | .poison => .poison

theorem xorBridge {w : Nat} (a b : Value w) :
    convert (bxor a b) = (convert a).xor (convert b) := by
  cases a <;> cases b <;> rfl

theorem refinementBridge {w : Nat} (a b : Value w) :
    Refines a b ↔ (convert a).isRefinedBy (convert b) := by
  cases a <;> cases b <;> rfl

#print axioms xorBridge
#print axioms refinementBridge
#print axioms Veir.Data.LLVM.Int.isRefinedBy_iff
