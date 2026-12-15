import Lean.Util.CollectAxioms
import Lean.Elab.Command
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

open Lean in
run_cmd do
  for name in [``xorBridge, ``refinementBridge, ``Veir.Data.LLVM.Int.isRefinedBy_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"
