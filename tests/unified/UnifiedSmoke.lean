import GMIR
import RjArith
import RjIsa
import LeanNanoLlvm
import RjLLVM
#check GMIR.WordSym.check_sound
#check GMIR.WordSym.checkRefine_sound
#check GMIR.WordSym.checkGuard_sound
#check RjLLVM.Strict.ModelVersion.current

namespace UnifiedSmoke

section
open GMIR WordSym

-- Single-output cases from tests/WordSym.lean.
private def x : Expr 8 := .input 0
private def xx := Expr.bin .xor x x

theorem addZero : (single [8] .always (.bin .add x (.lit 0)) x).Valid :=
  check_sound _ (by decide)

theorem dropPoison : (single [8] .always xx (.lit 0)).Valid :=
  checkRefine_sound _ (by decide)

theorem reverseFails : ¬(single [8] .always (.lit 0) xx).Valid :=
  Assignment.empty.refute _ 0 (by decide) (by decide) (by decide)

theorem reverseDefined : (single [8] (.defined 8 0) (.lit 0) xx).Valid :=
  checkGuard_sound _ (by decide)
end

open RjArith.Int in
theorem saturate (a b : BitVec 32) :
    addSat a b = BitVec.ofInt 32 (clampInt (a.toInt + b.toInt) (-2147483648) 2147483647) :=
  addSat_eq_clampInt a b

-- Compiler-dependent control. The axiom gate keeps this separate.
theorem bitop (a b c : BitVec 32) :
    RjArith.Int.truthTable a b c 0x96 = a ^^^ b ^^^ c :=
  RjArith.Int.truthTable_xor3 a b c

-- Full-EXEC Wave64 routing via RjArith.Lane.
theorem permlane (i : Fin 64) :
    RjIsa.Machine.Routing.permlane64Source i = i.val ^^^ 32 :=
  RjIsa.Machine.Routing.swapRows i

section
-- Width-generic refinement from lean-nano-llvm's README.
open LeanNanoLlvm LeanNanoLlvm.Refinement
open scoped LeanNanoLlvm.AST.Syntax

theorem add_zero_generic (w : Nat) :
  [llvm-definition|
    define i$(w) @f(i$(w) %x) {
    entry:
      %r = add i$(w) %x, 0
      ret i$(w) %r
    }
  ] ⊒ [llvm-definition|
    define i$(w) @f(i$(w) %x) {
    entry:
      ret i$(w) %x
    }
  ] := by
  llvm_refine
end

section
open RjLLVM.Strict RjLLVM.Strict.AsmExamples RjLLVM.Gen.Source.Examples

-- Whole assembly claim, with the original source, profile and contract.
theorem fill : StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl, fill_i32_top⟩
    FillI32.code "fill_i32" FillI32.contract .checkedSync ModelVersion.current :=
  FillI32.sync
end

#print axioms addZero
#print axioms dropPoison
#print axioms reverseFails
#print axioms reverseDefined
#print axioms saturate
#print axioms bitop
#print axioms permlane
#print axioms add_zero_generic
#print axioms fill

end UnifiedSmoke
