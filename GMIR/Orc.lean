import GMIR.Transfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.RISCV

-- Three generalized OR-combine stages propagate bits within each byte.
-- The helper operates on 64 bits even when the destination is 32 bits.
def stage64 (x mask : BitVec 64) (i : Nat) :=
  x ||| ((x &&& mask) <<< i) ||| ((x >>> i) &&& mask)

def gorc64 (x : BitVec 64) :=
  stage64 (stage64 (stage64 x 0x5555555555555555 1) 0x3333333333333333 2)
    0x0f0f0f0f0f0f0f0f 4

set_option maxHeartbeats 800000 in
theorem byteStage (x : BitVec 64) (i : Fin 8) :
    (gorc64 x).extractLsb' (i.val * 8) 8 =
      Transfer.gorc7 (x.extractLsb' (i.val * 8) 8) := by
  have h : ∀ j : Fin 8, (gorc64 x).extractLsb' (j.val * 8) 8 =
      Transfer.gorc7 (x.extractLsb' (j.val * 8) 8) := by
    simp only [Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Nat.reduceAdd,
      Nat.reduceMul, Fin.forall_fin_zero, and_true]
    repeat' apply And.intro
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [gorc64, stage64, Transfer.gorc7, Transfer.stage]
  exact h i

def byteAt (x : BitVec 64) (i : Fin 8) := x.extractLsb' (i.val * 8) 8

theorem byteNot (x : BitVec 64) (i : Fin 8) : byteAt (~~~x) i = ~~~byteAt x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [byteAt, hj, show i.val * 8 + j < 64 by omega]

/-- Sound input masks for a byte imply sound output masks for that byte. -/
theorem orcKnown64 (z o x : BitVec 64) (i : Fin 8)
    (h : (Facts.mk (byteAt z i) (byteAt o i)).Contains (.val (byteAt x i))) :
    (Facts.mk (byteAt (~~~gorc64 (~~~z)) i) (byteAt (gorc64 o) i)).Contains
       (.val (Transfer.orcByte (byteAt x i))) := by
  have stage : ∀ a, byteAt (gorc64 a) i = Transfer.gorc7 (byteAt a i) :=
    fun a => byteStage a i
  rw [byteNot, stage, byteNot, stage]
  exact Transfer.orcKnown (Facts.mk (byteAt z i) (byteAt o i)) (byteAt x i) h

def lane32 (x : BitVec 32) (i : Fin 4) := x.extractLsb' (i.val * 8) 8

theorem narrowByte (x : BitVec 64) (i : Fin 4) :
    lane32 (x.setWidth 32) i = byteAt x ⟨i.val, by omega⟩ := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [lane32, byteAt, hj, show i.val * 8 + j < 32 by omega,
    show i.val * 8 + j < 64 by omega]

theorem extendByte (x : BitVec 32) (i : Fin 4) :
    byteAt (x.setWidth 64) ⟨i.val, by omega⟩ = lane32 x i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [lane32, byteAt, hj, show i.val * 8 + j < 32 by omega,
    show i.val * 8 + j < 64 by omega]

/-- RV32 zero-extends both masks before the helper and truncates the results. -/
theorem orcKnown32 (z o x : BitVec 32) (i : Fin 4)
    (h : (Facts.mk (lane32 z i) (lane32 o i)).Contains (.val (lane32 x i))) :
    (Facts.mk (lane32 ((~~~gorc64 (~~~(z.setWidth 64))).setWidth 32) i)
      (lane32 ((gorc64 (o.setWidth 64)).setWidth 32) i)).Contains
       (.val (Transfer.orcByte (lane32 x i))) := by
  have input : (Facts.mk (byteAt (z.setWidth 64) ⟨i.val, by omega⟩)
      (byteAt (o.setWidth 64) ⟨i.val, by omega⟩)).Contains
      (.val (byteAt (x.setWidth 64) ⟨i.val, by omega⟩)) := by
    rw [extendByte z i, extendByte o i, extendByte x i]
    exact h
  rw [narrowByte, narrowByte, ← extendByte x i]
  exact orcKnown64 (z.setWidth 64) (o.setWidth 64) (x.setWidth 64) ⟨i.val, by omega⟩ input

/-- Widening the operand cannot affect any complete low byte, even on poison. -/
theorem orcTrunc (x : Value 64) :
    orcVal (resizeVal false x : Value 32) = resizeVal false (orcVal x) := by
  cases x with
  | poison => rfl
  | val v =>
    change Value.val (orcWord (v.setWidth 32)) = Value.val ((orcWord v).setWidth 32)
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Transfer.orcBit _ i hi, BitVec.getLsbD_setWidth, Transfer.orcBit _ i (by omega),
      decide_eq_true hi, Bool.true_and]
    have h : (v.setWidth 32).extractLsb' (i / 8 * 8) 8 = v.extractLsb' (i / 8 * 8) 8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [hj, show i / 8 * 8 + j < 32 by omega]
    rw [h]

open Lean in
run_cmd do
  for lemmaName in [``orcKnown32, ``orcKnown64, ``orcTrunc] do
    for ax in ← collectAxioms lemmaName do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax}"

end GMIR.RISCV
