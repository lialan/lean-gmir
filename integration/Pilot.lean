import GMIR
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.Pilot

variable {w : Nat}

def mask (b c : Value w) (k : BitVec w) :=
  band (shift (· <<< ·) b (.val k)) (shift (· >>> ·) c (.val k))

/-- The two shifts have disjoint support. No value-tracking assumption is needed. -/
theorem maskFacts (b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    (Facts.mk (BitVec.allOnes w) 0).Contains (mask b c k) := by
  cases b <;> cases c <;> simp [mask, band, strict, shift, Facts.Contains]
  rename_i x y
  by_cases valid : k.toNat < w
  · have disjoint : (x <<< k.toNat) &&& (y >>> k.toNat) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases small : i < k.toNat
      · simp [BitVec.getLsbD_shiftLeft, small]
      · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge y (k.toNat+i) (by omega)]
    simp [valid, disjoint]
  · simp [valid]

theorem wide (a b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    Refines (bxor a (mask b c k)) a ∧ Refines (bxor (mask b c k) a) a :=
  xorZero a _ _ (maskFacts b c k h) rfl

/-- One fill witnesses the sole observable COPY in either commutation. -/
theorem narrow (a : Value 32) (b c : Value w) (k : BitVec w) (h : w ≤ 2 * k.toNat) :
    ∃ fill : BitVec 32,
      Refines (anyext (bxor (resizeVal false a) (mask b c k)) fill) a ∧
      Refines (anyext (bxor (mask b c k) (resizeVal false a)) fill) a := by
  have both := wide (resizeVal false a) b c k h
  cases a with
  | poison => exact ⟨0, by cases mask b c k <;> constructor <;> trivial⟩
  | val x =>
    obtain ⟨fill,hfill⟩ := extendTruncated w x
    refine ⟨fill, ?_⟩
    have extend (y : Value w) (hy : Refines y (resizeVal false (.val x))) :
        Refines (anyext y fill) (.val x) := by
      cases y with
      | poison => trivial
      | val y =>
        change y = x.setWidth w at hy
        rw [hy, hfill]
        rfl
    exact ⟨extend _ both.1, extend _ both.2⟩

open Lean in
run_cmd do
  for name in [``wide, ``narrow] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end GMIR.Pilot
