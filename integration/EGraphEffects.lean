import GMIR.Scalar
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph

/-- One terminating branch observes its successor or immediate UB. -/
inductive Exit (Block : Type) where
  | jump (destination : Block)
  | ub

def branch {Block : Type} (taken other : Block) : Value 1 → Exit Block
  | .poison => .ub
  | .val b => .jump (if b == 1 then taken else other)

theorem invertBranch {Block : Type} (taken other : Block) (c : Value 1) :
    branch taken other (bxor c (.val 1)) = branch other taken c := by
  cases c with
  | poison => rfl
  | val x =>
    have h : ∀ y : BitVec 1, y = 0 ∨ y = 1 := by decide +kernel
    rcases h x with rfl | rfl <;> rfl

example : branch 1 0 (bxor (.val 0) (.val 1)) ≠ branch 1 0 (.val 0) := by
  simp [branch, bxor, strict]

/-- A flat integral address space. The tag records the base provenance.
Arithmetic cannot change it. The model makes no dereference claims. -/
structure Pointer (space w : Nat) where
  tag : Nat
  address : Value w

variable {space w : Nat}

def ptrAdd (p : Pointer space w) (offset : Value w) : Pointer space w :=
  { p with address := add p.address offset }

def ptrMask (p : Pointer space w) (mask : Value w) : Pointer space w :=
  { p with address := band p.address mask }

theorem ptrAddZero (p : Pointer space w) : ptrAdd p (.val 0) = p := by
  rcases p with ⟨tag, _ | x⟩ <;> simp [ptrAdd, add, strict]

theorem ptrMaskOnes (p : Pointer space w) :
    ptrMask p (.val (BitVec.allOnes w)) = p := by
  rcases p with ⟨tag, _ | x⟩ <;> simp [ptrMask, band, strict]

theorem ptrAddAssoc (p : Pointer space w) (a b : Value w) :
    ptrAdd (ptrAdd p a) b = ptrAdd p (add a b) := by
  rcases p with ⟨tag, _ | x⟩ <;> cases a <;> cases b <;>
    simp [ptrAdd, add, strict, BitVec.add_assoc]

theorem ptrMaskAssoc (p : Pointer space w) (a b : Value w) :
    ptrMask (ptrMask p a) b = ptrMask p (band a b) := by
  rcases p with ⟨tag, _ | x⟩ <;> cases a <;> cases b <;>
    simp [ptrMask, band, strict, BitVec.and_assoc]

/-- The caller must supply the provenance of an integer-derived pointer. -/
def intToPtr (space tag : Nat) (address : Value w) : Pointer space w := ⟨tag, address⟩

theorem ptrToIntRoundTrip (space tag : Nat) (a : Value w) :
    (intToPtr space tag a).address = a := rfl

theorem intToPtrRoundTrip (p : Pointer space w) (tag : Nat) :
    intToPtr space tag p.address = p ↔ tag = p.tag := by
  cases p
  simp [intToPtr]

example : intToPtr 0 1 (.val 0#32) ≠ intToPtr 0 2 (.val 0#32) := by
  simp [intToPtr]

/-- Exhibit a defined address and a branch with two distinct destinations. -/
theorem projectionWitnesses (w : Nat) :
    let p := intToPtr 0 1 (.val (0#w))
    (ptrAdd p (.val 0)).address = .val 0 ∧
    (ptrMask p (.val (BitVec.allOnes w))).address = .val 0 ∧
    intToPtr 0 1 p.address = p ∧
    branch 1 0 (bxor (.val 0) (.val 1)) = .jump 1 := by
  dsimp only
  rw [ptrAddZero, ptrMaskOnes]
  exact ⟨rfl, rfl, rfl, rfl⟩

open Lean in
run_cmd do
  for (rule, name) in [
      ("ptradd-zero", ``ptrAddZero), ("ptrmask-ones", ``ptrMaskOnes),
      ("ptradd-assoc", ``ptrAddAssoc), ("ptrmask-assoc", ``ptrMaskAssoc),
      ("ptrtoint-of-inttoptr", ``ptrToIntRoundTrip),
      ("inttoptr-of-ptrtoint", ``intToPtrRoundTrip),
      ("brcond-not", ``invertBranch), ("witnesses", ``projectionWitnesses)] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println (toJson (rule, name.toString, axioms.map toString)).compress

end GMIR.EGraph
