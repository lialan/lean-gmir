import GMIR.Region
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph

def width (k : Fin 3) := [4, 8, 16][k.val]'(by simp)

def viaHalf (s t : Bool) (k : Fin 3) (a : Value 8) : Value (width k) :=
  match convert (w := 16) s a with
  | .poison => .poison
  | .val h =>
    match FloatingFold.integer (width k) (if t then "FPTOSI" else "FPTOUI") h with
    | some x => .val x
    | none => .poison

def direct (s t : Bool) (k : Fin 3) (a : Value 8) : Value (width k) :=
  resizeVal (s && t && width k == 16) a

/-- Signed bytes include negatives. Unsigned bytes need an extra signed bit. -/
def reversible (s t : Bool) (k : Fin 3) : Bool :=
  (s == t && width k ≥ 8) || (!s && t && width k == 16)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ s t : Bool, ∀ k : Fin 3, ∀ x : BitVec 8,
    viaHalf s t k (.val x) = direct s t k (.val x) ∨
    (reversible s t k = false ∧ viaHalf s t k (.val x) = .poison) := by
  decide +kernel

theorem forward (s t : Bool) (k : Fin 3) (a : Value 8) :
    Refines (viaHalf s t k a) (direct s t k a) := by
  cases a with
  | poison => trivial
  | val x =>
    rcases checked s t k x with h | ⟨_, h⟩ <;> rw [h] <;> simp [direct, resizeVal, Refines]

theorem exact (s t : Bool) (k : Fin 3) (a : Value 8) (h : reversible s t k) :
    viaHalf s t k a = direct s t k a := by
  cases a with
  | poison => rfl
  | val x => simpa [h] using checked s t k x

/-- Zero witnesses applicability. When the reverse fails, 0x80 refutes it. -/
theorem witnesses : ∀ s t : Bool, ∀ k : Fin 3,
    viaHalf s t k (.val 0) = .val 0 ∧
    (reversible s t k = false → viaHalf s t k (.val 128) = .poison ∧
      direct s t k (.val 128) ≠ .poison) := by
  decide +kernel

open Lean in
run_cmd do
  let mut proofs := #[]
  for lemma in [``forward, ``exact, ``witnesses] do
    let axioms ← collectAxioms lemma
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {lemma}"
    proofs := proofs.push (lemma.toString, axioms.map toString)
  let cases := [true, false].flatMap fun s => [true, false].flatMap fun t =>
    (List.finRange 3).map fun k => (s, t, width k, reversible s t k)
  IO.println (toJson (proofs, cases)).compress

end GMIR.EGraph
