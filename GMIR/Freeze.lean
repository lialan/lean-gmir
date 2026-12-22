import GMIR.Scalar

namespace GMIR.Freeze

/-- Each observation reads one live-in lane through a particular freeze
    definition. A missing live-in represents an implicit definition that only
    this freeze reads. `integration/frozen.py` refuses a definition that several
    freezes read, because `ChoiceProgram` gives them one value. -/
structure Read where
  input : Option Nat
  choice : Nat
  deriving DecidableEq

variable {w : Nat}

def observe (env : Nat → Value w) (coins : Nat → BitVec w) (r : Read) : Value w :=
  freeze ((r.input.map env).getD .poison) (coins r.choice)

/-- The existential choice is shared across all live-outs. -/
def Valid (w : Nat) (outputs : List (Read × Read)) : Prop :=
  ∀ (env : Nat → Value w) (target : Nat → BitVec w), ∃ source : Nat → BitVec w,
    ∀ p ∈ outputs, observe env source p.1 = observe env target p.2

/-- Each source choice follows one target observation. A frozen implicit
    definition can also follow a target lane with a defined live-in. -/
theorem matchChoices (outputs : List (Read × Read)) (mapping : List Nat)
    (h : ∀ p ∈ outputs, (p.1.input = none ∨ p.1.input = p.2.input) ∧
      ((mapping[p.1.choice]?.bind fun i => outputs[i]?).map Prod.snd) = some p.2) :
    Valid w outputs := by
  intro env target
  let bits (r : Read) := match observe env target r with
    | .val v => v
    | .poison => 0
  refine ⟨fun k => (((mapping[k]?.bind fun i => outputs[i]?).map Prod.snd).map bits).getD 0, ?_⟩
  intro p hp
  obtain ⟨a,b⟩ := h p hp
  dsimp only [observe]
  rw [b]
  rcases a with a | a <;> rw [a] <;>
    cases e : (p.2.input.map env).getD .poison <;> simp [bits, observe, e, freeze]

/-- Truncation observes only the low bits of an already shared choice. -/
def low (k : Nat) : Value w → Value k
  | .val v => .val (v.setWidth k)
  | .poison => .poison

def Projected (w k : Nat) (outputs : List (Read × Read)) : Prop :=
    ∀ (env : Nat → Value w) (target : Nat → BitVec w), ∃ source : Nat → BitVec w,
      ∀ p ∈ outputs, low k (observe env source p.1) = low k (observe env target p.2)

theorem project (k : Nat) (outputs : List (Read × Read)) (h : Valid w outputs) :
    Projected w k outputs := by
  intro env target
  obtain ⟨source, eq⟩ := h env target
  exact ⟨source, fun p hp => congrArg (low k) (eq p hp)⟩

/-- A defined source input fixes the result. Pick a different value for
    every other live-in and every target choice. -/
theorem wrongInput (outputs : List (Read × Read)) (hw : 0 < w)
    (p : Read × Read) (hp : p ∈ outputs) (defined : p.1.input ≠ none)
    (different : p.1.input ≠ p.2.input) : ¬Valid w outputs := by
  intro h
  obtain ⟨source, eq⟩ := h (fun i => .val (if p.1.input = some i then 1 else 0)) (fun _ => 0)
  have he := eq p hp
  cases hs : p.1.input with
  | none => contradiction
  | some i =>
    cases ht : p.2.input <;>
      simp [observe, hs, ht, freeze] at different he <;> omega

theorem splitChoice (outputs : List (Read × Read)) (hw : 0 < w)
    (a b : Read × Read) (ha : a ∈ outputs) (hb : b ∈ outputs)
    (hs : a.1.choice = b.1.choice) (ht : a.2.choice ≠ b.2.choice) :
    ¬Valid w outputs := by
  intro h
  obtain ⟨_, eq⟩ := h (fun _ => .poison) (fun i => if i = b.2.choice then 1 else 0)
  have h₁ := eq a ha
  have h₂ := eq b hb
  have empty (r : Read) : (r.input.map (fun _ => (Value.poison : Value w))).getD .poison =
      .poison := by cases r.input <;> rfl
  simp only [observe, empty, freeze, Value.val.injEq, hs, ite_eq_right ht, ↓reduceIte] at h₁ h₂
  have := congrArg (fun v : BitVec w => v.getLsbD 0) (h₁.symm.trans h₂)
  simp [hw] at this

end GMIR.Freeze
