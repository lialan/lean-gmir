import GMIR.Scalar

namespace GMIR.Freeze

/-- Each observation reads one live-in lane through a particular freeze
    definition. A missing live-in represents a frozen implicit definition. -/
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

theorem matchChoices (outputs : List (Read × Read)) (mapping : List Nat)
    (h : ∀ p ∈ outputs, p.1.input = p.2.input ∧ mapping[p.1.choice]? = some p.2.choice) :
    Valid w outputs := by
  intro env target
  refine ⟨fun i => target (mapping[i]?.getD 0), ?_⟩
  intro p hp
  obtain ⟨a,b⟩ := h p hp
  simp [observe, a, b]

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
