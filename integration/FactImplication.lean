import Lean

open Lean

/-- One literal asserts that a particular bit is known zero or known one.
    A separate positive literal represents definedness for each input. -/
abbrev FactBit := (Nat × Nat) × Bool
abbrev Clause := List FactBit

def consistent (p : Clause) : Bool :=
  p.all fun l => !p.contains (l.1, !l.2)

def entails (p : Clause) (d : List Clause) : Bool :=
  d.any fun q => q.all fun l => p.contains l

theorem consistentSubset {p f : Clause} (sub : p ⊆ f) (ok : consistent f) :
    consistent p := by
  simp [consistent] at *
  intro i b
  exact ⟨fun h k => (ok i b).1 (sub h) (sub k), fun h k => (ok i b).2 (sub h) (sub k)⟩

/-- The smallest consistent fact assignment satisfying p is p itself.
    A positive DNF stays true when more facts are learned. -/
theorem implication (p : Clause) (d : List Clause) (ok : consistent p) :
    entails p d ↔ ∀ f : Clause, consistent f → p ⊆ f → ∃ q ∈ d, q ⊆ f := by
  simp only [entails, List.any_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨q,hq,h⟩ f _ sub
    exact ⟨q,hq,fun _ k => sub (h _ k)⟩
  · intro h
    obtain ⟨q,hq,sub⟩ := h p ok (fun _ k => k)
    exact ⟨q,hq,fun _ k => sub k⟩

run_cmd do
  for name in [``consistentSubset, ``implication] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let jobs : List (Clause × List Clause) ← IO.ofExcept ((Json.parse line).bind fromJson?)
  let results := jobs.map fun (p,d) =>
    if !consistent p then "vacuous" else if entails p d then "proved" else "refuted"
  IO.println (toJson results).compress
