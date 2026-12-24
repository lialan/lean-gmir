import GMIR.Refute

/-!
Sets of several two-output results under the relation of the production claim.

`refines_is` says what `GMIR.Program.Refines` is: `SetRefines` with `ObsRefines`
on the behavior sets of the two programs. A GMIR program is deterministic until
package C, so no MIR input has a set of two or more defined results. This file
applies the same `SetRefines ObsRefines` to such sets directly.

`sets_iff` proves that the Boolean test decides the relation.
`tests/test_behavior.py` compares the printed table with a reference, and checks
that a wrong quantifier order or a relation for each output alone gives
another table.
-/

namespace RegionSets
open GMIR RegionCore

theorem refines_is (old new : Program) : old.Refines new ↔
    ∀ z, SetRefines ObsRefines (old.machine.nondet.behaviors (Program.init z))
      (new.machine.nondet.behaviors (Program.init z)) :=
  ⟨fun h z => h z trivial, fun h z _ => h z⟩

/-- The set of the normal returns in the list. -/
def returning (S : List Obs) : Behaviors Empty Obs := fun t => ∃ o, o ∈ S ∧ t = .ret [] o

def setsB (S T : List Obs) : Bool := !T.isEmpty && T.all fun t => S.any fun s => s.refinesB t

theorem sets_iff (S T : List Obs) :
    SetRefines ObsRefines (returning S) (returning T) ↔ setsB S T = true := by
  simp only [setsB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨_, o, mo, _⟩, h⟩
    refine ⟨List.ne_nil_of_mem mo, fun t mt => ?_⟩
    obtain ⟨_, ⟨s, ms, rfl⟩, r⟩ := h _ ⟨t, mt, rfl⟩
    exact ⟨s, ms, Obs.refinesB_of r.2⟩
  · rintro ⟨ne, h⟩
    obtain ⟨o, mo⟩ := List.exists_mem_of_ne_nil T ne
    refine ⟨⟨_, o, mo, rfl⟩, ?_⟩
    rintro _ ⟨t, mt, rfl⟩
    obtain ⟨s, ms, r⟩ := h t mt
    exact ⟨_, ⟨s, ms, rfl⟩, rfl, Obs.refinesB_iff.mp r⟩

/-- One output. `none` is poison. -/
def bit : Option Bool → Value 1
  | none => .poison
  | some b => .val (BitVec.ofBool b)

/-- A return with the listed outputs. -/
def obs (xs : List (Option Bool)) : Obs := ⟨"ret", xs.map fun x => ⟨1, 0, bit x⟩⟩

abbrev Ref (S T : List (List (Option Bool))) : Prop :=
  SetRefines ObsRefines (returning (S.map obs)) (returning (T.map obs))

instance (S T : List (List (Option Bool))) : Decidable (Ref S T) :=
  decidable_of_iff _ (sets_iff _ _).symm

def o : Option Bool := some false
def l : Option Bool := some true
def p : Option Bool := none

theorem A01_narrowing : Ref [[o], [l]] [[o]] := by decide
theorem A02_expansion : ¬ Ref [[o]] [[o], [l]] := by decide
theorem A03_identical : Ref [[o], [l]] [[l], [o]] ∧ Ref [[l], [o]] [[o], [l]] := by decide
theorem A04_disjoint : ¬ Ref [[o]] [[l]] ∧ ¬ Ref [[l]] [[o]] := by decide

/-- The outputs are one joint value. Each output alone has the same set on both sides. -/
theorem A05_correlated : ¬ Ref [[o, o], [l, l]] [[o, l]] ∧ ¬ Ref [[o, o], [l, l]] [[o, l], [l, o]] ∧
    Ref [[o], [l]] [[o], [l]] ∧ Ref [[o, o], [l, l]] [[l, l]] := by decide

/-- Poison in one output does not free the other one, and two poison outputs are not correlated. -/
theorem A05_partial_poison : Ref [[p, o]] [[o, o], [l, o]] ∧ ¬ Ref [[p, o]] [[o, l]] ∧
    Ref [[p, p]] [[o, l]] ∧ ¬ Ref [[o, o], [l, l]] [[p, p]] := by decide

/-! ## The table -/

/-- Bit `i` of a set number selects entry `i`. -/
def entries : List (List (Option Bool)) :=
  [[o, o], [o, l], [l, o], [l, l], [p, p], [p, o], [l, p]]

def subset (n : Nat) : List Obs := (entries.zipIdx.filter fun e => n.testBit e.2).map fun e => obs e.1

/-- Each nonempty mask on the declared menu has an index. -/
abbrev MaskIndex := Fin (2 ^ entries.length - 1)

def indices := List.finRange (2 ^ entries.length - 1)

theorem indices_complete (i : MaskIndex) : i ∈ indices := by
  simp [indices]

#eval indices.forM fun s => IO.println <| "joint " ++ String.ofList (indices.map fun t =>
  if setsB (subset (s.val+1)) (subset (t.val+1)) then '1' else '0')

end RegionSets

#print axioms RegionSets.refines_is
#print axioms RegionSets.sets_iff
#print axioms RegionSets.A05_correlated
#print axioms RegionSets.A05_partial_poison
