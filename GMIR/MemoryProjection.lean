import GMIR.MemoryProgram

/-!
The projection from internal memory effects to the observation of a claim (Phase 2.8, 28A11 and 28A15).

`MemoryTrace` is the list of the internal accesses of one execution of a block: for each one, whether it writes, its
store, its first byte and its length. The list is for the reader and for this file. It is not in `MemoryObs`, it is
not in the log of the machine, and no claim compares two lists. What a claim compares is the projection:

* `MemoryRuns.traced`: each normal execution has such a list, with one entry for each access of the block.
* `MemoryTrace.frame`: a byte that no writing entry has keeps its value. So nothing outside the footprints changes.
* `MemoryTrace.hidden`: an execution that writes only bytes that the policy hides has no effect that a caller can see.
* `MemoryProgram.silent`: the machine has no event, so equal logs say nothing about the accesses.

An access with undefined behavior has no list. The execution is then undefined, and that is observed (28A15.5).
-/

namespace GMIR
open RegionCore

/-- (write, store, first byte, length) of one access, as `MemoryEffect.footprint` gives it. -/
abbrev Footprint := Bool × Nat × Nat × Nat

def Footprint.Writes (f : Footprint) (st a : Nat) : Prop := f.1 = true ∧ st = f.2.1 ∧ f.2.2.1 ≤ a ∧ a < f.2.2.1 + f.2.2.2

def MemoryInst.isAccess : MemoryInst → Bool
  | .pure _ => false
  | .access _ => true

inductive MemoryTrace : List MemoryInst → World → List Footprint → World → Prop
  | nil (x : World) : MemoryTrace [] x [] x
  | pure {i : ChoiceInst} {rest : List MemoryInst} {x y z : World} {n : Nat} {T : List Footprint} :
      (MemoryInst.pure i).run x n = some y → MemoryTrace rest y T z → MemoryTrace (.pure i :: rest) x T z
  | access {e : MemoryEffect} {rest : List MemoryInst} {x y z : World} {f : Footprint} {T : List Footprint} :
      e.run x = some y → e.footprint x.regs = some f → MemoryTrace rest y T z →
      MemoryTrace (.access e :: rest) x (f :: T) z

/-- Each normal execution has a list of its accesses. -/
theorem MemoryRuns.traced : ∀ {A : List MemoryInst} {x z : World}, MemoryRuns A x (some z) → ∃ T, MemoryTrace A x T z
  | [], _, _, h => by cases h; exact ⟨[], .nil _⟩
  | .pure i :: A, x, z, h => by
    cases h with
    | cons e rest => obtain ⟨T, t⟩ := MemoryRuns.traced rest; exact ⟨T, .pure e t⟩
  | .access e :: A, x, z, h => by
    cases h with
    | cons r rest =>
      obtain ⟨T, t⟩ := MemoryRuns.traced rest
      have r : e.run x = some _ := r
      obtain ⟨w, st, a, n, f, _⟩ := MemoryEffect.run_frame r
      exact ⟨_, .access r f t⟩

/-- The list has one entry for each access of the block, so no access is missing. -/
theorem MemoryTrace.length {A : List MemoryInst} {x z : World} {T : List Footprint} (h : MemoryTrace A x T z) :
    T.length = (A.filter MemoryInst.isAccess).length := by
  induction h with
  | nil => rfl
  | pure _ _ ih => simpa [MemoryInst.isAccess] using ih
  | access _ _ _ ih => rw [List.filter_cons_of_pos rfl, List.length_cons, List.length_cons, ih]

/-- **Frame.** A byte outside each written range keeps its value, and no permission changes. -/
theorem MemoryTrace.frame {A : List MemoryInst} {x z : World} {T : List Footprint} (h : MemoryTrace A x T z) :
    z.mem.access = x.mem.access ∧
      ∀ st a, (∀ f ∈ T, ¬ Footprint.Writes f st a) → z.mem.bytes st a = x.mem.bytes st a := by
  induction h with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | @pure i _ x _ _ n _ r _ ih =>
    have r : (i.run x.regs n).map (fun s => (⟨s, x.mem⟩ : World)) = some _ := r
    obtain ⟨s, _, e⟩ := Option.map_eq_some_iff.1 r
    subst e
    exact ih
  | access r f _ ih =>
    obtain ⟨w, st', b, n, f', perm, _, keep⟩ := MemoryEffect.run_frame r
    rw [f] at f'
    cases f'
    refine ⟨ih.1.trans perm, fun st a out => ?_⟩
    rw [ih.2 st a fun g m => out g (.tail _ m)]
    exact keep st a (out _ (.head _))

/-- Accesses to bytes that the policy hides are not observable, in each number and each order. -/
theorem MemoryTrace.hidden {A : List MemoryInst} {x z : World} {T : List Footprint} (P : ObservationPolicy)
    (h : MemoryTrace A x T z) (out : ∀ f ∈ T, ∀ st a, Footprint.Writes f st a → P.sees st a = false) :
    P.Permits x.mem z.mem ∧ P.Permits z.mem x.mem := by
  have same : ∀ st a, P.sees st a = true → z.mem.bytes st a = x.mem.bytes st a := by
    intro st a s
    refine h.frame.2 st a fun f m w => ?_
    rw [out f m st a w] at s
    cases s
  exact ⟨fun st a s => by rw [same st a s]; exact .refl _, fun st a s => by rw [same st a s]; exact .refl _⟩

/-- No access is an event of the machine. A claim that compares logs would compare nothing here, so `MemoryObsRefines`
    compares the final bytes. -/
theorem MemoryProgram.silent (p : MemoryProgram) (c : MemoryConfig) : p.machine.log c = [] := rfl

end GMIR
