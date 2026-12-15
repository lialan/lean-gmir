import GMIR.Logic
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.XorSharing

variable {w : Nat} {Use : Type}

/-- Each occurrence names the retained operand's choice site before and after
    the edit. Include outside reads of the operand among the occurrences. -/
def Preserves (src dst : Use → Nat) : Prop :=
  ∀ i j, src i = src j → dst i = dst j

/-- Every target assignment must have a single source assignment for the
    entire tuple. A dropped operand can be poison. A direct outside read
    observes the retained value, without the XOR. -/
def Valid (w : Nat) (src dst : Use → Nat) : Prop :=
  ∀ (target : Nat → BitVec w) (read : Use → BitVec w → Value w)
    (b : Use → Value w) (f : Facts w), f.zero = BitVec.allOnes w →
    (∀ i, f.Contains (b i)) →
    ∃ source : Nat → BitVec w, ∀ i,
      let a := read i (source (src i))
      let t := read i (target (dst i))
      Refines a t ∧ Refines (bxor a (b i)) t ∧ Refines (bxor (b i) a) t

theorem valid_iff (hw : 0 < w) (src dst : Use → Nat) :
    Valid w src dst ↔ Preserves src dst := by
  constructor
  · intro valid i j hij
    -- Distinguish the two target sites with just one bit.
    let target := fun n => if n = dst i then 0#w else 1#w
    obtain ⟨source, h⟩ := valid target (fun _ => .val) (fun _ => .val 0)
      ⟨BitVec.allOnes w, 0⟩ rfl (by intro; simp [Facts.Contains])
    have eq (k : Use) : source (src k) = target (dst k) := by
      simpa [Refines, bxor, strict] using (h k).2.1
    have same := (eq i).symm.trans ((congrArg source hij).trans (eq j))
    apply Classical.byContradiction
    intro ne
    have bit := congrArg (fun x : BitVec w => x.getLsbD 0) same
    simp [target, Ne.symm ne, hw] at bit
  · intro preserves target read b f hz sound
    classical
    -- Only sites reached by the source interface need a representative.
    let source := fun n => if h : ∃ i, src i = n then target (dst h.choose) else 0
    refine ⟨source, fun i => ?_⟩
    have seen : ∃ j, src j = src i := ⟨i, rfl⟩
    have eq : source (src i) = target (dst i) := by
      simp only [source, dite_eq_left seen, preserves _ _ seen.choose_spec]
    simp only [eq]
    refine ⟨?_, xorZero _ _ _ (sound i) hz⟩
    cases read i (target (dst i)) <;> simp [Refines]

/-- The list is in live-out order. Repeated entries are permitted. -/
def check (sites : List (Nat × Nat)) : Bool :=
  sites.all fun p => sites.all fun q => p.1 != q.1 || p.2 == q.2

def ValidSites (w : Nat) (sites : List (Nat × Nat)) : Prop :=
  Valid w (fun i => (sites.get i).1) (fun i => (sites.get i).2)

theorem check_iff (hw : 0 < w) (sites : List (Nat × Nat)) :
    check sites = true ↔ ValidSites w sites := by
  rw [ValidSites, valid_iff hw]
  simp only [check, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h i j eq
    exact (h _ (sites.get_mem i) _ (sites.get_mem j)).resolve_left (fun ne => ne eq)
  · intro h i hi j hj
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hi
    obtain ⟨b, rfl⟩ := List.mem_iff_get.mp hj
    by_cases eq : (sites.get a).1 = (sites.get b).1
    · exact .inr (h a b eq)
    · exact .inl eq

example : check [(0, 5), (1, 5), (0, 5)] := by decide
example : ¬ check [(0, 5), (1, 5), (0, 6)] := by decide

-- A shared freeze may have arbitrarily many observers. Correlating
-- independent source choices is also sound. Splitting one is not.
theorem shared (n : Nat) : Valid 32 (fun _ : Fin n => 2) (fun _ => 7) :=
  (valid_iff (by decide) _ _).mpr (fun _ _ _ => rfl)

theorem correlate : Valid 16 (fun i : Nat => i) (fun _ => 1) :=
  (valid_iff (by decide) _ _).mpr (fun _ _ _ => rfl)

theorem split : ¬ Valid 8 (fun _ : Nat => 2) (fun i => i) := by
  intro valid
  have := (valid_iff (by decide) _ _).mp valid 0 1 rfl
  contradiction

open Lean in
run_cmd do
  for name in [``valid_iff, ``check_iff, ``shared, ``correlate, ``split] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end GMIR.XorSharing

open GMIR.XorSharing Lean Elab Command in
run_cmd do
  let some line ← IO.getEnv "GMIR_XOR_SITES" | throwError "missing freeze mappings"
  let .ok [good, bad] := (Json.parse line).bind (fromJson? (α := List (List (Nat × Nat))))
    | throwError "expected two ordered freeze mappings"
  unless good.length == 3 && bad.map Prod.fst == good.map Prod.fst do
    throwError "changed freeze interface"
  elabCommand (← `(example : ValidSites 32 $(quote good) := by
    rw [← check_iff (by decide)]; decide))
  elabCommand (← `(example : ¬ ValidSites 32 $(quote bad) := by
    rw [← check_iff (by decide)]; decide))
