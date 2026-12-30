import RegionCore.EntryContract
import GMIR.Total
import GMIR.FPReading
import GMIR.MemoryReading
import GMIR.FPMemoryRefute

namespace GMIR
open RegionCore

abbrev EntryContract := RegionCore.EntryContract

/-- Only function entry is constrained. A later definition can produce poison. -/
def EntryContract.Holds (c : EntryContract) : Regs → Prop := DefinedOn c.defined

theorem EntryContract.nonempty (c : EntryContract) : ∃ z, EntryContract.Holds c z :=
  DefinedOn.nonempty _

theorem EntryContract.of_entryRegs (c : EntryContract) {xs : List (Nat × Nat × Nat)}
    (h : definedOnB c.defined xs = true) : EntryContract.Holds c (entryRegs xs) :=
  DefinedOn.of_entryRegs h

/-- Each input of the contract has a value in this register file. The kernel decides it for a counterexample. -/
theorem EntryContract.of_values {c : EntryContract} {z : Regs}
    (h : (c.defined.all fun d => z d.1 d.2 != .poison) = true) : EntryContract.Holds c z := by
  intro w i m
  have v := List.all_eq_true.mp h (w, i) m
  cases e : z w i with
  | poison => simp [e] at v
  | val x => exact ⟨x, rfl⟩

variable {A : Regs → Prop} {C : MemoryContract}

theorem Program.Refines.restrict {p q : Program} (h : p.Refines q) : p.RefinesOn q A :=
  BehaviorRefines.restrict h (fun _ _ => trivial)

theorem ChoiceProgram.Refines.restrict {p q : ChoiceProgram} (h : p.Refines q) : p.RefinesOn q A :=
  BehaviorRefines.restrict h (fun _ _ => trivial)

theorem MemoryProgram.Refines.restrict {p q : MemoryProgram} (h : p.Refines C q) : p.RefinesOn C q A :=
  fun z hz => h z hz.2

theorem FPProgram.Refines.restrict {p q : FPProgram} (h : p.Refines q) : p.RefinesOn q A :=
  fun env => ChoiceProgram.Refines.restrict (h env)

theorem FPMemoryProgram.Refines.restrict {p q : FPMemoryProgram} (h : p.Refines C q) : p.RefinesOn C q A :=
  fun env => MemoryProgram.Refines.restrict (h env)

theorem ChoiceProgram.not_refinesOn_of_refutes {p q : ChoiceProgram} {z : Regs} {fuel : Nat}
    {coins : List (List Nat)} (legal : A z) (h : p.refutes q z fuel coins = true) : ¬ p.RefinesOn q A := by
  obtain ⟨t, shown, bad⟩ := ChoiceProgram.shows_of_refutes h
  exact not_behaviorRefines legal shown.behavior bad

/-- Use the symbolic bit patterns of FPRefute for wide integer choices. -/
def ChoiceProgram.asBase (p : ChoiceProgram) : FPProgram where
  blocks := p.blocks.map fun b => ⟨b.insts.map FPInst.base, b.term⟩
  closed := by simpa only [List.map_map, Function.comp_def] using p.closed
  direct := by simp [FPBlock.direct, FPInst.direct]

theorem ChoiceProgram.asBase_at (p : ChoiceProgram) (env : FPEnv) : p.asBase.at env = p := by
  apply ChoiceProgram.ext
  simp [asBase, FPProgram.at, FPBlock.at, compileAll, Function.comp_def, FPInst.compile]

theorem ChoiceProgram.not_refinesOn_of_symbolic {p q : ChoiceProgram} {z : List (Nat × Nat × Nat)}
    {fuel : Nat} {coins : List (List Nat)} (legal : A (entryRegs z))
    (h : p.asBase.refutes q.asBase z fuel coins = true) : ¬ p.RefinesOn q A := by
  simpa only [asBase_at] using FPProgram.refutedOn_of_refutes legal h .none FPEnv.none_idle

/-! Keep the existing unconditional range certificates. Only the refinement
    premise changes, inside every interpretation and FP environment. -/

def Program.RefinesInEachOn (p q : Program) (A : Regs → Prop) : Prop :=
  ∀ r, (p.read r).RefinesOn (q.read r) A

def ChoiceProgram.RefinesInEachOn (p q : ChoiceProgram) (A : Regs → Prop) : Prop :=
  ∀ e r, (p.read e r).RefinesOn (q.read e r) A

def ChoiceProgram.RefinesInSomeOn (p q : ChoiceProgram) (A : Regs → Prop) : Prop :=
  ∃ e r, (p.read e r).RefinesOn (q.read e r) A

def MemoryProgram.RefinesInEachOn (C : MemoryContract) (p q : MemoryProgram) (A : Regs → Prop) : Prop :=
  ∀ e r, (p.read e r).RefinesOn C (q.read e r) A

def MemoryProgram.RefinesInSomeOn (C : MemoryContract) (p q : MemoryProgram) (A : Regs → Prop) : Prop :=
  ∃ e r, (p.read e r).RefinesOn C (q.read e r) A

def FPProgram.RefinesInEachOn (p q : FPProgram) (A : Regs → Prop) : Prop :=
  ∀ env, (p.at env).RefinesInEachOn (q.at env) A

def Program.RefinesInRangeOn (p q : Program) (A : Regs → Prop) : Prop :=
  p.RefinesInEachOn q A ∧ p.withChoices.InRange ∧ q.withChoices.InRange

def ChoiceProgram.RefinesInRangeOn (p q : ChoiceProgram) (A : Regs → Prop) : Prop :=
  p.RefinesInEachOn q A ∧ p.InRange ∧ q.InRange

def MemoryProgram.RefinesInRangeOn (C : MemoryContract) (p q : MemoryProgram) (A : Regs → Prop) : Prop :=
  p.RefinesInEachOn C q A ∧ p.InRange ∧ q.InRange

def FPProgram.RefinesInRangeOn (p q : FPProgram) (A : Regs → Prop) : Prop :=
  p.RefinesInEachOn q A ∧ p.InRange ∧ q.InRange

theorem Program.RefinesInRange.restrict {p q : Program} (h : p.RefinesInRange q) : p.RefinesInRangeOn q A :=
  ⟨fun r => Program.Refines.restrict (h.1 r), h.2⟩

theorem ChoiceProgram.RefinesInRange.restrict {p q : ChoiceProgram} (h : p.RefinesInRange q) :
    p.RefinesInRangeOn q A :=
  ⟨fun e r => ChoiceProgram.Refines.restrict (h.1 e r), h.2⟩

theorem MemoryProgram.RefinesInRange.restrict {p q : MemoryProgram} (h : p.RefinesInRange C q) :
    p.RefinesInRangeOn C q A :=
  ⟨fun e r => MemoryProgram.Refines.restrict (h.1 e r), h.2⟩

theorem FPProgram.RefinesInRange.restrict {p q : FPProgram} (h : p.RefinesInRange q) : p.RefinesInRangeOn q A :=
  ⟨fun env e r => ChoiceProgram.Refines.restrict (h.1 env e r), h.2⟩

def Program.RefutedInRangeOn (p q : Program) (A : Regs → Prop) (z : Regs) : Prop :=
  A z ∧ p.RefutedInRange q z

theorem Program.RefutedInRangeOn.not_refines {p q : Program} {z : Regs} (h : p.RefutedInRangeOn q A z)
    (r : Reading) : ¬ (p.read r).RefinesOn (q.read r) A :=
  fun g => h.2.1 ⟨r, fun _ eq => g _ (eq.symm ▸ h.1)⟩

def ChoiceProgram.RefutedInRangeOn (p q : ChoiceProgram) (A : Regs → Prop) (z : Regs)
    (coins : List (List Nat)) : Prop := A z ∧ p.RefutedInRange q z coins

theorem ChoiceProgram.RefutedInRangeOn.not_refines {p q : ChoiceProgram} {z : Regs} {coins : List (List Nat)}
    (h : p.RefutedInRangeOn q A z coins) : ¬ p.RefinesInSomeOn q A := by
  rintro ⟨e, r, g⟩
  exact h.2.1 ⟨e, r, fun t shown => (g z h.1).2 t shown.behavior⟩

def FPProgram.RefutedInRangeOn (p q : FPProgram) (A : Regs → Prop) : Prop :=
  (∀ env : FPEnv, env.Idle → ¬ (p.at env).RefinesInSomeOn (q.at env) A) ∧ p.InRange ∧ q.InRange

theorem FPProgram.refutedInRangeOn {p q : FPProgram} {z : List (Nat × Nat × Nat)} {fuel : Nat}
    {coins : List (List Nat)} (legal : A (entryRegs z)) (h : p.refutesInEach q z fuel coins = true)
    (ho : p.InRange) (hn : q.InRange) : p.RefutedInRangeOn q A := by
  refine ⟨?_, ho, hn⟩
  rintro env idle ⟨e, r, g⟩
  rw [← FPProgram.read_at, ← FPProgram.read_at] at g
  refine FPProgram.refutedOn_of_refutes (fuel := fuel) (coins := coins) legal ?_ env idle g
  simp only [FPProgram.refutesInEach, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem FPProgram.RefutedOn.not_refines {p q : FPProgram} (h : p.RefutedOn q A) :
    ¬ p.RefinesOn q A :=
  fun g => h .none FPEnv.none_idle (g .none)

theorem FPMemoryProgram.RefutedIdleOn.not_refines {p q : FPMemoryProgram} (h : p.RefutedIdleOn C q A) :
    ¬ p.RefinesOn C q A :=
  fun g => h .none FPEnv.none_idle (g .none)

theorem FPProgram.RefutedInRangeOn.not_refines {p q : FPProgram} (h : p.RefutedInRangeOn q A) :
    ¬ p.RefinesInRangeOn q A :=
  fun g => h.1 .none FPEnv.none_idle ⟨false, ⟨false, false⟩, g.1 .none false ⟨false, false⟩⟩

namespace MemoryProgram
variable {p q mid : MemoryProgram} {w : MemoryWitness}

def RefutedInRangeOn (C : MemoryContract) (p q : MemoryProgram) (A : Regs → Prop) : Prop :=
  ¬ p.RefinesInSomeOn C q A ∧ p.InRange ∧ q.InRange

theorem RefutedInRangeOn.not_refines (h : p.RefutedInRangeOn C q A) : ¬ p.RefinesInRangeOn C q A :=
  fun g => h.1 ⟨false, ⟨false, false⟩, g.1 false ⟨false, false⟩⟩

theorem not_refinesOn_through (allows : mid.Refines C p) (bad : ¬ mid.RefinesOn C q A) : ¬ p.RefinesOn C q A :=
  fun h => bad fun z hz => SetRefines.trans (R := MemoryObsRefines C) (R' := MemoryObsRefines C) (Q := MemoryObsRefines C)
    (fun _ _ _ => MemoryObsRefines.trans) (allows z hz.2) (h z hz)

theorem not_refinesOn_without (K : Nat) (legal : A (entryRegs w.regs))
    (ok : (p.unread C K && MemoryProgram.refutes C (p.without K) q w) = true) : ¬ p.RefinesOn C q A := by
  rw [Bool.and_eq_true] at ok
  exact not_refinesOn_through (without_refines ok.1) (not_refinesOn_of_refutes legal ok.2)

theorem not_refinesInSomeOn_of_refutes (legal : A (entryRegs w.regs))
    (h : MemoryProgram.refutesInEach C p q w = true) : ¬ p.RefinesInSomeOn C q A := by
  rintro ⟨e, r, g⟩
  refine not_refinesOn_of_refutes (w := w) legal ?_ g
  simp only [MemoryProgram.refutesInEach, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem not_refinesInSomeOn_without (K : Nat) (legal : A (entryRegs w.regs))
    (h : MemoryProgram.refutesInEachWithout C K p q w = true) : ¬ p.RefinesInSomeOn C q A := by
  rintro ⟨e, r, g⟩
  refine not_refinesOn_without (w := w) K legal ?_ g
  simp only [MemoryProgram.refutesInEachWithout, List.all_eq_true] at h
  refine h e (by cases e <;> simp) r ?_
  obtain ⟨a, b⟩ := r
  cases a <;> cases b <;> simp

theorem not_refinesInSomeOn_through (allows : mid.RefinesInEach C p) (bad : ¬ mid.RefinesInSomeOn C q A) :
    ¬ p.RefinesInSomeOn C q A := by
  rintro ⟨e, r, g⟩
  exact not_refinesOn_through (allows e r) (fun h => bad ⟨e, r, h⟩) g

end MemoryProgram

/-- Any combined range certificate must cover every environment, with the same
    register and memory premises inside each reading. -/
def FPMemoryProgram.RefinesInRangeOn (C : MemoryContract) (p q : FPMemoryProgram) (A : Regs → Prop) : Prop :=
  ∀ env, (p.at env).RefinesInRangeOn C (q.at env) A

theorem FPMemoryProgram.restrictInRange {p q : FPMemoryProgram}
    (h : ∀ env, (p.at env).RefinesInRange C (q.at env)) : p.RefinesInRangeOn C q A :=
  fun env => MemoryProgram.RefinesInRange.restrict (h env)

theorem FPMemoryProgram.not_refinesInRangeOn {p q : FPMemoryProgram}
    (h : ∀ env : FPEnv, env.Idle → (p.at env).RefutedInRangeOn C (q.at env) A) :
    ¬ p.RefinesInRangeOn C q A :=
  fun g => (h .none FPEnv.none_idle).not_refines (g .none)

end GMIR
