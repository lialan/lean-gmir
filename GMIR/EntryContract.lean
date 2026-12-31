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

/-! ## The pointers in the inputs

The claim does not say which input registers have an argument. So a premise about a pointer is for each placement that the
calling convention permits. A placement is stated over the units of the target, and not over the reads of the machine code:
a read of 64 bits can have one half of a pointer and a part of another argument.

* `words`, AMDGPU: a unit is a register of 32 bits. For each convention but the kernels, which load their arguments, a value
  with more than 32 bits has one part for each 32 bits (`SITargetLowering::getRegisterTypeForCallingConv`). The parts can be
  in any two units: a reserved register is between them, or the first one is the last SGPR and the second one is a VGPR
  (`CC_AMDGPU_Func` in AMDGPUCallingConv.td). So it is each ordered pair of different units.
* `whole`, AArch64: a unit is an X register. A pointer is one `i64` and gets one X register (AArch64CallingConvention.td:
  `CCIfType<[iPTR], CCBitConvertToType<i64>>`, then `CCAssignToReg<[X0, ...]>`).

If the machine code reads only a part of the pointer, the caller selects the rest, and the pointer is not null for some
value of the rest. So such a placement has no premise. Each read of another width has no place in this list, and then the
premise is false. -/

inductive PointerUnits
  | words
  | whole
  deriving DecidableEq, Repr

/-- The premise about the pointers: the units of the target, and the constant offsets of the addresses. The offset 0 is
always one of them (`PointerPremise.all`). LangRef, Pointer Aliasing Rules: the result of `getelementptr` is based on its
operand, and "A null pointer in the default address-space is associated with no address". So an access through
`getelementptr` of a null pointer is undefined too. -/
structure PointerPremise where
  units : PointerUnits := .whole
  offsets : List Nat := []
  deriving Repr

def PointerPremise.all (P : PointerPremise) : List Nat := 0 :: P.offsets

/-- The widths of a read with known units. -/
def PointerUnits.reads : PointerUnits → Nat → Bool
  | .words, w => w == 32 || w == 64
  | .whole, w => decide (w ≤ 64)

/-- The units of 32 bits in the reads `regs`: the width and the register of the read, and the number of the half. -/
def wordUnits (regs : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  regs.flatMap fun r => if r.1 = 64 then [(64, r.2, 0), (64, r.2, 1)] else if r.1 = 32 then [(32, r.2, 0)] else []

def unitValue (z : Regs) (u : Nat × Nat × Nat) : Value 32 :=
  match z u.1 u.2.1 with
  | .poison => .poison
  | .val x => .val (x.extractLsb' (32 * u.2.2) 32)

/-- A placement of the 64-bit pointer `p` in the registers that a side reads completely. -/
def Carries : PointerUnits → List (Nat × Nat) → Regs → BitVec 64 → Prop
  | .whole, regs, z, p => ∃ i, (64, i) ∈ regs ∧ z 64 i = .val p
  | .words, regs, z, p => ∃ a b, ∃ lo hi : BitVec 32, a ∈ wordUnits regs ∧ b ∈ wordUnits regs ∧ a ≠ b ∧
      unitValue z a = .val lo ∧ unitValue z b = .val hi ∧ p = hi ++ lo

/-- One read of 64 bits is one of the placements in two units. -/
theorem Carries.read {regs : List (Nat × Nat)} {z : Regs} {i : Nat} {p : BitVec 64} (m : (64, i) ∈ regs)
    (e : z 64 i = .val p) : ∀ u, Carries u regs z p
  | .whole => ⟨i, m, e⟩
  | .words => by
    refine ⟨(64, i, 0), (64, i, 1), p.extractLsb' 0 32, p.extractLsb' 32 32, ?_, ?_, by simp, by simp [unitValue, e],
      by simp [unitValue, e], by bv_decide⟩
    all_goals exact List.mem_flatMap.2 ⟨_, m, by simp⟩

/-- The address `p + k` is not null, for each offset `k` and each pointer `p` that the inputs can have. Only a
counterexample states this. -/
def EntryContract.NotNull (c : EntryContract) (P : PointerPremise) (z : Regs) : Prop :=
  (∀ r ∈ c.defined, P.units.reads r.1 = true) ∧
  ∀ k ∈ P.all, ∀ p, Carries P.units c.defined z p → p + BitVec.ofNat 64 k ≠ 0

/-- One read of 64 bits is not null. -/
theorem EntryContract.NotNull.read {c : EntryContract} {P : PointerPremise} {z : Regs} {i : Nat}
    (h : EntryContract.NotNull c P z) (m : (64, i) ∈ c.defined) : z 64 i ≠ .val 0 := fun e =>
  h.2 0 (List.mem_cons_self ..) 0 (Carries.read m e _) (by simp)

def EntryContract.HoldsNotNull (c : EntryContract) (P : PointerPremise) (z : Regs) : Prop :=
  EntryContract.Holds c z ∧ EntryContract.NotNull c P z

/-- No address of `Carries` is null, for the kernel. -/
def placedB (regs : List (Nat × Nat)) (z : Regs) (k : Nat) : PointerUnits → Bool
  | .whole => regs.all fun r => r.1 != 64 || match z 64 r.2 with
      | .val p => p + BitVec.ofNat 64 k != 0
      | .poison => true
  | .words => (wordUnits regs).all fun a => (wordUnits regs).all fun b =>
      a == b || match unitValue z a, unitValue z b with
        | .val lo, .val hi => (hi ++ lo : BitVec 64) + BitVec.ofNat 64 k != 0
        | _, _ => true

theorem placedB_sound {regs : List (Nat × Nat)} {z : Regs} {k : Nat} {p : BitVec 64} :
    ∀ {u : PointerUnits}, placedB regs z k u = true → Carries u regs z p → p + BitVec.ofNat 64 k ≠ 0
  | .whole, h, ⟨_, m, e⟩ => by
    have h := List.all_eq_true.mp h _ m
    simpa [e] using h
  | .words, h, ⟨_, _, _, _, ma, mb, ne, ea, eb, e⟩ => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp h _ ma) _ mb
    subst e
    simpa [ea, eb, ne] using h

/-- `EntryContract.NotNull`, for the kernel. -/
def notNullB (regs : List (Nat × Nat)) (P : PointerPremise) (z : Regs) : Bool :=
  (regs.all fun r => P.units.reads r.1) && P.all.all fun k => placedB regs z k P.units

theorem EntryContract.notNull_of_check {c : EntryContract} {P : PointerPremise} {z : Regs}
    (h : notNullB c.defined P z = true) : EntryContract.NotNull c P z := by
  simp only [notNullB, Bool.and_eq_true] at h
  exact ⟨fun r m => List.all_eq_true.mp h.1 r m, fun k m _ => placedB_sound (List.all_eq_true.mp h.2 k m)⟩

theorem EntryContract.notNull_of_entryRegs (c : EntryContract) {P : PointerPremise} {xs : List (Nat × Nat × Nat)}
    (h : definedOnB c.defined xs = true) (n : notNullB c.defined P (entryRegs xs) = true) :
    EntryContract.HoldsNotNull c P (entryRegs xs) :=
  ⟨EntryContract.of_entryRegs c h, EntryContract.notNull_of_check n⟩

theorem EntryContract.notNull_of_values {c : EntryContract} {P : PointerPremise} {z : Regs}
    (h : (c.defined.all fun d => z d.1 d.2 != .poison) = true) (n : notNullB c.defined P z = true) :
    EntryContract.HoldsNotNull c P z :=
  ⟨EntryContract.of_values h, EntryContract.notNull_of_check n⟩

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
