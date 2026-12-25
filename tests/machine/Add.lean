import GMIR.Machine.Selected
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace MachineAdd
open GMIR.Bridge GMIR.Machine

/-- The capture copies v0 and v1 to %0 and %1. Reserve %10 for the result.
All other logical IDs here name the old physical frame. -/
def abi : RegisterMapping where
  input r := if r.val < 2 then r.val else r.val + 11
  result := 10
  distinct := by
    intro r t h
    apply Fin.ext
    split at h <;> split at h <;> omega
  fresh := by intro r; split <;> omega

def inst : Add := ⟨2, 0, 1⟩

example : resolve "gfx1250" 32 "V_ADD_U32_e32" (some inst) = .ok inst := rfl
example : (resolve "gfx1250" 32 "V_ADD_U32_e32" none).toOption = none := rfl
example : (resolve "gfx1250" 32 "V_ADDC_U32_e32" (some inst)).toOption = none := rfl
example : (resolve "gfx1250" 64 "V_ADD_U32_e32" (some inst)).toOption = none := rfl

theorem captured : Refines abi inst inst.run := add_refines abi inst

theorem renamed : Preserves 3 4 (chain inst 3) (chain inst 4) :=
  rename inst 3 4 (by unfold Scratch; decide) (by unfold Scratch; decide)

/-- A shared defined entry with only lane 0 active. v1 contains one.
Thus the sum differs from both the old v2 and twice v0. -/
def source : Source where
  regs _ _ i := .val (if i = 1 then 1 else 0)
  memory := ⟨fun _ _ => .val 0, fun _ _ => 0⟩
  control := ⟨fun _ => 0, 1, 0, false, 0, 0⟩

def target : State where
  vgpr r _ := if abi.input r = 1 then 1 else 0
  memory := ⟨fun _ _ => 0, fun _ _ => 0⟩
  control := source.control

theorem legal : Entry abi (source, target) :=
  ⟨(by intro r l e; cases e), ⟨fun _ _ => rfl, ⟨rfl, fun _ _ => rfl⟩, rfl⟩⟩

theorem wrongOperand : ¬ Refines abi inst (Add.run ⟨2, 0, 0⟩) := by
  intro h
  have bad := ((block_iff _ _ _ _ _ _).mp h _ legal).1.regs 2 0
  exact (by decide : (1#32) ≠ 0) bad

def overwriteInactive (s : State) : State :=
  let t := inst.run s
  { t with vgpr := fun r l => if r = inst.dst then s.vgpr inst.lhs l + s.vgpr inst.rhs l
                              else t.vgpr r l }

theorem changedInactive : ¬ Refines abi inst overwriteInactive := by
  intro h
  have bad := ((block_iff _ _ _ _ _ _).mp h _ legal).1.regs 2 1
  exact (by decide : (0#32) ≠ 1) bad

def clobber (s : State) : State :=
  let t := inst.run s
  { t with control := { t.control with scc := true } }

theorem extraClobber : ¬ Refines abi inst clobber := by
  intro h
  have bad := ((block_iff _ _ _ _ _ _).mp h _ legal).1.control
  exact Bool.false_ne_true (congrArg Control.scc bad)

def overwriteMemory (s : State) : State :=
  { inst.run s with memory := { s.memory with bytes := fun _ _ => 1 } }

theorem memoryClobber : ¬ Refines abi inst overwriteMemory := by
  intro h
  have same := ((block_iff _ _ _ _ _ _).mp h _ legal).2
  exact (by decide : (1#8) ≠ 0) (congrArg (fun m : Memory => m.bytes 0 0) same)

def overwriteRegister (s : State) : State :=
  { inst.run s with vgpr := fun r l => if r = 3 then 1 else (inst.run s).vgpr r l }

theorem registerClobber : ¬ Refines abi inst overwriteRegister := by
  intro h
  have bad := ((block_iff _ _ _ _ _ _).mp h _ legal).1.regs 3 0
  exact (by decide : (0#32) ≠ 1) bad

/-- The second real add reads v1 instead of v0. The visible result becomes two. -/
def wrongChain (s : State) := Add.run ⟨2, 4, 1⟩ (Add.run ⟨4, 0, 1⟩ s)

theorem wrongOutput : ¬ Preserves 3 4 (chain inst 3) wrongChain := by
  intro h
  have bad := ((block_iff _ _ _ _ _ _).mp h target trivial).regs 2 (by decide) (by decide)
  exact (by decide : (1#32) ≠ 2) (congrFun bad 0)

open Lean in
run_cmd do
  for name in [``Add.active, ``Add.inactive, ``Add.frame, ``gAdd_expr, ``coverage, ``targetCoverage, ``inhabitedEntry,
      ``Selected.sourceStep, ``Selected.renameResult, ``Selected.renameSwap, ``Selected.lowerSwap,
      ``Selected.flaggedStep, ``Selected.flaggedSource_eq, ``Selected.retainFlags,
      ``Selected.lowerFlags, ``Selected.lowerFlagsSwap, ``memoryClobber, ``registerClobber,
      ``Selected.source_eq, ``Selected.lower, ``Selected.wrongLowering, ``Selected.preserve, ``Selected.wrong,
      ``captured, ``renamed, ``wrongOperand, ``changedInactive, ``extraClobber, ``wrongOutput] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"

end MachineAdd
