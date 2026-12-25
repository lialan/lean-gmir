import GMIR.Bridge.GMIRToMachine
import Lean.Util.CollectAxioms
import RjIsa.Logic.Cdna5.Auto.Tactic

/-! Isolated dependency check for the LLVM encoding captured by test_machine_add.
Use the full gfx1250 register allocation. Memory is framed outside the ALU machine. -/

namespace MachineIsa
open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open GMIR.Machine

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Wave := WaveState WaveConfig.gfx1250Full

def project (mem : Memory) (s : Wave) : State where
  vgpr r l := s.readCell (.vgpr r.val l.val)
  memory := mem
  control := {
    sgpr := fun i => s.readCell (.sgpr i.val)
    execMask := (execOf s).setWidth 32
    vcc := s.readCell .vccLo
    scc := (s.readCell .status).getLsbD 0
    pc := s.pc
    fpMode := s.readCell .mode }

def code := #[0x4a040300#32]

/-- Decode the actual word and check the locked body, including its write set. -/
theorem decoded (b : BitVec 64) :
    InstOk b code 0 1 (wBinary 2 addNc (.vgpr 0) (.vgpr 1)) :=
  instOk_binary (d := { cls := 597, words := code }) (by decide) (by decide) (by decide)
    (by rfl) rfl rfl rfl rfl mirrorB_add (by body_rfl) rfl (srcIs_reg (by decide))
    (srcIs_reg (by decide))

/-- The actual ALU issue agrees with the local transition on the entire projection. -/
theorem issueAgrees (s : Wave) (ready : Ready s) (mem : Memory) (a : Add)
    (words : Array (BitVec 32))
    (ok : InstOk s.pc words 0 1 (wBinary a.dst.val addNc (.vgpr a.lhs.val) (.vgpr a.rhs.val))) :
    ∃ t, (aluMachine WaveConfig.gfx1250Full).step s.pc words s = .next t ∧
      project mem t = Add.run a (project mem s) := by
  obtain ⟨plain, step⟩ := ok.2 s ready (by simp)
  refine ⟨_, step, ?_⟩
  let ws := wBinary a.dst.val addNc (.vgpr a.lhs.val) (.vgpr a.rhs.val) s
  have keep (x : Cell) (lo : x ≠ .pcLo) (hi : x ≠ .pcHi) (nv : ∀ r l, x ≠ .vgpr r l) :
      (issuePost s ws 1).readCell x = s.readCell x := by
    rw [readCell_issuePost_eq s ws 1 lo hi]
    exact cellAfter_vWrites_other _ _ _ nv _ _
  have scalar : (fun i : Fin 102 => (issuePost s ws 1).readCell (.sgpr i.val)) =
      fun i => s.readCell (.sgpr i.val) :=
    funext fun _ => keep _ (by simp) (by simp) (by simp)
  unfold ws at keep scalar
  simp only [project, Add.run, Control.fallThrough, execOf_post' 1 plain, issuePost_pc,
    keep .vccLo (by simp) (by simp) (by simp), keep .status (by simp) (by simp) (by simp),
    keep .mode (by simp) (by simp) (by simp), scalar]
  congr 1
  funext r l
  rw [readCell_issuePost_eq _ _ _ (by simp) (by simp)]
  unfold wBinary
  rw [cellAfter_vWrites_range _ _ _ _ _ (by have := a.dst.isLt; omega)]
  simp only [srcV, addNc_eq, Control.active, BitVec.getLsbD_setWidth, l.isLt, true_and,
    decide_true, Bool.true_and, Fin.ext_iff, eq_comm (a := a.dst.val) (b := r.val)]
  <;> rfl

/-- The ISA side admits every Wave32 mask, including the empty mask. -/
theorem everyMask (mask : BitVec 32) (mem : Memory) :
    ∃ s : Wave, Ready s ∧ (project mem s).control.execMask = mask := by
  let s : Wave := { WaveState.dispatchRaw WaveConfig.gfx1250Full default 0 with
                      exec := mask.setWidth 64 }
  refine ⟨s, ⟨?_, ?_, ?_, rfl⟩, ?_⟩
  · change Step.issuable (WaveState.dispatchRaw WaveConfig.gfx1250Full default 0) = true
    decide +kernel
  · change vgprMsbOfMode 0 = 0
    decide
  · intro l h
    rw [execOf_eq, BitVec.getLsbD_and, Bool.and_eq_true] at h
    change (WaveConfig.gfx1250Full.laneMask &&& WaveConfig.gfx1250Full.laneMask).getLsbD l = true
    rw [BitVec.and_self]
    exact h.2
  · change (execOf s).setWidth 32 = mask
    rw [execOf_eq]
    change (pack (hi32 (mask.setWidth 64)) (lo32 (mask.setWidth 64)) &&& 0xffffffff#64).setWidth 32 = mask
    unfold pack hi32 lo32
    bv_decide

open GMIR.Bridge in
theorem lowering (m : RegisterMapping) (src : Source) (s : Wave) (ready : Ready s)
    (mem : Memory) (entry : Entry m (src, project mem s)) :
    ∃ t, (aluMachine WaveConfig.gfx1250Full).step s.pc code s = .next t ∧
      Exit m ⟨2, 0, 1⟩ (gAdd m ⟨2, 0, 1⟩ src) (project mem t, mem) := by
  obtain ⟨t, step, post⟩ := issueAgrees s ready mem ⟨2, 0, 1⟩ code (decoded s.pc)
  refine ⟨t, step, ?_⟩
  rw [post]
  exact add_related m _ entry.2

open Lean in
run_cmd do
  for name in [``issueAgrees, ``everyMask, ``lowering] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"

end MachineIsa
