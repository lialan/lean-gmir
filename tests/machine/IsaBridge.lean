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

open RjIsa.Decode (field ofWords wordAt inRanges b2i)
open RjIsa.Decode.Cdna5 RjIsa.Decode.Cdna5.Gen

/-- GFX1250 VOP2, opcode 37, VGPR selector 256 + src0. -/
def encoding (a : Add) : BitVec 32 :=
  BitVec.ofNat 32 (0x4a000100 + a.dst.val * 131072 + a.rhs.val * 512 + a.lhs.val)

private theorem fields (a : Add) :
    let w := (encoding a).toNat
    (148 ≤ field w 23 9 ∧ field w 23 9 ≤ 151) ∧ field w 25 6 = 37 ∧
    field w 0 9 = a.lhs.val + 256 ∧ field w 9 8 = a.rhs.val ∧ field w 17 8 = a.dst.val := by
  simp only [field, encoding, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := a.dst.isLt
  have := a.lhs.isLt
  have := a.rhs.isLt
  omega

private theorem topBits (a : Add) : tableEntry (encoding a).toNat = .cls 597 := by
  unfold tableEntry
  have h := (fields a).1
  generalize field (encoding a).toNat 23 9 = k at *
  have : k = 148 ∨ k = 149 ∨ k = 150 ∨ k = 151 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> rfl

private theorem oneWord (a : Add) : clsWords 597 (encoding a).toNat = 1 := by
  change 1 + ((famInfo .vop2).extra.eval (encoding a).toNat).toNat / 4 = 1
  conv => lhs; rhs; lhs; arg 1; arg 2; reduce
  simp +ground only [E.eval, (fields a).2.1, (fields a).2.2.1, inRanges, List.any_cons, List.any_nil,
    b2i, Bool.and_eq_true, Bool.or_eq_true]
  have := a.lhs.isLt
  simp +decide (disch := omega)
  split <;> split <;> omega

private def operands (dst lhs rhs : Nat) : St where
  slots := #[{ty := .OPR_VGPR, size := 32, val := dst, role := .dst},
             {ty := .OPR_SRC, size := 32, val := lhs, role := .src0},
             {ty := .OPR_VGPR, size := 32, val := rhs, role := .src1}]
  dst := [0]
  src := [1, 2]
  ndst := 1
  nsrc := 2

private theorem slots (a : Add) :
    construct 597 (encoding a).toNat = operands a.dst (a.lhs.val + 256) a.rhs := by
  let w := (encoding a).toNat
  have hg :
      ((E.f 0 9).inR [(255,255)]).holds w = false ∧
      ((E.f 0 9).inR [(254,254)]).holds w = false ∧
      ((E.f 0 9).inR [(250,250)]).holds w = false ∧
      (E.f 0 9).isDpp8.holds w = false := by
    simp [E.holds, E.eval, w, (fields a).2.2.1, inRanges, b2i]
    omega
  change runProg w 3 (progs.getD 142 #[]) = _
  unfold runProg
  rw [← Array.foldl_toList]
  conv => lhs; arg 3; reduce
  simp only [List.foldl_cons, List.foldl_nil, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2,
    Bool.false_eq_true, ↓reduceIte]
  change operands (field w 17 8) (field w 0 9) (field w 9 8) = _
  unfold w
  rw [(fields a).2.2.1, (fields a).2.2.2.1, (fields a).2.2.2.2]

private theorem checked (a : Add) :
    build gfx1250Features 597 (encoding a).toNat = .ok (operands a.dst (a.lhs.val + 256) a.rhs) := by
  let w := (encoding a).toNat
  have gate : factoryCheck .vop2 "v_add_nc_u32_e32" w (checks.getD 423 []) = .ok () := by
    conv => lhs; arg 4; reduce
    have valid : validateEncoding .vop2 "v_add_nc_u32_e32" w 3 1 = .ok () := by
      simp +ground [validateEncoding, FamInfo.get]
    simp only [factoryCheck, valid]
    simp [E.holds, E.eval, inRanges, b2i, w, (fields a).2.2.1]
    simp [show ¬ ((a.lhs.val : Int) + 256 ≤ 250) by omega]
    rfl
  have noErr : operandError (operands a.dst (a.lhs.val + 256) a.rhs) = none := by
    simp [operandError, operands, Opnd.err]
    conv => pattern (selector OprType.OPR_SRC).valid; reduce
    conv => pattern (selector OprType.OPR_VGPR).valid; reduce
    conv => pattern (selector OprType.OPR_VGPR).valid; reduce
    simp [inRanges]
    have := a.lhs.isLt
    have := a.rhs.isLt
    have := a.dst.isLt
    omega
  change (match factoryCheck .vop2 "v_add_nc_u32_e32" w (checks.getD 423 []) with
    | .error e => Except.error e
    | .ok () => finish gfx1250Features (construct 597 (encoding a).toNat)) = _
  rw [gate, slots]
  simp [finish, noErr, show (operands a.dst (a.lhs.val + 256) a.rhs).feat = 0 from rfl]

private theorem decodeAdd (a : Add) :
    decodeWindow gfx1250Features #[encoding a] = .ok (⟨597, #[encoding a]⟩, 1) := by
  have cl : classify (encoding a).toNat 0 0 0 = .ok 597 := by
    unfold classify
    rw [topBits]
  unfold decodeWindow
  simp only [show (#[encoding a]).size = 1 from rfl, Nat.one_ne_zero, ↓reduceIte]
  rw [show classify (wordAt #[encoding a] 0) (wordAt #[encoding a] 1)
        (wordAt #[encoding a] 2) (wordAt #[encoding a] 3) = .ok 597 from cl]
  have sz : clsWords 597 (ofWords (#[encoding a].toList.take (baseWords 597))) = 1 := oneWord a
  have ok : build gfx1250Features 597 (ofWords (#[encoding a].toList.take 1)) =
      .ok (operands a.dst (a.lhs.val + 256) a.rhs) := checked a
  simp only [sz, ok]
  rfl

/-- Every register triple selects the unmodified binary body, including aliases. -/
theorem decoded (b : BitVec 64) (a : Add) :
    InstOk b #[encoding a] 0 1 (wBinary a.dst.val addNc (.vgpr a.lhs.val) (.vgpr a.rhs.val)) := by
  have h : (DecodedInst.mk 597 #[encoding a]).state =
      operands a.dst (a.lhs.val + 256) a.rhs := slots a
  let spec := Exec.Families.Cdna5.Gen.VintAlu.c597
  have plain : Exec.Hand.Cdna5.Dpp.isModifierPath ⟨597, #[encoding a]⟩ = false := by
    change Exec.Hand.Cdna5.isDppSrc0 (field (encoding a).toNat 0 9) = false
    simp [Exec.Hand.Cdna5.isDppSrc0, (fields a).2.2.1]
    <;> omega
  have own (r : Fin 256) : Operand.ownsVgpr WaveConfig.gfx1250Full r 1 = true := by
    change (RegAllocation.mk 0 1024).contains r 1 = true
    simp [RegAllocation.contains]
    <;> omega
  have ev (n : Nat) (hn : n ≤ 511) : Operand.evOfInt n = n := by
    unfold Operand.evOfInt
    omega
  refine instOk_binary (d := ⟨597, #[encoding a]⟩)
    (f := (Exec.Table.forms5 597).get (by decide)) (bd := Exec.Hand.Cdna5.Vint.specBody spec)
    (name := spec.entry)
    (dst := Operand.Cdna5.Opnd.ofDecoded {ty := .OPR_VGPR, size := 32, val := a.dst.val, role := .dst})
    (a := Operand.Cdna5.Opnd.ofDecoded {ty := .OPR_SRC, size := 32, val := ↑(a.lhs.val + 256), role := .src0})
    (c := Operand.Cdna5.Opnd.ofDecoded {ty := .OPR_VGPR, size := 32, val := a.rhs.val, role := .src1})
    (by change PlainAlu 597 = true; decide) (by simp) (by simp)
    (decodeAdd a) rfl (Option.some_get _).symm (by rfl) (by rfl) mirrorB_add ?_ ?_ (srcIs_reg ?_) (srcIs_reg ?_)
  · rw [Verify.Cdna5Vint.specBody_off_modifier _ _ _ plain]
    unfold Step.Cdna5.instOfDecoded Operand.Cdna5.srcOperands Operand.Cdna5.dstOperands
      DecodedInst.srcs DecodedInst.dsts
    rw [h]
    rfl
  · change (if Operand.ownsVgpr WaveConfig.gfx1250Full (Operand.evOfInt a.dst.val) 1 then
        some (Operand.evOfInt a.dst.val) else none) = _
    rw [ev _ (by omega), own]
    rfl
  · have offset : Operand.Cdna5.staticVgprOffset .src (Operand.evOfInt (a.lhs.val + 256 : Nat)) =
        some a.lhs.val := by
      rw [ev _ (by omega)]
      change (if (decide (256 ≤ a.lhs.val + 256) && decide (a.lhs.val + 256 ≤ 511)) then
          some (a.lhs.val + 256 - 256) else none) = _
      simp
      omega
    unfold srcK?
    have v : vgprOf? (Operand.Cdna5.Opnd.ofDecoded
        {ty := .OPR_SRC, size := 32, val := ↑(a.lhs.val + 256), role := .src0}) = some a.lhs.val := by
      change (match Operand.Cdna5.staticVgprOffset .src (Operand.evOfInt (a.lhs.val + 256 : Nat)) with
        | some r => if Operand.ownsVgpr WaveConfig.gfx1250Full r 1 then some r else none
        | none => none) = _
      simp only [offset, own, ↓reduceIte]
    rw [v]
  · unfold srcK?
    have v : vgprOf? (Operand.Cdna5.Opnd.ofDecoded
        {ty := .OPR_VGPR, size := 32, val := a.rhs.val, role := .src1}) = some a.rhs.val := by
      change (if Operand.ownsVgpr WaveConfig.gfx1250Full (Operand.evOfInt a.rhs.val) 1 then
          some (Operand.evOfInt a.rhs.val) else none) = _
      rw [ev _ (by omega), own]
      rfl
    rw [v]

def code := #[0x4a040300#32]

theorem captured (b : BitVec 64) :
    InstOk b code 0 1 (wBinary 2 addNc (.vgpr 0) (.vgpr 1)) :=
  decoded b ⟨2, 0, 1⟩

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
theorem lowering (a : Add) (m : RegisterMapping) (src : Source) (s : Wave) (ready : Ready s)
    (mem : Memory) (entry : Entry m (src, project mem s)) :
    ∃ t, (aluMachine WaveConfig.gfx1250Full).step s.pc #[encoding a] s = .next t ∧
      Exit m a (gAdd m a src) (project mem t, mem) := by
  obtain ⟨t, step, post⟩ := issueAgrees s ready mem a #[encoding a] (decoded s.pc a)
  refine ⟨t, step, ?_⟩
  rw [post]
  exact add_related m _ entry.2

open Lean in
run_cmd do
  for name in [``decoded, ``captured, ``issueAgrees, ``everyMask, ``lowering] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"
    logInfo m!"{name} {axioms}"

end MachineIsa
