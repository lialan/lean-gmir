import GMIR.AMDGPUUByte
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RjIsa.Exec.Families.Cdna5.Gen.Vfp0

/-! Isolated comparison of the four gfx1250 VOP1 arithmetic entries.
Only the value of an active lane, after routing, is a GMIR observation. -/
namespace UByteBridge
open GMIR.AMDGPUGMIR RjIsa RjArith RjArith.Amdgpu RjArith.Amdgpu.Conversion

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem encodings : ∀ n : Fin 256,
    GMIR.fromInteger 32 n.val = exactF32 false n.val 0 := by decide +kernel

theorem lane (k : Fin 4) (x : BitVec 32) :
    ubyte k (.val x) = .val (aluOutput (exactF32 false ((x >>> (8 * k.val)) &&& 255).toNat 0) 0) := by
  rw [ubyte, encodings ⟨(selectedByte k x).toNat, Nat.lt_succ_of_le (byte_bound k x)⟩]
  rfl

/-- Instantiate the arithmetic kernel called by the ISA mirror with no modifiers. -/
theorem kernel (k : Fin 4) (d a : Vgpr 32) :
    cvtByteW32 .gfx12 (.ubyte k.val) WaveConfig.gfx1250Full.arithmeticFlags 0 0xffffffff d a =
      .ok ⟨#v[Vgpr.mapExec 0xffffffff d fun i =>
        GMIR.fromInteger 32 (selectedByte k a[i]).toNat], 0xffffffff⟩ := by
  have eq (i : Fin 32) := GMIR.Value.val.inj (show
      GMIR.Value.val (GMIR.fromInteger 32 (selectedByte k a[i]).toNat) = _ from lane k a[i])
  simp only [eq]
  rfl

def entry : Fin 4 → Mirror
  | 0 => Api.rj_arith_v_cvt_f32_ubyte0_w32_gfx12
  | 1 => Api.rj_arith_v_cvt_f32_ubyte1_w32_gfx12
  | 2 => Api.rj_arith_v_cvt_f32_ubyte2_w32_gfx12
  | 3 => Api.rj_arith_v_cvt_f32_ubyte3_w32_gfx12

theorem dispatch (k : Fin 4) (f : Frame) :
    entry k f = (do
      let inst ← f.instructionFlags
      let exec ← f.exec 32
      let d ← f.vgpr "d" 32
      let a ← f.vgpr "a" 32
      Api.ConversionBasic.out f exec .f32 [0] false (fun _ => true) none
        fun flags mask => cvtByteW32 .gfx12 (.ubyte k.val) flags inst mask d a) := by
  match k with
  | 0 | 1 | 2 | 3 => rfl

open RjIsa.Operand (getCell)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp
open RjIsa.Glue.Cdna5.Vfp RjIsa.Exec.Gen.Cdna5.Vfp
open RjIsa.Glue.Vfp (modeIeee modeDenormF32)

def body (k : Fin 4) (c : WaveConfig) (i : Inst) (_ : RjIsa.Exec.Cdna5.Dpp.Ctx) (ss : List Src) : Body :=
  liftRd (getCell .mode) >>= fun m =>
  let flags := if modeIeee m then c.arithmeticFlags ||| fpIeeeMode else c.arithmeticFlags
  let flags := if modeDenormF32 m &&& 2 == 0 then flags ||| fpFlushOutputDenormals else flags
  let name := "rj_arith_v_cvt_f32_ubyte" ++ toString k.val ++ "_w32_gfx12"
  unary32 c ⟨name, entry k⟩ flags 0 (opnd i.dsts 0) (srcAt ss 0) (1 <<< k.val) 15

theorem bindings :
    vCvtF32Ubyte0Vop1 = body 0 ∧ vCvtF32Ubyte1Vop1 = body 1 ∧
    vCvtF32Ubyte2Vop1 = body 2 ∧ vCvtF32Ubyte3Vop1 = body 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

open Lean in
run_cmd do
  for name in [``lane, ``kernel, ``dispatch, ``bindings, ``exact_byte, ``positive_zero, ``unselected, ``anyext_byte,
               ``ubyte_poison, ``ubyte_steps, ``shift_zero, ``high_mask, ``mask_twice, ``disjoint_choice] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end UByteBridge
