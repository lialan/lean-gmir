import GMIR.FPIntegral
import RjIsa.State.Access
import RjArith.Amdgpu.Math.Models
import RjArith.Amdgpu.Fp.Select
import RjArith.Amdgpu.Modifiers

/-! Isolated dependency check. No external package enters GMIR or a replay proof. -/

namespace DroundBridge
open GMIR RjIsa RjArith RjArith.Amdgpu

theorem modeBits {c : WaveConfig} (s : WaveState c) :
    AMDGPUFPMode.decode s.mode = ⟨s.ieeeMode, s.dx10Clamp⟩ := rfl

theorem positiveTie :
    FPIntegral.integral 2 .single 0x40200000 =
      some (Math.roundIntegralBits .ceil false 0x40200000 false).toNat ∧
    FPIntegral.integral 1 .single 0x40200000 =
      some (Math.roundIntegralBits .nearest false 0x40200000 false).toNat := by decide +kernel

theorem negativeFraction :
    FPIntegral.integral 3 .single 0xbe800000 =
      some (Math.roundIntegralBits .floor false 0xbe800000 false).toNat ∧
    FPIntegral.integral 0 .single 0xbe800000 =
      some (Math.roundIntegralBits .trunc false 0xbe800000 false).toNat := by decide +kernel

theorem flushBeforeCeil :
    FPIntegral.value .ceil false .preserveSign .ieee .half 1 0 0 =
      some (Math.roundIntegralBits .ceil true 1 true).toNat := by decide +kernel

theorem signalingFirst :
    FPIntegral.median .gfx1250 false .single 0x7f800001 0 0x3f800000 =
      (Fp.Minmax3.medianLegacy.select true 0x7f800001 0 0x3f800000).toNat ∧
    FPIntegral.median .gfx1250 true .single 0x7f800001 0 0x3f800000 =
      (Fp.Minmax3.medianNum.select true 0x7f800001 0 0x3f800000).toNat := by decide +kernel

theorem selectionFormats :
    let guest := GuestFp.ofFlags fpIeeeMode
    FPIntegral.median .gfx1250 true .half 0 0x3c00 0x4000 =
      (Fp.minmax3LaneF16 .medianNum guest 0 0 0x3c00 0x4000).toNat ∧
    FPIntegral.saturate .gfx1250 .half 0x4000 =
      (selectionOutput .f16 0x4000 aluClamp guest).toNat ∧
    FPIntegral.saturate .gfx1250 .double 0x4000000000000000 =
      (selectionOutput .f64 0x4000000000000000 aluClamp guest).toNat := by decide +kernel

theorem dx10NaN :
    FPIntegral.saturate .gfx1250 .single 0xffc00005 =
      (clampF32Bits 0xffc00005 false).toNat := by decide +kernel

/-- Selection reads the least subnormal unchanged under output-only flushing.
CLAMP uses the clamped maximum of two copies of its input. -/
theorem outputOnly :
    let guest := GuestFp.ofFlags (fpIeeeMode ||| fpFlushOutputDenormals)
    FPIntegral.value (.med3 .gfx1250) false .ieee .preserveSign .single 1 0 0x3f800000 =
      some (Fp.minmax3LaneF32 .medianLegacy guest 0 1 0 0x3f800000).toNat ∧
    FPIntegral.value (.med3 .gfx1250) true .ieee .preserveSign .single 1 0 0x3f800000 =
      some (Fp.minmax3LaneF32 .medianNum guest 0 1 0 0x3f800000).toNat ∧
    FPIntegral.value (.clamp .gfx1250) false .ieee .preserveSign .single 1 1 1 =
      some (Fp.looseLane .maxNum guest aluClamp 1 1).toNat := by decide +kernel

theorem inputOnly :
    let guest := GuestFp.ofFlags (fpIeeeMode ||| fpFlushInputDenormals)
    FPIntegral.value (.med3 .gfx1250) true .preserveSign .ieee .single 1 0 0x3f800000 =
      some (Fp.minmax3LaneF32 .medianNum guest 0 1 0 0x3f800000).toNat ∧
    FPIntegral.value (.clamp .gfx1250) false .preserveSign .ieee .single 1 1 1 =
      some (Fp.looseLane .maxNum guest aluClamp 1 1).toNat := by decide +kernel

end DroundBridge
