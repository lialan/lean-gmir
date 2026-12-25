import GMIR.FPIntegral
import RjIsa.State.Access
import RjArith.Amdgpu.Math.Models
import RjArith.Amdgpu.Fp.Select
import RjArith.Amdgpu.Modifiers

/-! Isolated dependency check. No external package enters GMIR or a replay proof. -/

namespace DroundBridge
open GMIR RjIsa RjArith.Amdgpu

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

theorem dx10NaN :
    FPIntegral.saturate .gfx1250 .single 0xffc00005 =
      (clampF32Bits 0xffc00005 false).toNat := by decide +kernel

end DroundBridge
