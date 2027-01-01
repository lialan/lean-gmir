import GMIR.AMDGPUScan
import Lean.Util.CollectAxioms
import RjIsa.Logic.Cdna5.Auto.SaluLanes
import RjIsa.Exec.Families.Cdna5.Gen.Salu

/-! Defined value comparison with the gfx1250 scalar arithmetic entries.
This does not select an encoding or model a hardware wave. -/
namespace ScanBridge
open GMIR.AMDGPUGMIR RjIsa RjIsa.Logic.Cdna5.Auto RjIsa.Exec.Gen.Cdna5.Salu

theorem bits (low : Bool) (x : BitVec w) :
    scan low (.val x) = .val (RjArith.Int.bitCountZero low x) := rfl

def frame (x : BitVec w) : RjArith.Frame :=
  .complete WaveConfig.gfx1250Full.arithmeticFlags (some 0) none
    [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord x)]

def matchesScan (entry : RjArith.Mirror) (low : Bool) (x : BitVec w) : Prop :=
  ∃ d, scan low (.val x) = .val d ∧
    entry (frame x) = .ok (RjArith.Scalar.out [.mask "d" d])

theorem high32 (x : BitVec 32) : matchesScan sClzI32U32Sop1.mirror false x :=
  ⟨_, bits false x, mirrorS_s_clz_i32_u32 x 0 false⟩

theorem low32 (x : BitVec 32) : matchesScan sCtzI32B32Sop1.mirror true x :=
  ⟨_, bits true x, mirrorS_s_ctz_i32_b32 x 0 false⟩

theorem high64 (x : BitVec 64) : matchesScan sClzI32U64Sop1.mirror false x := by
  refine ⟨_, bits false x, ?_⟩
  change RjArith.Api.rj_arith_s_clz_i32_u64 _ = _
  rw [frame, RjArith.Api.rj_arith_s_clz_i32_u64_eq]
  rfl

theorem low64 (x : BitVec 64) : matchesScan sCtzI32B64Sop1.mirror true x := by
  refine ⟨_, bits true x, ?_⟩
  change RjArith.Api.rj_arith_s_ctz_i32_b64 _ = _
  rw [frame, RjArith.Api.rj_arith_s_ctz_i32_b64_eq]
  rfl

/-- llvm.amdgcn.sffbh for all inputs: V_FFBH_I32 in each lane, and S_FLBIT_I32. -/
theorem sign (x : BitVec 32) : signScan (.val x) = .val (RjArith.Scalar.clsI32 x) := by
  have top : x >>> 31 = if x.msb then 1#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
    split <;> simp_all <;> omega
  have e : foldSign x = x ^^^ ((0 : BitVec 32) - (x >>> 31)) := by
    rw [top, foldSign]
    cases x.msb
    · simp
    · exact (BitVec.xor_allOnes (x := x)).symm
  change GMIR.Value.val _ = GMIR.Value.val _
  rw [e]
  rfl

theorem signLane (x b : BitVec 32) (lane : Nat) :
    signScan (.val x) = .val (RjArith.Int.bitCountLane .sign x b lane) := sign x

theorem sign32 (x : BitVec 32) :
    ∃ d, signScan (.val x) = .val d ∧ sClsI32Sop1.mirror (frame x) = .ok (RjArith.Scalar.out [.mask "d" d]) :=
  ⟨_, sign x, mirrorS_s_cls_i32 x 0 false⟩

open Lean in
run_cmd do
  for name in [``high32, ``low32, ``high64, ``low64, ``sign, ``signLane, ``sign32] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "untrusted axiom {ax} in {name}"

end ScanBridge
