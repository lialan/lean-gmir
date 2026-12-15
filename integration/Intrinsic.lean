import AMDGCN
import GMIR.FloatingFold
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace AMDGCN
open GMIR

variable {w : Nat}

def low24 (signed : Bool) (x : BitVec 32) : Value w :=
  resizeVal signed (resizeVal false (.val x) : Value 24)

theorem mul24 (signed : Bool) (x y : BitVec 32) (width : w = 32 ∨ w = 64) :
    let op := if signed then "mul.i24" else "mul.u24"
    supports op w [32,32] = true ∧
      (eval op w [32,32] [x.toNat,y.toNat]).map Value.val =
        .ok (Op.mul.eval (low24 signed x) (low24 signed y)) := by
  cases signed <;> rcases width with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- AMDGPU masks both controls and clips the field at the top bit.
    The zero-size case is separate from generic bitfield extraction. -/
theorem bfe (signed : Bool) (x : BitVec w) (o n : BitVec 32) (width : w = 32 ∨ w = 64) :
    let op := if signed then "sbfe" else "ubfe"
    let offset := o.toNat % w
    let size := min (n.toNat % w) (w - offset)
    supports op w [w,32,32] = true ∧
      (eval op w [w,32,32] [x.toNat,o.toNat,n.toNat]).map Value.val =
        .ok (if size == 0 then .val 0 else bitField signed offset size (.val x)) := by
  intro op offset size
  constructor
  · cases signed <;> rcases width with rfl | rfl <;> rfl
  have field : BitVec.ofNat size (x.toNat >>> offset) = (x >>> offset).setWidth size := by
    apply BitVec.eq_of_toNat_eq
    simp
  dsimp [offset, size] at field ⊢
  cases signed <;> simp [op, eval, bitField, field] <;> split <;> rfl

theorem classTest (x : BitVec w) (mask : BitVec 32) (width : FPBits.supported w) :
    supports "class" 1 [w,32] = true ∧
      (eval "class" 1 [w,32] [x.toNat,mask.toNat]).map Value.val =
        .ok (FPBits.classify mask.toNat (.val x)) := by
  refine ⟨width, ?_⟩
  simp only [eval, FPBits.classify, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases (FPBits.classBit x &&& mask.toNat != 0) <;> rfl

theorem nibble (x : BitVec 32) :
    supports "cvt.off.f32.i4" 32 [32] = true ∧
      (eval "cvt.off.f32.i4" 32 [32] [x.toNat]).map (fun v => (v, 0)) =
        .ok (FloatingFold.ldexp 1 (fromInteger 32 (x.setWidth 4).toInt) (-4)) := by
  have h : ∀ n : BitVec 4,
      ((if n.toInt == 0 then 0 else fromInteger 32 n.toInt - BitVec.ofNat 32 (4 * 2^23)), 0) =
        FloatingFold.ldexp 1 (fromInteger 32 n.toInt) (-4) := by decide +kernel
  exact ⟨rfl, congrArg Except.ok (h (x.setWidth 4))⟩

open Lean in
run_cmd do
  for name in [``mul24, ``bfe, ``classTest, ``nibble] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end AMDGCN
