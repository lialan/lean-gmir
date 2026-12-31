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

/-- The high word of the 64-bit product, including sign extension. -/
theorem mulHigh24 (signed : Bool) (x y : BitVec 32) :
    let op := if signed then "mulhi.i24" else "mulhi.u24"
    supports op 32 [32,32] = true ∧
      (eval op 32 [32,32] [x.toNat,y.toNat]).map Value.val =
        .ok (extractBits 32 (mulLow24 signed (.val x) (.val y) : Value 64)) := by
  cases signed <;> exact ⟨rfl, rfl⟩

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

open GMIR.FloatingFold

private theorem normalized (m f b : Nat) (nz : m ≠ 0) :
    let h := 2^f
    let e := m / h
    let k := if e == 0 then f - m.log2 else 0
    let n := if m < h then m else (h + m % h) <<< (e - 1)
    (m <<< k) % h = (n <<< f >>> n.log2) - h ∧
      (max e 1 : Nat) + 1 - (b : Int) - k = (n.log2 : Int) + 2 - b - f := by
  intro h e k n
  have hp : 0 < h := Nat.pow_pos (by decide)
  by_cases sub : m < h
  · have lt := (Nat.log2_lt nz).mpr (show m < 2^f from sub)
    have he : e = 0 := Nat.div_eq_of_lt sub
    have hk : k = f - m.log2 := by simp [k,he]
    have hn : n = m := ite_eq_left sub
    have bounds : h ≤ m <<< k ∧ m <<< k < h + h := by
      have hl := (Nat.log2_eq_iff nz).mp rfl
      rw [Nat.shiftLeft_eq]
      have eq : h = 2^m.log2 * 2^k := by rw [← Nat.pow_add, show m.log2 + k = f by omega]
      rw [eq, ← Nat.add_mul]
      rw [Nat.pow_succ] at hl
      exact ⟨Nat.mul_le_mul_right _ hl.1, Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))⟩
    rw [hn, show m <<< f = m <<< k <<< m.log2 by rw [← Nat.shiftLeft_add, show k + m.log2 = f by omega],
        Nat.shiftLeft_shiftRight, Nat.mod_eq_sub_mod bounds.1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : 0 < e := Nat.div_pos (by omega) hp
    have hk : k = 0 := ite_eq_right (by simp; omega)
    have hn : n = (h + m % h) <<< (e-1) := ite_eq_right sub
    have rem := Nat.mod_lt m hp
    have log : n.log2 = f + (e-1) := by
      rw [hn, Nat.shiftLeft_eq]
      apply (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))))).mpr
      rw [Nat.pow_succ, Nat.pow_add]
      change h * _ ≤ _ ∧ _ < h * _ * 2
      rw [Nat.mul_right_comm h _ 2]
      exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))⟩
    rw [hk, Nat.shiftLeft_zero, log, hn, Nat.add_comm f, ← Nat.shiftLeft_add, Nat.shiftLeft_shiftRight]
    omega

/-- Normalize the exact magnitude in least-subnormal units. The leading one
    in the normalized significand is implicit in the encoded mantissa. -/
def parts (x : BitVec w) : BitVec w × Int :=
  let m := FPBits.magnitude x
  let f := fraction w
  let b := 2^(w-f-2) - 1
  let n := units x
  if m == 0 || m == infinity w then (x, 0)
  else if m > infinity w then (quiet x, 0)
  else (BitVec.ofNat w (x.toNat - m + (b-1)*hidden w + ((n <<< f >>> n.log2) - hidden w)),
        (n.log2 : Int) + 2 - b - f)

theorem splitParts (x : BitVec w) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    splitFP x = parts x := by
  let m := FPBits.magnitude x
  let f := fraction w
  let b := 2^(w-f-2) - 1
  have special : m / hidden w = 2*b+1 ↔ m ≥ infinity w := by
    have hm : m < 2^(w-1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rcases width with rfl | rfl | rfl <;> simp [hidden, infinity, b, f, fraction] <;> omega
  have exactInf (hi : m ≥ infinity w) : m % hidden w = 0 ↔ m = infinity w := by
    have hm : m < 2^(w-1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rcases width with rfl | rfl | rfl <;> simp [hidden, infinity, fraction] at hi ⊢ <;> omega
  have quietBit : 2^(f-1) = hidden w / 2 := by
    rcases width with rfl | rfl | rfl <;> rfl
  unfold splitFP parts
  simp only [Id.run, pure, beq_iff_eq, Bool.or_eq_true]
  rw [show (if w = 16 then 10 else if w = 32 then 23 else 52) = f by simp [f, fraction],
      show 2^f = hidden w by rfl, show FPBits.magnitude x = m by rfl,
      show 2^(w-f-2)-1 = b by rfl, Nat.shiftRight_eq_div_pow m f,
      show 2^f = hidden w by rfl]
  simp only [special]
  by_cases zero : m = 0
  · simp [zero]
  by_cases hi : m ≥ infinity w
  · rw [ite_eq_right zero, ite_eq_left hi, quietBit]
    simp only [exactInf hi]
    by_cases inf : m = infinity w
    · simp [inf]
    simp [zero, inf, quiet, show m > infinity w by omega]
  rw [ite_eq_right zero, ite_eq_right hi, ite_eq_right (show ¬(m = 0 ∨ m = infinity w) by omega),
      ite_eq_right (show ¬m > infinity w by omega)]
  have h := normalized m f b zero
  simp only [beq_iff_eq] at h
  rw [show hidden w = 2^f by rfl, h.1, h.2]
  rfl

theorem exponentFits (x : BitVec w) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    (BitVec.ofInt (min w 32) (splitFP x).2).toInt = (splitFP x).2 := by
  let m := FPBits.magnitude x
  let f := fraction w
  let e := m / hidden w
  let k := if e == 0 then f - m.log2 else 0
  have hk : k ≤ f := by unfold k; split <;> omega
  have hm : m < 2^(w-1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  unfold splitFP
  simp only [Id.run, pure, Nat.shiftRight_eq_div_pow]
  rw [show (if w == 16 then 10 else if w == 32 then 23 else 52) = f by rfl,
      show 2^f = hidden w by rfl, show FPBits.magnitude x = m by rfl]
  split
  case' isFalse => split
  all_goals simp only <;>
    apply BitVec.toInt_ofInt_eq_self <;> rcases width with rfl | rfl | rfl <;>
    simp [k, e, hidden, f, fraction] at hk ⊢ <;> omega

theorem frexp (x : BitVec w) (width : w = 16 ∨ w = 32 ∨ w = 64) :
    supports "frexp.mant" w [w] = true ∧ supports "frexp.exp" (min w 32) [w] = true ∧
      (eval "frexp.mant" w [w] [x.toNat],
       (eval "frexp.exp" (min w 32) [w] [x.toNat]).map BitVec.toInt) =
      (Except.ok (parts x).1, Except.ok (parts x).2) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases width with rfl | rfl | rfl <;> rfl
  · rcases width with rfl | rfl | rfl <;> rfl
  simp only [eval, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← splitParts x width]
  exact congrArg (fun v => (Except.ok (splitFP x).1, Except.ok v)) (exponentFits x width)

open Lean in
run_cmd do
  for name in [``mul24, ``mulHigh24, ``bfe, ``classTest, ``nibble, ``frexp] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end AMDGCN
