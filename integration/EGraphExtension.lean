import GMIR.FloatingFold
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace GMIR.EGraph
open FPBits FloatingFold

private theorem roundScaled (rm : Nat) (neg : Bool) (a b k : Nat) (hk : 0 < k) :
    roundQuotient rm neg (a * k) (b * k) = roundQuotient rm neg a b := by
  simp only [roundQuotient, Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right]
  split <;> simp [← Nat.mul_assoc, Nat.mul_lt_mul_right hk, Nat.mul_right_cancel_iff hk,
    Nat.mul_eq_zero, Nat.ne_of_gt hk]

private theorem packScaled (v : Nat) (s : Bool) (a b k : Nat) (hk : 0 < k) :
    (pack v 1 s (a * k) (b * k)).1 = (pack v 1 s a b).1 := by
  simp only [pack, Nat.mul_div_mul_right _ _ hk, Nat.shiftLeft_eq,
    Nat.mul_right_comm b k, roundScaled _ _ _ _ k hk]
  split <;> rfl

variable {w u : Nat}

/-- Preserve sign, class of exceptional values and the exact finite magnitude
or quieted NaN payload across the intermediate widening. -/
structure ExactExtension (x : BitVec w) (y : BitVec u) : Prop where
  sign : y.msb = x.msb
  isnan : nan y = nan x
  isinf : inf y = inf x
  finite : nan x = false → inf x = false →
    ∃ k, 0 < k ∧ units y = units x * k ∧ scale u = scale w * k
  payload : nan x = true →
    ∃ k, 0 < k ∧ magnitude (quiet y) % hidden u = magnitude (quiet x) % hidden w * k ∧
      hidden u = hidden w * k

theorem resizeExact (v : Nat) (x : BitVec w) (h : ExactExtension x (resize u x)) :
    resize v (resize u x) = resize v x := by
  generalize hy : resize u x = y at *
  simp only [resize, h.sign, h.isnan, h.isinf]
  split
  · next hn =>
      obtain ⟨k, hk, hp, hd⟩ := h.payload hn
      rw [hp, hd, Nat.mul_right_comm _ k, Nat.mul_div_mul_right _ _ hk]
  split
  · rfl
  · obtain ⟨k, hk, hm, hs⟩ := h.finite (by simp_all) (by simp_all)
    rw [hm, hs, Nat.mul_right_comm _ k, packScaled _ _ _ _ _ hk]

theorem integerExact (v : Nat) (op : String) (x : BitVec w) (h : ExactExtension x (resize u x)) :
    integer v op (resize u x) = integer v op x := by
  generalize hy : resize u x = y at *
  cases hn : nan x
  · have eq (rm : Nat) : toInt v rm y = toInt v rm x := by
      simp only [toInt, h.sign, h.isinf]
      cases hi : inf x with
      | true => rfl
      | false =>
        obtain ⟨k, hk, hm, hs⟩ := h.finite hn hi
        simp only [hm, hs, roundScaled _ _ _ _ _ hk]
    simp only [integer, saturatingInteger, h.isnan, eq]
  · simp [integer, saturatingInteger, h.isnan, hn]

/-- Check the format-specific scale factors independently of the outer
conversion. No assumption about the final result enters this test. -/
def preserves (u : Nat) (x : BitVec w) : Bool :=
  let y := resize u x
  let k := scale u / scale w
  let d := hidden u / hidden w
  y.msb == x.msb && nan y == nan x && inf y == inf x &&
  (nan x || inf x || (k > 0 && units y == units x * k && scale u == scale w * k)) &&
  (!nan x || (d > 0 && magnitude (quiet y) % hidden u == magnitude (quiet x) % hidden w * d &&
             hidden u == hidden w * d))

theorem preserved (x : BitVec w) (h : preserves u x) : ExactExtension x (resize u x) := by
  simp only [preserves, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hs, hn⟩, hi⟩, hf⟩, hp⟩ := h
  refine ⟨hs, hn, hi, ?_, ?_⟩
  · intro a b
    exact ⟨scale u / scale w, by simpa [a, b, and_assoc] using hf⟩
  · intro a
    exact ⟨hidden u / hidden w, by simpa [a, and_assoc] using hp⟩

/- Both signs of zero, subnormals, normals, infinities, quiet and signaling
NaNs. The three intermediate widenings have different scale factors. -/
set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
theorem extensionWitnesses :
    [0, 0x8000, 1, 0x83ff, 0x400, 0x7bff, 0xfc00, 0x7c01, 0xfeab].all
      (fun x : BitVec 16 => preserves 32 x && preserves 64 x) = true ∧
    [0, 0x80000000, 1, 0x807fffff, 0x800000, 0x7f7fffff, 0xff800000,
     0x7f800001, 0xffc0abcd].all (preserves (w := 32) 64) = true := by
  decide +kernel

open Lean in
run_cmd do
  for name in [``resizeExact, ``integerExact, ``preserved, ``extensionWitnesses] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println (toJson (name.toString, axioms.map toString)).compress

end GMIR.EGraph
