import GMIR.FPProgram

/-!
Rules for arithmetic operations in a function (Phase 2.9, B2).

* `keep_valid`: the operation on `x` and a constant can return `x` for EACH `x`, also for a NaN.
  `x + -0`, `x - +0`, `x * 1` and `x / 1` have this property. `x + +0` does not.
* `fold_valid` and `fold_root_valid`: an operation on constants with a result that is not a NaN.
* `invalid_arith` and `invalid_root`: each result of an invalid operation is a quiet NaN.

Each rule holds for each `FPEnv`.
-/

namespace GMIR
open RegionCore

private theorem apart {f : FPFormat} (h : f ∈ FPFormat.all) : f.width ≠ f.coins := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- The constant `c` in register `k`. -/
def litInst (w k c : Nat) : FPInst := .base (.det ⟨w, k, .lit (BitVec.ofNat w c)⟩)

theorem keep_valid {op : FPOp} {f : FPFormat} (h : f ∈ FPFormat.all) {c : Nat} (lc : c < 2 ^ f.width)
    (nc : f.isNaN c = false)
    (keep : ∀ x, x < 2 ^ f.width → f.isNaN x = false → f.arith op x c = some x) (a a' d k t : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k c, .arith op f d a k t] [] [(f.width, a, a')] [(f.width, d, a')] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, apart h]) rfl fun env so sn hin ns => ?_
  have r : GMIR.Refines (so f.width a) (sn f.width a') := hin (f.width, a, a') (List.mem_singleton.2 rfl)
  have at_a : (so.set f.width k (.val (BitVec.ofNat f.width c))) f.width a = so f.width a :=
    Regs.set_other _ _ _ _ _ _ fun e => ne e.2
  have at_k : (so.set f.width k (.val (BitVec.ofNat f.width c))) f.width k = .val (BitVec.ofNat f.width c) :=
    Regs.set_same _ _ _ _
  have result : ∃ n, GMIR.Refines (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (so f.width a)
      (.val (BitVec.ofNat f.width c))) (sn f.width a') := by
    cases v : so f.width a with
    | poison => exact ⟨0, True.intro⟩
    | val x =>
      obtain ⟨n, lt, e⟩ := arithRun_keep env (op := op) h nc x.isLt (keep x.toNat x.isLt)
      refine ⟨n, ?_⟩
      rw [v] at r
      have s : siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (.val x) (.val (BitVec.ofNat f.width c)) =
          .val x := by
        simp only [siteValue₂, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lc, e, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      rw [s]; exact r
  obtain ⟨n, res⟩ := result
  refine ⟨[0, n], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨sn, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width f.coins (arithRun env op f) d a k t
    (so.set f.width k (.val (BitVec.ofNat f.width c))) (n % 2 ^ f.coins) f.width d) (sn f.width a')
  rw [siteRegs₂, Regs.set_same, at_a, at_k]
  exact res

/-- 29B05 to 29B07, for each format. -/
theorem add_zero_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k t : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k (f.zero 1), .arith .add f d a k t] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.1
    (fun _ lt n => FPFormat.arith_add_zero h lt n) a a' d k t ne
theorem sub_zero_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k t : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k 0, .arith .sub f d a k t] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (Nat.two_pow_pos _) (FPFormat.constants f h).2.2.2.2.2.2.2.1
    (fun _ lt n => FPFormat.arith_sub_zero h lt n) a a' d k t ne
theorem mul_one_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k t : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k f.oneBits, .arith .mul f d a k t] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.2.2.2.2.2.2.2.2.2
    (fun _ lt n => FPFormat.arith_mul_one h lt n) a a' d k t ne
theorem div_one_valid {f : FPFormat} (h : f ∈ FPFormat.all) (a a' d k t : Nat) (ne : a ≠ k) :
    FPValid [litInst f.width k f.oneBits, .arith .div f d a k t] [] [(f.width, a, a')] [(f.width, d, a')] :=
  keep_valid h (by revert f; decide +kernel) (FPFormat.constants f h).2.2.2.2.2.2.2.2.2.2.2.2
    (fun _ lt n => FPFormat.arith_div_one h lt n) a a' d k t ne

theorem fold_valid {op : FPOp} {f : FPFormat} (h : f ∈ FPFormat.all) {x y z : Nat} (lx : x < 2 ^ f.width)
    (ly : y < 2 ^ f.width) (nx : f.isNaN x = false) (ny : f.isNaN y = false) (value : f.arith op x y = some z)
    (a b d e t : Nat) (ne : a ≠ b) :
    FPValid [litInst f.width a x, litInst f.width b y, .arith op f d a b t] [litInst f.width e z] []
      [(f.width, d, e)] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, apart h]) rfl fun env so sn _ ns => ⟨[], ?_⟩
  let s := (so.set f.width a (.val (BitVec.ofNat f.width x))).set f.width b (.val (BitVec.ofNat f.width y))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) :=
    (Regs.set_other _ _ _ _ _ _ fun e => ne e.2).trans (Regs.set_same _ _ _ _)
  have at_b : s f.width b = .val (BitVec.ofNat f.width y) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs₂ f.width f.width f.coins (arithRun env op f) d a b t s (0 % 2 ^ f.coins) f.width d)
    ((sn.set f.width e (.val (BitVec.ofNat f.width z))) f.width e)
  rw [siteRegs₂, Regs.set_same, Regs.set_same, at_a, at_b]
  simp only [siteValue₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, arithRun, nx, ny, Bool.or_self,
    Bool.false_eq_true, ite_false, value]
  exact .refl _

theorem fold_root_valid {f : FPFormat} (h : f ∈ FPFormat.all) {x z : Nat} (lx : x < 2 ^ f.width)
    (nx : f.isNaN x = false) (value : f.root x = some z) (a d e t : Nat) :
    FPValid [litInst f.width a x, .root f d a t] [litInst f.width e z] [] [(f.width, d, e)] := by
  refine FPValid.of_coins (by simp [litInst, FPInst.separate, apart h]) rfl fun env so sn _ ns => ⟨[], ?_⟩
  let s := so.set f.width a (.val (BitVec.ofNat f.width x))
  have at_a : s f.width a = .val (BitVec.ofNat f.width x) := Regs.set_same _ _ _ _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, fun o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (siteRegs f.width f.width f.coins (rootRun env f) d a t s (0 % 2 ^ f.coins) f.width d)
    ((sn.set f.width e (.val (BitVec.ofNat f.width z))) f.width e)
  rw [siteRegs, Regs.set_same, Regs.set_same, at_a]
  simp only [siteValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, rootRun, nx, Bool.false_eq_true, ite_false, value]
  exact .refl _

theorem invalid_arith (env : FPEnv) {op : FPOp} {f : FPFormat} {x y : Nat} (nx : f.isNaN x = false)
    (ny : f.isNaN y = false) (bad : f.arith op x y = none) (n : Nat) :
    ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), arithRun env op f x y n = f.nan s 1 p := by
  have e : f.nans [x, y] = [] := by simp [FPFormat.nans, nx, ny]
  simp only [arithRun, nx, ny, Bool.or_self, Bool.false_eq_true, ite_false, bad, e]
  exact nanResult_invalid _ _ _

theorem invalid_root (env : FPEnv) {f : FPFormat} {x : Nat} (nx : f.isNaN x = false) (bad : f.root x = none) (n : Nat) :
    ∃ s < 2, ∃ p < 2 ^ (f.frac - 1), rootRun env f x n = f.nan s 1 p := by
  have e : f.nans [x] = [] := by simp [FPFormat.nans, nx]
  simp only [rootRun, nx, Bool.false_eq_true, ite_false, bad, e]
  exact nanResult_invalid _ _ _

end GMIR
