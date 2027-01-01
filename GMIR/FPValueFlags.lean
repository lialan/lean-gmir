import GMIR.FPGuard
import GMIR.FPWideRules

namespace GMIR
open RegionCore

theorem classify_required {w k : Nat} (c : Value 1) (x : Value w) :
    FPBits.classify k (requireBit c x) = requireBit c (FPBits.classify k x) := by
  cases c with
  | poison => rfl
  | val b => rcases FPGuard.bit_cases b with rfl | rfl <;> rfl

/-- A classification excluded by a value promise can only yield false or poison. -/
theorem excluded_class {w m k : Nat} {x : Value w}
    (h : ∀ b ∈ [1,2,4,8,16,32,64,128,256,512], b &&& m != 0 → b &&& k = 0) :
    Refines (requireBit (FPBits.classify m x) (FPBits.classify k x)) (.val 0#1) := by
  cases x with
  | poison => trivial
  | val b =>
    have hb : FPBits.classBit b ∈ [1,2,4,8,16,32,64,128,256,512] := by
      simpa using FPBits.class_cases b
    cases e : (FPBits.classBit b &&& m != 0)
    · simp [requireBit, choose, FPBits.classify, e, Refines]
    · simp only [requireBit, choose, FPBits.classify, e, h _ hb e]
      rfl

/-- Only the selected arm is subject to the result promise on a select. -/
theorem select_rejected_arm {w m : Nat} {c : Value 1} {x y : Value w}
    (h : FPBits.classify m y = .val 0#1) :
    Refines (requireBit (FPBits.classify m (choose c x y)) (choose c x y)) x := by
  cases c with
  | poison => trivial
  | val b =>
    rcases FPGuard.bit_cases b with rfl | rfl
    · exact drop_requirement (Refines.refl x)
    · change Refines (requireBit (FPBits.classify m y) y) x
      rw [h]
      trivial

/-- The result for operands that the kernel can evaluate. A number does not depend on the choice or on the environment. -/
theorem closed_arith_site {env : FPEnv} {f : FPFormat} {op : FPArithOp} {old x y : Value f.width} {n : Nat}
    (h : (match x, y with
      | .val a, .val b => (f.arithExact op a.toNat b.toNat).any fun r => decide (old = .val (BitVec.ofNat f.width r))
      | _, _ => false) = true) :
    Refines old (siteValue₂ f.width (arithRun env op f) n x y) := by
  cases x with
  | poison => cases h
  | val a => cases y with
    | poison => cases h
    | val b =>
      cases e : f.arithExact op a.toNat b.toNat with
      | none => simp [e] at h
      | some r =>
        have run : arithRun env op f a.toNat b.toNat n = r := arithExact_run e env n
        have same : old = .val (BitVec.ofNat f.width r) := by simpa [e] using h
        rw [siteValue₂, run, same]
        exact Refines.refl _

/-- Evaluate an intermediate constant, including a NaN whose payload is independent of the environment. -/
theorem chosen_arith_site {env : FPEnv} {f : FPFormat} {op : FPArithOp} {x y : BitVec f.width} {n : Nat}
    (h : (nanFixed f (f.arithExact op x.toNat y.toNat) [x.toNat, y.toNat] n).isSome = true) :
    siteValue₂ f.width (arithRun env op f) n (.val x) (.val y) =
      .val (BitVec.ofNat f.width ((nanFixed f (f.arithExact op x.toNat y.toNat) [x.toNat, y.toNat] n).getD 0)) := by
  cases e : nanFixed f (f.arithExact op x.toNat y.toNat) [x.toNat, y.toNat] n with
  | none => simp [e] at h
  | some c =>
    have he : arithRun env op f x.toNat y.toNat n = c := nanFixed_run e _
    rw [siteValue₂, he]
    rfl

theorem keep_sign (env : FPEnv) (f : FPFormat) (x : Value f.width) :
    siteValue f.width ((FPMark.flip f).run env) 0 x = x := by
  cases x <;> simp only [siteValue, FPMark.run_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Suggest a single assignment for every observation of a closed computation.
    The proof still checks this assignment for every environment and target execution. -/
def matchingSigns (src tgt : FPProgram) (count : Nat) (coins : Nat → List Nat) : Nat :=
  match src.blocks, tgt.blocks with
  | [⟨a, .ret _ obs⟩], [⟨b, _⟩] =>
    let s := entryRegs []
    match fpRun .none b [] s with
    | none => 0
    | some t =>
      ((List.range (2 ^ count)).find? fun mask =>
        match fpRun .none a (coins mask) s with
        | none => false
        | some u => obs.all fun (w, r) => (u w r).refinesB (t w r)).getD 0
  | _, _ => 0

end GMIR
