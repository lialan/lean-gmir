import GMIR.FPArithRules
import GMIR.FPRoundTrip

/-!
One lane of a floating-point operation on a vector (Phase 2.9, D1).

`integration/region_float_lanes.py` writes a vector operation as one site for each lane. So a vector needs no rule of its
own: a rule for one site holds for each lane, and each lane makes its choice. The two rules here state this for `x op c`
and for the extension to `f32` and the truncation back. The proof of a function uses them once for each lane.
-/

namespace GMIR
open RegionCore

/-- A lane of `op %x, splat c` for an operation that can return each `x` (`arithRun_keep`). -/
theorem keep_lane {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) {c : Nat} (lc : c < 2 ^ f.width)
    (nc : f.isNaN c = false) (keep : ∀ x, x < 2 ^ f.width → f.isNaN x = false → f.arith op x c = some x)
    (env : FPEnv) (v : Value f.width) :
    ∃ n, GMIR.Refines (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) v (.val (BitVec.ofNat f.width c))) v := by
  cases v with
  | poison => exact ⟨0, True.intro⟩
  | val x =>
    obtain ⟨n, lt, e⟩ := arithRun_keep env (op := op) h nc x.isLt (keep x.toNat x.isLt)
    refine ⟨n, ?_⟩
    simp only [siteValue₂, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lc, e, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact .refl _

/-- A lane of the extension to `f32` and the truncation back: some choice of the two gives the operand. -/
theorem trip_lane {a : FPFormat} (h : a = .half ∨ a = .bfloat) (env : FPEnv) (v : Value a.width) :
    ∃ n m, GMIR.Refines (siteValue a.width (castRun env .single a) (m % 2 ^ a.coins)
      (siteValue 32 (castRun env a .single) (n % 2 ^ FPFormat.single.coins) v)) v := by
  cases v with
  | poison => exact ⟨0, 0, True.intro⟩
  | val x =>
    have lt : x.toNat < 65536 := by rcases h with rfl | rfl <;> exact x.isLt
    obtain ⟨y, ly, ⟨n, ln, en⟩, m, lm, em⟩ := trip_run h lt
    refine ⟨n, m, ?_⟩
    simp only [siteValue, Nat.mod_eq_of_lt ln, Nat.mod_eq_of_lt lm, en, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ly, em,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .refl _

end GMIR
