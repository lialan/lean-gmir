import GMIR.FPProgram

/-!
Extend, then truncate, in a denormal mode (Phase 2.9, A3, 29A11).

`denormal_fpenv(float: preservesign)` is a common mode of AMDGPU. The fold
`G_FPTRUNC (G_FPEXT x) => x` is correct under these conditions:

| Mode | Condition |
|---|---|
| Input of the narrow format | `ieee`. Another mode makes a subnormal `x` a zero |
| Output of the wide format, output of the narrow format | None. A flush is a permission, so both conversions can keep the value |
| Input of the wide format | `ieee`, or the value is never subnormal there (`Keeps`). This is true for `f16` in `f32`, and false for `bf16` |

tests/RegionFloatMode.lean has the refutations for the other modes.
-/

namespace GMIR
open RegionCore

/-- The input mode `i` of the wide format changes no value of the narrow format. -/
def Keeps (i : Flush) (a b : FPFormat) : Prop := ∀ x, x < 2 ^ a.width → i.input b (tripVia a b x) = tripVia a b x

theorem Keeps.ieee (a b : FPFormat) : Keeps .ieee a b := fun _ _ => Flush.input_ieee _ _

theorem single_not_subnormal {y : Nat} (h : y / 8388608 % 256 ≠ 0) : FPFormat.single.subnormal y = false := by
  simp [FPFormat.subnormal, FPFormat.exponent, FPFormat.single, h]

/-- The `f32` value of an `f16` value is a zero, a normal value or an infinity. -/
theorem half_not_subnormal {x : Nat} (lt : x < 65536) (n : FPFormat.half.isNaN x = false) :
    FPFormat.single.subnormal (castValue .half .single x) = false := by
  have hs : x / 32768 < 2 := by omega
  by_cases lo : x / 1024 % 32 = 0
  · by_cases z : x % 1024 = 0
    · have e : x = 0 ∨ x = 32768 := by omega
      rcases e with rfl | rfl <;> decide +kernel
    · have hf : x % 1024 < 1024 := by omega
      have hk : (x % 1024).log2 < 10 := (Nat.log2_lt z).2 hf
      have bl : 2 ^ (x % 1024).log2 ≤ x % 1024 := ((Nat.log2_eq_iff z).1 rfl).1
      have bh : x % 1024 < 2 ^ ((x % 1024).log2 + 1) := ((Nat.log2_eq_iff z).1 rfl).2
      have wide := half_raise hs hk bl bh hf
      obtain ⟨ml, mh⟩ := raise hk bl bh
      rw [show x / 32768 * 32768 + x % 1024 = x by omega] at wide
      rw [wide]
      apply single_not_subnormal
      unfold raisedPattern
      generalize x % 1024 * 2 ^ (23 - (x % 1024).log2) = m at ml mh
      generalize (x % 1024).log2 = k at hk
      omega
  · by_cases hi : x / 1024 % 32 = 31
    · have fr : x % 1024 = 0 := by
        simpa [FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction, FPFormat.half, FPFormat.top, hi] using n
      have e : x = 31744 ∨ x = 64512 := by omega
      rcases e with rfl | rfl <;> decide +kernel
    · have wide := half_widen hs (k := x / 1024 % 32 - 1) (f := x % 1024) (by omega) (by omega)
      rw [show halfPattern (x / 32768) (x / 1024 % 32 - 1) (x % 1024) = x by unfold halfPattern; omega] at wide
      rw [wide]
      apply single_not_subnormal
      unfold singlePattern
      omega

theorem half_nan_not_subnormal (x : Nat) : FPFormat.single.subnormal (castUnchanged .half .single x) = false := by
  have h : castUnchanged .half .single x / 8388608 % 256 ≠ 0 := by
    simp only [castUnchanged, FPFormat.nan, FPFormat.encode, FPFormat.sign, FPFormat.quietBit,
      FPFormat.payload, FPFormat.fraction, FPFormat.top, FPFormat.half, FPFormat.single,
      carry, Nat.reducePow, Nat.reduceSub, Nat.reduceLeDiff, ite_true]
    omega
  exact single_not_subnormal h

theorem Keeps.half (i : Flush) : Keeps i .half .single := by
  intro x lt
  refine Flush.input_other ?_
  rw [tripVia]
  split
  · exact half_nan_not_subnormal x
  · next h => exact half_not_subnormal lt (by simpa using h)

/-- `bf16` and `f32` have the same subnormal range, so the condition is false for `bf16`. -/
theorem not_keeps_bfloat : ¬ Keeps .preserveSign .bfloat .single := fun h => by
  have := h 1 (by decide)
  revert this
  decide +kernel

/-- `FPSim.extend` for each output mode of the wide format. -/
theorem FPSim.extendIn {D D' : Rel} {F : List OldFact} {a b : FPFormat} (t : Trip a b) {o : Flush} {e x : Nat}
    (ok : frameOK D [(b.width, e)] [] [] [] [] D' = true) :
    FPSim D F [.castIn .ieee .ieee .ieee o a b e x] [] D' (.via a b x e :: keepFacts [.castIn .ieee .ieee .ieee o a b e x] F) := by
  intro env so sn hd hf rn run
  cases run
  have ⟨n, hn⟩ : ∃ n, siteValue b.width (castIn env .ieee .ieee .ieee o a b) (n % 2 ^ b.coins) (so a.width x) =
      siteValue b.width (fun y _ => tripVia a b y) 0 (so a.width x) := by
    cases v : so a.width x with
    | poison => exact ⟨0, rfl⟩
    | val y =>
      cases nan : a.isNaN y.toNat with
      | true =>
        have ok := t.2.2.2 y.toNat y.isLt
        simp only [tripOK, Bool.and_eq_true] at ok
        obtain ⟨_, n, lt, eq⟩ := stepOK_run ok.1 t.2.2.1
        exact ⟨n, by simp only [siteValue, Nat.mod_eq_of_lt lt, castIn_nan nan, eq]⟩
      | false =>
        refine ⟨0, ?_⟩
        simp only [siteValue, castIn, nan, Nat.zero_mod, tripVia, Bool.false_eq_true, ite_false,
          castAt_even env.widened env.stepped .ieee o a b _ (n := 0) rfl]
  have r : Runs (compileAll env [.castIn .ieee .ieee .ieee o a b e x]) so (some (so.set b.width e
      (siteValue b.width (castIn env .ieee .ieee .ieee o a b) (n % 2 ^ b.coins) (so a.width x)))) :=
    (FPOp.castIn .ieee .ieee .ieee o a b).step env e x n so
  refine .inr ⟨_, sn, r, rfl,
    hd.frame ok (Regs.keep_one so _ e _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp), ?_⟩
  intro f m
  rcases List.mem_cons.1 m with rfl | m
  · have ne : ¬ (a.width = b.width ∧ x = e) := fun h => t.1 h.1
    simp only [OldFact.Holds]
    rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ ne]
    exact hn
  · exact hf.keep r f m

/-- `FPSim.truncate` for each output mode of the narrow format. The lowering of `f64` to `bf16` has an `f32` value, so that pair
    also needs the input mode `ieee` (`mid`). An output mode `u` of `f32` is a permission, as `o` is. -/
theorem FPSim.truncateIn {D D' : Rel} {F : List OldFact} {a b : FPFormat} (t : Trip a b) {i u o : Flush}
    (keeps : Keeps i a b) (mid : decide (b = .double ∧ a = .bfloat → i = .ieee) = true) {r e x y : Nat}
    (mem : decide (OldFact.via a b x e ∈ F) = true) (rel : D.related a.width x y = true)
    (ok : frameOK D [(a.width, r)] [] [(a.width, r, y)] [] [] D' = true) :
    FPSim D F [.castIn i i u o b a r e] [] D' (keepFacts [.castIn i i u o b a r e] F) := by
  intro env so sn hd hf rn run
  cases run
  have h : so b.width e = siteValue b.width (fun y _ => tripVia a b y) 0 (so a.width x) :=
    hf _ (of_decide_eq_true mem)
  have ⟨n, hn⟩ : ∃ n, siteValue a.width (castIn env i i u o b a) (n % 2 ^ a.coins) (so b.width e) = so a.width x := by
    rw [h]
    cases v : so a.width x with
    | poison => exact ⟨0, rfl⟩
    | val y =>
      have ok := t.2.2.2 y.toNat y.isLt
      have away := keeps y.toNat y.isLt
      simp only [tripOK, Bool.and_eq_true] at ok
      have lt' := (stepOK_run ok.1 t.2.2.1).1
      obtain ⟨_, n, lt, eq⟩ := stepOK_run ok.2 t.2.1
      simp only [siteValue, BitVec.toNat_ofNat]
      generalize tripVia a b y.toNat = z at lt' eq away ⊢
      cases nan : b.isNaN z with
      | true =>
        refine ⟨n, ?_⟩
        simp only [Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lt', castIn_nan nan, eq,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      | false =>
        have eq := eq env
        simp only [castRun, nan, Bool.false_eq_true, ite_false] at eq
        refine ⟨0, ?_⟩
        have value : castAt env.widened env.stepped i i u o b a z 0 = castValue b a z := by
          by_cases h : ViaSingle env.widened b a
          · rw [of_decide_eq_true mid h.2]
            exact castAt_even _ _ _ _ _ _ _ rfl
          · simp only [castAt, h, ite_false, ite_self, away, Flush.output_even o a _ (n := 0) rfl]
        simp only [Nat.mod_eq_of_lt lt', castIn, nan, Bool.false_eq_true, ite_false, Nat.zero_mod, value, eq,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run : Runs (compileAll env [.castIn i i u o b a r e]) so (some (so.set a.width r
      (siteValue a.width (castIn env i i u o b a) (n % 2 ^ a.coins) (so b.width e)))) :=
    (FPOp.castIn i i u o b a).step env r e n so
  refine .inr ⟨_, sn, run, rfl, ?_, hf.keep run⟩
  refine hd.frame ok (Regs.keep_one so _ r _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  intro w p q m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, hn]
  exact hd.related rel

end GMIR
