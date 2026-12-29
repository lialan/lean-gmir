import GMIR.FPProgram

/-! A second canonicalization can repeat the first choice. The reverse direction
does not follow from this rule. Two observed results can have different signs. -/

namespace GMIR
open RegionCore

private theorem quietFields {f : FPFormat} (hf : f ∈ FPFormat.all) {s p : Nat}
    (hs : s < 2) (hp : p < 2 ^ (f.frac - 1)) :
    f.nan s 1 p < 2 ^ f.width ∧ f.isNaN (f.nan s 1 p) = true ∧ f.payload (f.nan s 1 p) = p := by
  simp [FPFormat.all] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    simp [FPFormat.nan, FPFormat.encode, FPFormat.isNaN, FPFormat.exponent, FPFormat.fraction,
      FPFormat.payload, FPFormat.top, FPFormat.half, FPFormat.bfloat, FPFormat.single, FPFormat.double] at * <;> omega

/-- With IEEE denormals, only the last choice controls the sign of an
    observed canonicalization. Earlier observations retain their own choices. -/
theorem canonSite_last {f : FPFormat} (hf : f ∈ FPFormat.all) (env : FPEnv)
    (n m : Nat) (x : Value f.width) :
    siteValue f.width (canonRun env f) n (siteValue f.width (canonRun env f) m x) =
      siteValue f.width (canonRun env f) n x := by
  cases x with
  | poison => rfl
  | val v =>
    simp only [siteValue, BitVec.toNat_ofNat]
    by_cases nan : f.isNaN v.toNat = true
    · cases h : env.canonical f with
      | some sp =>
        obtain ⟨s, p⟩ := sp
        have ⟨lt, hn, _⟩ := quietFields hf (Nat.mod_lt s (by decide)) (Nat.mod_lt p (Nat.pow_pos (by decide)))
        simp only [canonRun, nan, ite_true, h, Nat.mod_eq_of_lt lt, hn]
      | none =>
        have hp : f.payload v.toNat < 2 ^ (f.frac - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have ⟨lt, hn, payload⟩ := quietFields hf (Nat.mod_lt m (by decide)) hp
        simp only [canonRun, nan, ite_true, h, Nat.mod_eq_of_lt lt, hn, payload]
    · simp only [canonRun, ite_eq_right nan, Nat.mod_eq_of_lt v.isLt]

theorem canonSite_number {f : FPFormat} {x : BitVec f.width} (h : f.isNaN x.toNat = false)
    (env : FPEnv) (n : Nat) :
    siteValue f.width (canonRun env f) n (.val x) = Value.val x := by
  simp [siteValue, canonRun, h]

private theorem canonZero {f : FPFormat} (hf : f ∈ FPFormat.all) (env : FPEnv) (i o m : Flush) (x n : Nat) :
    canonIn env i o f (m.zero f x % 2 ^ f.width) n = m.zero f x := by
  have signs : f.sign x = 0 ∨ f.sign x = 1 := by unfold FPFormat.sign; omega
  have zeros : m.zero f x = 0 ∨ m.zero f x = 2 ^ (f.width - 1) := by
    unfold Flush.zero
    split <;> rcases signs with h | h <;> simp [h]
  simp [FPFormat.all] at hf
  rcases zeros with h | h <;> rw [h] <;> rcases hf with rfl | rfl | rfl | rfl <;>
    simp [canonIn, canonAt, Flush.output, Flush.input, FPFormat.isNaN, FPFormat.subnormal, FPFormat.top,
      FPFormat.exponent, FPFormat.fraction, FPFormat.half, FPFormat.bfloat, FPFormat.single, FPFormat.double]

theorem canonIn_repeat {f : FPFormat} (hf : f ∈ FPFormat.all) (env : FPEnv) (i o : Flush)
    (x n : Nat) (hx : x < 2 ^ f.width) :
    canonIn env i o f (canonIn env i o f x n % 2 ^ f.width) n = canonIn env i o f x n := by
  by_cases nan : f.isNaN x = true
  · rw [show canonIn env i o f x n = canonRun env f x n by simp [canonIn, nan]]
    cases h : env.canonical f with
    | some sp =>
      obtain ⟨s, p⟩ := sp
      have ⟨lt, hn, _⟩ := quietFields hf (Nat.mod_lt s (by decide)) (Nat.mod_lt p (Nat.pow_pos (by decide)))
      simp only [canonRun, nan, ite_true, h, Nat.mod_eq_of_lt lt, canonIn, hn]
    | none =>
      have hp : f.payload x < 2 ^ (f.frac - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have ⟨lt, hn, payload⟩ := quietFields hf (Nat.mod_lt n (by decide)) hp
      simp only [canonRun, nan, ite_true, h, Nat.mod_eq_of_lt lt, canonIn, hn, payload]
  · have cases' : canonIn env i o f x n = x ∨ ∃ m y, canonIn env i o f x n = Flush.zero m f y := by
      have flushes (a b : Flush) (k : Nat) :
          b.output f (a.input f x) k = x ∨ ∃ m y, b.output f (a.input f x) k = Flush.zero m f y := by
        unfold Flush.output
        split
        · exact .inr ⟨_, _, rfl⟩
        · unfold Flush.input
          split
          · exact .inr ⟨_, _, rfl⟩
          · exact .inl rfl
      rw [canonIn, ite_eq_right nan]
      exact flushes _ _ _
    rcases cases' with h | ⟨m, y, h⟩
    · rw [h, Nat.mod_eq_of_lt hx, h]
    · rw [h, canonZero hf]

private theorem repeatSite {f : FPFormat} (hf : f ∈ FPFormat.all) (env : FPEnv) (i o : Flush)
    (n : Nat) (x : Value f.width) :
    siteValue f.width (canonIn env i o f) n (siteValue f.width (canonIn env i o f) n x) =
      siteValue f.width (canonIn env i o f) n x := by
  cases x with
  | poison => rfl
  | val v => simp only [siteValue, BitVec.toNat_ofNat, canonIn_repeat hf env i o _ n v.isLt]

def FPOp.isCanon : FPOp → Bool
  | .canon f | .canonIn _ _ f => decide (f ∈ FPFormat.all)
  | _ => false

theorem FPSim.recanon {D D' : Rel} {F : List OldFact} (o : FPOp) {d x e y : Nat}
    (canonical : o.isCanon = true) (mem : decide (OldFact.result o x e ∈ F) = true)
    (rel : D.related o.dst e y = true) (ok : frameOK D [(o.dst, d)] [] [(o.dst, d, y)] [] [] D' = true) :
    FPSim D F [o.inst d e] [] D' (keepFacts [o.inst d e] F) := by
  intro env so sn hd hf rn run
  cases run
  obtain ⟨n, he⟩ := hf _ (of_decide_eq_true mem)
  have r := o.step env d e n so
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  intro w a b m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same]
  suffices siteValue o.dst (o.run env) (n % 2 ^ o.coins) (so o.src e) = so o.dst e by
    rw [this]
    exact hd.related rel
  cases o <;> simp [FPOp.isCanon] at canonical
  · simp only [FPOp.src, FPOp.dst, FPOp.run] at he ⊢
    rw [he, ← canonIn_ieee, repeatSite canonical]
  · simp only [FPOp.src, FPOp.dst, FPOp.run] at he ⊢
    rw [he, repeatSite canonical]

end GMIR
