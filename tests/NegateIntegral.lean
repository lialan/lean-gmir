import GMIR.FPProgram

/-! Extra NaN payloads can depend on the input bits, including the sign.
This single environment rules out a general commutation lemma. It does
not establish a refutation in every environment. -/

open GMIR
namespace NegateIntegral

private def env : FPEnv :=
  { FPEnv.none with extra := fun _ xs p => xs == [0xffc00000] && p == 1 }

private def neg (x : Nat) := FPBits.signOp true (.val (BitVec.ofNat 32 x))

private theorem old_result {x : Nat}
    (h : NaNAllowed .single (fun _ => false) [(1, 0)] x) :
    neg x ≠ .val 0x7fc00001#32 := by
  cases h with
  | @preferred s hs =>
    have e : s = 0 ∨ s = 1 := by omega
    rcases e with rfl | rfl <;> decide
  | @quieting s q p hs mem | @unchanged s q p hs mem _ =>
    simp at mem
    rcases mem with ⟨rfl, rfl⟩
    have e : s = 0 ∨ s = 1 := by omega
    rcases e with rfl | rfl <;> decide
  | extra _ _ h => exact False.elim (Bool.false_ne_true h)

theorem payload (op : FPIntegral)
    (h : op ∈ [.trunc, .round, .roundeven, .rint, .nearbyint]) (n : Nat) :
    neg (op.run env .ieee .ieee .single 0x7fc00000 0 0 n) ≠
      .val (BitVec.ofNat 32 (op.run env .ieee .ieee .single 0xffc00000 0 0 14)) := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    exact old_result (nanResult_allowed .single (fun _ => false) [(1, 0)] n)

#print axioms payload
end NegateIntegral
