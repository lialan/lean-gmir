import GMIR.MemorySim

/-!
Choices on one side only (Phase 2.8, D2).

`G_IMPLICIT_DEF`, `G_FREEZE` and the other sites of `ChoiceInst` have no memory effect and are never undefined behavior. LLVM
leaves some of them without a user, for example the second operand of a `G_SHUFFLE_VECTOR` that a combine removed. No rule of
the memory proofs could go past such an instruction. After each rule here, no relation names the register of the site.
-/

namespace GMIR
open RegionCore

/-- The instruction has a choice. It is not a `det`, so it cannot trap. -/
def ChoiceInst.chooses : ChoiceInst → Bool
  | .det _ => false
  | _ => true

theorem ChoicesSim.oldSite {D D' : Rel} {i : ChoiceInst}
    (ok : (i.chooses && frameOK D [i.def] [] [] [] [] D') = true) : ChoicesSim D [i] [] D' := by
  simp only [Bool.and_eq_true] at ok
  cases i with
  | det i => exact absurd ok.1 (by simp [ChoiceInst.chooses])
  | pick w d => exact .oldOnly (f := fun _ n => .val (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | freeze w d a => exact .oldOnly (f := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | anyext v w d a => exact .oldOnly (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | use w d a g => exact .oldOnly (f := fun s n => useValue (s 1 g) (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | call _ v w c run d a => exact .oldOnly (f := fun s n => siteValue w run (n % 2 ^ c) (s v a)) (fun _ _ => rfl) ok.2
  | call₂ _ v w c run d a b => exact .oldOnly (f := fun s n => siteValue₂ w run (n % 2 ^ c) (s v a) (s v b)) (fun _ _ => rfl) ok.2
  | call₃ _ v w c run d a b e =>
    exact .oldOnly (f := fun s n => siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v e)) (fun _ _ => rfl) ok.2

theorem ChoicesSim.newSite {D D' : Rel} {j : ChoiceInst}
    (ok : (j.chooses && frameOK D [] [j.def] [] [] [] D') = true) : ChoicesSim D [] [j] D' := by
  simp only [Bool.and_eq_true] at ok
  cases j with
  | det i => exact absurd ok.1 (by simp [ChoiceInst.chooses])
  | pick w d => exact .newOnly (g := fun _ n => .val (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | freeze w d a => exact .newOnly (g := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | anyext v w d a => exact .newOnly (g := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | use w d a g => exact .newOnly (g := fun s n => useValue (s 1 g) (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.2
  | call _ v w c run d a => exact .newOnly (g := fun s n => siteValue w run (n % 2 ^ c) (s v a)) (fun _ _ => rfl) ok.2
  | call₂ _ v w c run d a b => exact .newOnly (g := fun s n => siteValue₂ w run (n % 2 ^ c) (s v a) (s v b)) (fun _ _ => rfl) ok.2
  | call₃ _ v w c run d a b e =>
    exact .newOnly (g := fun s n => siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v e)) (fun _ _ => rfl) ok.2

end GMIR
