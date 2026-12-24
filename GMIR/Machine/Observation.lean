import GMIR.Machine.State
import RegionCore.Behavior

namespace GMIR.Machine

/-- A finite, event-free block. The returned observation includes its exit PC. -/
def block {S O : Type} (transform : S → O) : RegionCore.Machine :=
  ⟨S, O, fun s => .done (transform s)⟩

/-- Reduce the full behavior contract for these blocks in both directions.
In particular, a mismatch refutes the contract, even with its progress obligation. -/
theorem block_iff {S T O P I : Type} (f : S → O) (g : T → P) (src : I → S)
    (tgt : I → T) (allowed : I → Prop) (rel : O → P → Prop) :
    RegionCore.BehaviorRefines (block f).nondet (block g).nondet src tgt allowed rel ↔
      ∀ i, allowed i → rel (f (src i)) (g (tgt i)) := by
  have hs (i) : (block f).Returns (src i) (f (src i)) := .of_step rfl
  have ht (i) : (block g).Returns (tgt i) (g (tgt i)) := .of_step rfl
  constructor
  · intro h i a
    obtain ⟨o, ho, hr⟩ := (RegionCore.refines_nondet_iff.mp (h i a)).1 _ (hs i)
    exact ho.unique (ht i) ▸ hr
  · intro h i a
    apply RegionCore.refines_nondet_iff.mpr
    refine ⟨fun o ho => ⟨_, ht i, ?_⟩, fun hd => ?_⟩
    · exact (hs i).unique ho ▸ h i a
    · exact absurd (hs i) (RegionCore.Machine.not_returns_of_diverges hd)

end GMIR.Machine
