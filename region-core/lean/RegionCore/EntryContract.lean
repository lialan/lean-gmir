import RegionCore.Behavior

namespace RegionCore

/-- Required inputs after the adapter resolves origins and maps storage. -/
structure EntryContract where
  defined : List (Nat × Nat)

/-- Narrowing the input domain preserves both progress and behavior inclusion. -/
theorem BehaviorRefines.restrict {ε I : Type} {S T : NMachine ε} {s : I → S.State} {t : I → T.State}
    {A B : I → Prop} {R : S.Obs → T.Obs → Prop} (h : BehaviorRefines S T s t A R)
    (sub : ∀ z, B z → A z) : BehaviorRefines S T s t B R :=
  fun z hz => h z (sub z hz)

end RegionCore
