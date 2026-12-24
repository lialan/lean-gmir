import GMIR.Bridge.RegisterMapping
import GMIR.MemoryEffect

namespace GMIR.Bridge

/-- Identity on stores, offsets and permissions. No access is performed. -/
structure MemoryMapping (s : MemoryState) (t : Machine.Memory) : Prop where
  access : s.access = t.access
  bytes : ∀ k i, Concretizes (s.bytes k i) (t.bytes k i)

theorem memoryCoverage (s : MemoryState) : ∃ t, MemoryMapping s t :=
  ⟨⟨fun k i => bits (s.bytes k i), s.access⟩, rfl, fun _ _ => bits_spec _⟩

end GMIR.Bridge
