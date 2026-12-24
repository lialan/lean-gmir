import GMIR.MemoryVector

/-!
Phase 2.10.3 byte observations in one sequential context. No external changes
to read memory or observations of intermediate states. Global view 1 uses
store 0. Only the four aligned bytes of the example are accessible.
-/

namespace GMIR.Packing.Observations

private def initial : MemoryState :=
  ⟨fun _ _ => .poison, fun v a => if v = 1 ∧ 4 ≤ a ∧ a < 8 then 2 else 0⟩

private def values : List (Value 8) := [.val 42, .poison, .val 17, .val 99]

private def written := initial.storeLanes 0 4 1 false values

example : initial.allows 2 1 4 4 = true ∧ written.allows 1 1 4 4 = true := by decide

example : (List.range 4).map (fun i => written.load 0 (4 + i) 1 false 8) =
    [.val 42, .poison, .val 17, .val 99] := by decide
example : written.load 0 4 2 false 16 = .poison := by decide
example : written.load 0 6 2 false 16 = .val 0x6311 := by decide
example : written.load 0 4 4 false 32 = .poison := by decide
example : (List.range 4).map (written.loadLane 0 4 1 false 8) = values := by decide

-- A scalar poison instead replaces all four bytes, even after a vector store.
example : (List.range 4).map ((written.store 0 4 4 false (.poison : Value 32)).loadLane 0 4 1 false 8) =
    [.poison, .poison, .poison, .poison] := by decide

end GMIR.Packing.Observations
