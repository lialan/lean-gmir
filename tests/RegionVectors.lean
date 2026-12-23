import GMIR

/-!
The general theorems that acceptance batch C (tests/batch_c.py) names, and two examples about the correlation of lanes.
`test_vector_flow.Meaning` reads the axioms.
-/

open GMIR

namespace RegionVectors

/-- 27C03 and 27C17: a splat of one value has equal lanes. -/
theorem splat_lanes_equal (x : Value 2) : ∃ a : Value 2, List.replicate 2 x = [a, a] := ⟨x, rfl⟩

/-- 27C17: each lane of `[0, 1]` alone is a value of a splat, and the pair of lanes is not. -/
theorem split_lanes_differ : ¬ ∃ a : BitVec 2, [(0 : BitVec 2), 1] = [a, a] := by decide

end RegionVectors

#print axioms RegionVectors.splat_lanes_equal
#print axioms RegionVectors.split_lanes_differ
#print axioms GMIR.VectorOp.lower_sound
#print axioms GMIR.LaneOp.lower_sound
#print axioms GMIR.LaneOp.lower_traps
#print axioms GMIR.LanePair.lower_sound
#print axioms GMIR.Reduction.lower_sound
#print axioms GMIR.Cast.lower_sound
#print axioms GMIR.Lanes.extract_lane
#print axioms GMIR.Lanes.extract_outside
#print axioms GMIR.Lanes.extract_insert
#print axioms GMIR.Lanes.extract_insert_other
#print axioms GMIR.Lanes.subvector_concat
#print axioms GMIR.Lanes.subvector_insert
#print axioms GMIR.Lanes.insertSubvector_outside
#print axioms GMIR.Lanes.shuffle_shuffle
#print axioms GMIR.Lanes.shuffle_undef
#print axioms GMIR.Lanes.freeze_splat_to_splat_freeze
#print axioms GMIR.Lanes.splat_freeze_to_freeze_splat
#print axioms GMIR.Lanes.reduce_perm
#print axioms GMIR.Lanes.reduce_poison
#print axioms GMIR.Lanes.round_trip
#print axioms GMIR.Lanes.round_trip_poison
#print axioms GMIR.ChoiceProgram.refines_of_factBlocks
#print axioms GMIR.ChoiceProgram.Refines.reorder
#print axioms GMIR.Program.refines_of_factBlocks
