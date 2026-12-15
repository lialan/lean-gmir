import GMIR.Region

namespace GMIR

variable {i w : Nat}

/-- The consumer expands a dynamic extract to equality tests in lane order. -/
def extractLane (idx : Value i) (lane : BitVec i → Value w) (fallback : Value w)
    (indices : List (BitVec i)) : Value w :=
  indices.foldr (fun j rest => choose (compareVal .eq idx (.val j)) (lane j) rest) fallback

theorem extractPresent (idx : BitVec i) (lane : BitVec i → Value w) (fallback : Value w)
    (indices : List (BitVec i)) (present : idx ∈ indices) :
    extractLane (.val idx) lane fallback indices = lane idx := by
  induction indices with
  | nil => contradiction
  | cons j js ih =>
    by_cases h : idx = j
    · subst j
      simp [extractLane, compareVal, choose]
    · have rest := ih (by simpa [h] using present)
      simpa [extractLane, compareVal, choose, show (idx == j) = false from beq_eq_false_iff_ne.mpr h] using rest

/-- Every bit pattern has a lane. A poison index poisons the first select.
    In both cases the unspecified fallback is unobservable. -/
theorem extractExhaustive (idx : Value i) (lane : BitVec i → Value w) (fallback : Value w) :
    extractLane idx lane fallback ((List.range (2^i)).map (BitVec.ofNat i)) =
      match idx with
      | .val x => lane x
      | .poison => .poison := by
  cases idx with
  | val x =>
    apply extractPresent
    exact List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr x.isLt, by simp⟩
  | poison =>
    generalize h : (List.range (2^i)).map (BitVec.ofNat i) = indices
    cases indices with
    | nil => have := congrArg List.length h; simp at this
    | cons j js => rfl

#print axioms extractExhaustive

end GMIR
