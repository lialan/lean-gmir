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

def indexInRange (n : Nat) : Value i → Prop
  | .poison => True
  | .val x => x.toNat < n

theorem maskedIndex (x : Value i) (mask : BitVec i) (h : mask.toNat < n) :
    indexInRange n (band x (.val mask)) := by
  cases x with
  | poison => trivial
  | val x =>
    simp only [band, strict, indexInRange, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right h

theorem remainderIndex (e : Env) (x : Expr i) (d : BitVec i)
    (hd : 0 < d.toNat) (h : d.toNat ≤ n) :
    indexInRange n ((Expr.division false false true x (.lit d)).eval e) := by
  rw [Expr.eval]
  cases x.eval e with
  | poison => trivial
  | val a =>
    simp only [Expr.eval, strict, indexInRange, divRem, Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_umod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) h

theorem unreachableInsert (idx : BitVec i) (j : Nat) (x old : Value w)
    (h : 2^i ≤ j) : (if idx.toNat = j then x else old) = old :=
  ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le idx.isLt h))

theorem extendedIndex (x : Value k) (h : 2^k ≤ n) (hw : k ≤ i) :
    indexInRange (i := i) n (resizeVal false x) := by
  cases x with
  | poison => trivial
  | val x =>
    simp only [resizeVal, Bool.false_eq_true, ite_false, indexInRange, BitVec.toNat_setWidth_of_le hw]
    exact Nat.lt_of_lt_of_le x.isLt h

/-- The consumer adds an unsigned range test to each inserted lane for wide indices. -/
theorem insertInRange (idx : Value i) (j : BitVec i) (x old fallback : Value w)
    (hn : n < 2^i)
    (h : indexInRange n idx) :
    choose (compareVal .eq idx (.val j)) x
      (choose (compareVal .ult idx (.val (BitVec.ofNat i n))) old fallback) =
      choose (compareVal .eq idx (.val j)) x old := by
  cases idx with
  | poison => rfl
  | val x =>
    change x.toNat < n at h
    have lt : x.ult (BitVec.ofNat i n) := by
      simpa [BitVec.ult_iff_toNat_lt, Nat.mod_eq_of_lt hn] using h
    simp [compareVal, lt, choose]

/-- A poison index poisons the first select. Otherwise a lane always matches. -/
theorem extractInRange (idx : Value i) (lane : BitVec i → Value w) (fallback : Value w)
    (hn : 0 < n) (h : indexInRange n idx) :
    extractLane idx lane fallback ((List.range n).map (BitVec.ofNat i)) =
      match (generalizing := false) idx with
      | .val x => lane x
      | .poison => .poison := by
  cases idx with
  | val x =>
    apply extractPresent
    exact List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr h, by simp⟩
  | poison =>
    generalize he : (List.range n).map (BitVec.ofNat i) = indices
    cases indices with
    | nil => have := congrArg List.length he; simp at this; omega
    | cons j js => rfl

theorem extractExhaustive (idx : Value i) (lane : BitVec i → Value w) (fallback : Value w) :
    extractLane idx lane fallback ((List.range (2^i)).map (BitVec.ofNat i)) =
      match (generalizing := false) idx with
      | .val x => lane x
      | .poison => .poison := by
  apply extractInRange (n := 2^i) idx lane fallback (Nat.pow_pos (by decide))
  cases idx with
  | poison => trivial
  | val x => exact x.isLt

#print axioms remainderIndex
#print axioms unreachableInsert
#print axioms maskedIndex
#print axioms extendedIndex
#print axioms insertInRange
#print axioms extractInRange
#print axioms extractExhaustive

end GMIR
