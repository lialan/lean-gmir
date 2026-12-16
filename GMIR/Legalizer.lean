import GMIR.Region

namespace GMIR.Legalizer

/-- Tail-undisturbed vslideup with all active mask bits set. The temporary
    has only lane zero initialized by vfmv.s.f. -/
def slide {w n : Nat} (v : Fin n → Value w) (tmp : Nat → Value w)
    (offset vl : Nat) (i : Fin n) :=
  if offset ≤ i.val ∧ i.val < vl then tmp (i.val - offset) else v i

theorem insertFP {w factor scale : Nat} (v : Fin (scale * factor) → Value w)
    (idx : Fin (scale * factor)) (tmp : Nat → Value w) (x : Value w)
    (h : tmp 0 = x) :
    slide v tmp idx.val (idx.val + 1) = fun i => if i = idx then x else v i := by
  funext i
  unfold slide
  by_cases hi : i = idx
  · simp [hi,h]
  · simp [hi, show ¬(idx.val ≤ i.val ∧ i.val < idx.val + 1) by omega]

/-- Sequential CMPX instructions intersect EXEC with each comparison. -/
def cmpx {w : Nat} (exec : BitVec w) (tests : List (BitVec w)) :=
  tests.foldl (· &&& ·) exec

theorem cmpxMask {w : Nat} (exec : BitVec w) (tests : List (BitVec w)) :
    cmpx exec tests = exec &&& tests.foldr (· &&& ·) (BitVec.allOnes w) := by
  induction tests generalizing exec with
  | nil => simp [cmpx]
  | cons a l ih => simpa [cmpx, BitVec.and_assoc] using ih (exec &&& a)

/-- The old XOR and the new ANDN2 agree on the remaining lanes. -/
theorem waterfall {w : Nat} (exec : BitVec w) (tests : List (BitVec w)) :
    exec ^^^ cmpx exec tests = exec &&& ~~~(cmpx exec tests) := by
  rw [cmpxMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]
  grind

/-- Byte offsets touched by a list of (offset, size) load events. This
    observation forgets event boundaries, ordering constraints and faults. -/
def bytes (events : List (Nat × Nat)) :=
  events.flatMap fun (offset, size) => (List.range size).map (offset + ·)

theorem volatileV3I16 :
    bytes [(0,2),(2,2),(4,2)] = bytes [(0,6)] ∧
    bytes [(0,8)] ≠ bytes [(0,6)] := by decide

end GMIR.Legalizer
