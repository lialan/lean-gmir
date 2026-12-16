import GMIR.Legalizer

namespace GMIR.Legalizer

/-- Each iteration records a wave-wide break mask. Retired lanes cannot
    re-enter the loop. An empty execution mask stops the loop. -/
def exits {w : Nat} (live : BitVec w) : List (BitVec w) → BitVec w
  | [] => 0
  | m :: ms =>
    if live = 0 then 0 else
      (live &&& m) ||| exits (live &&& ~~~m) ms

/-- A divergent exit may take arbitrarily many iterations. At reconvergence,
    the accumulated mask contains exactly the lanes that have left. -/
theorem exitMask {w : Nat} (live : BitVec w) (steps : List (BitVec w)) :
    exits live steps = live &&& steps.foldr (· ||| ·) 0 := by
  induction steps generalizing live with
  | nil => simp [exits]
  | cons m ms ih =>
    rw [exits, List.foldr_cons, ih]
    split
    · simp_all
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp
      grind

/-- The loop mask is read after reconvergence. In contrast, the value of
    an ordinary exit PHI can be captured at a different iteration per lane. -/
def capture {w : Nat} (lane : Fin w) : List (BitVec w × Nat) → Option Nat
  | [] => none
  | (m, v) :: rest => if m.getLsbD lane.val then some v else capture lane rest

theorem exitRead {w : Nat} (live : BitVec w) (steps : List (BitVec w × Nat))
    (lane : Fin w) :
    (exits live (steps.map Prod.fst)).getLsbD lane.val =
      (live.getLsbD lane.val && (capture lane steps).isSome) := by
  rw [exitMask, BitVec.getLsbD_and]
  congr 1
  induction steps with
  | nil => simp [capture]
  | cons step rest ih =>
    rcases step with ⟨m, v⟩
    simp [capture]
    split <;> simp_all

/-- The loop-carried if.break mask accumulates the active lanes that
    leave on this iteration. A finite prefix also models an early stop. -/
def loopPhi {w : Nat} (live acc : BitVec w) : List (BitVec w) → BitVec w
  | [] => acc
  | m :: ms =>
    if live = 0 then acc else
      loopPhi (live &&& ~~~m) (acc ||| (live &&& m)) ms

private theorem loopPhi_eq {w : Nat} (live acc : BitVec w) (steps : List (BitVec w)) :
    loopPhi live acc steps = acc ||| exits live steps := by
  induction steps generalizing live acc with
  | nil => simp [loopPhi, exits]
  | cons m ms ih =>
    simp only [loopPhi, exits]
    split
    · simp
    · rw [ih, BitVec.or_assoc]

/-- A single wave register suffices for the exit PHI. Its bits agree
    with independently recording the first exit of each active lane. -/
theorem waveExit (w : Nat) (live : BitVec w) (steps : List (BitVec w × Nat)) :
    let mask := loopPhi live 0 (steps.map Prod.fst)
    mask = live &&& (steps.map Prod.fst).foldr (· ||| ·) 0 ∧
      ∀ lane : Fin w, mask.getLsbD lane.val =
        (live.getLsbD lane.val && (capture lane steps).isSome) := by
  simp [loopPhi_eq]
  exact ⟨exitMask _ _, exitRead _ _⟩

theorem temporalDivergence :
    let steps : List (BitVec 32 × Nat) := [(1, 7), (2, 9)]
    exits 3 (steps.map Prod.fst) = 3 ∧
    capture ⟨0, by decide⟩ steps ≠ capture ⟨1, by decide⟩ steps := by decide

/-- Volatile loads observe access boundaries and order, even when all
    returned bytes coincide. Keep footprint checks separate. -/
def observesLoads (ordered : Bool) (a b : List (Nat × Nat)) : Prop :=
  if ordered then a = b else bytes a = bytes b

theorem volatileEvents :
    observesLoads false [(0,6)] [(0,2),(2,2),(4,2)] ∧
    ¬ observesLoads true [(0,6)] [(0,2),(2,2),(4,2)] ∧
    ¬ observesLoads true [(0,6)] [(0,8)] ∧
    ¬ observesLoads true [(0,2),(2,2)] [(2,2),(0,2)] := by
  simp only [observesLoads, Bool.false_eq_true, ite_false, ite_true]
  decide

end GMIR.Legalizer
