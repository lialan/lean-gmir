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



/-- Alignment alone cannot justify changing a volatile event's width. -/
theorem forbidWiden (size wide align : Nat) (h : size < wide ∧ size < align)
    (addr : Nat) :
    size < align ∧ ¬ observesLoads true [(addr, size)] [(addr, wide)] := by
  exact ⟨h.2, by simp [observesLoads, Nat.ne_of_lt h.1]⟩

/-- The counter wraps at i32. Only the mask is shared after reconvergence. -/
def countedLoop {w : Nat} (live acc : BitVec w) (counter : BitVec 32) :
    List (BitVec w) → BitVec w × BitVec 32
  | [] => (acc, counter)
  | m :: ms =>
    if live = 0 then (acc, counter) else
      countedLoop (live &&& ~~~m) (acc ||| (live &&& m)) (counter + 1) ms

theorem countedExit (w : Nat) (live : BitVec w) (steps : List (BitVec w × Nat)) :
    let mask := (countedLoop live 0 0 (steps.map Prod.fst)).1
    ∀ lane : Fin w, mask.getLsbD lane.val =
      (live.getLsbD lane.val && (capture lane steps).isSome) := by
  have erase (ms : List (BitVec w)) (l a : BitVec w) (c : BitVec 32) :
      (countedLoop l a c ms).1 = loopPhi l a ms := by
    induction ms generalizing l a c with
    | nil => rfl
    | cons m ms ih =>
      rw [countedLoop, loopPhi]
      split
      · rfl
      · exact ih _ _ _
  dsimp only
  rw [erase]
  exact (waveExit w live steps).2

/-- Record the post-increment value carried by each exit edge. -/
def counterSteps {w : Nat} (counter : BitVec 32) :
    List (BitVec w) → List (BitVec w × Nat)
  | [] => []
  | m :: ms => (m, (counter + 1).toNat) :: counterSteps (counter + 1) ms

/-- The exit mask records exactly the live lanes with a captured count.
    Two lanes can leave with different counts despite sharing the mask. -/
theorem countedMask (w : Nat) (live : BitVec w) (steps : List (BitVec w)) :
    let mask := (countedLoop live 0 0 steps).1
    mask = live &&& steps.foldr (· ||| ·) 0 ∧
    ∀ lane : Fin w, mask.getLsbD lane.val =
      (live.getLsbD lane.val && (capture lane (counterSteps 0 steps)).isSome) := by
  have erase (c : BitVec 32) : (counterSteps c steps).map Prod.fst = steps := by
    induction steps generalizing c with
    | nil => rfl
    | cons m ms ih => simp [counterSteps, ih]
  have h := countedExit w live (counterSteps 0 steps)
  rw [erase] at h
  refine ⟨?_, h⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h ⟨i, hi⟩, ← exitRead, exitMask, erase]

theorem countedDivergence :
    let steps : List (BitVec 64) := [1, 2]
    let trace := counterSteps 0 steps
    countedLoop 3 0 0 steps = (3, 2) ∧
    capture 0 trace = some 1 ∧ capture 1 trace = some 2 ∧
    capture 2 trace = none ∧ capture 0 (counterSteps (-1) steps) = some 0 := by decide

/-- A finite trace witnesses why the counter must stay on the temporal
    divergence list. The mask instead agrees with per-lane capture for
    every finite trace, including early termination. -/
theorem classifyExit (w : Nat) (hw : w = 32 ∨ w = 64)
    (live : BitVec w) (steps : List (BitVec w)) :
    (∀ lane : Fin w, (countedLoop live 0 0 steps).1.getLsbD lane.val =
      (live.getLsbD lane.val && (capture lane (counterSteps 0 steps)).isSome)) ∧
    (∃ trace : List (BitVec w), ∃ i j : Fin w,
      (countedLoop 3 0 0 trace).1 = 3 ∧
      capture i (counterSteps 0 trace) = some 1 ∧
      capture j (counterSteps 0 trace) = some 2) := by
  refine ⟨(countedMask w live steps).2, ?_⟩
  rcases hw with rfl | rfl
  all_goals exact ⟨[1, 2], 0, 1, by decide⟩

inductive ConstantUse where
  | divergentPhi | uniformPhi | other
  deriving DecidableEq

def useVGPR (uses : List ConstantUse) : Bool :=
  !uses.isEmpty && uses.all (· == .divergentPhi)

/-- Users are the complete non-debug use list, with PHI uniformity
    supplied at the definition. On a taken edge a broadcast constant
    and the original scalar agree for each incoming active lane. -/
theorem constantBank (width : Nat) (uses : List ConstantUse) (vgpr : Bool)
    (policy : useVGPR uses = vgpr)
    (x : BitVec width) (edge : Nat → Bool) (other : Nat → BitVec width)
    (written : Nat → BitVec width) (copy : ∀ i, edge i → written i = x) :
    (vgpr = true ↔ uses ≠ [] ∧ ∀ u ∈ uses, u = .divergentPhi) ∧
    (fun i => if edge i then written i else other i) =
      (fun i => if edge i then x else other i) := by
  constructor
  · rw [← policy]
    cases uses <;> simp [useVGPR]
  · funext i
    split
    · exact copy i (by assumption)
    · rfl

/-- An inreg value is uniform over the current active lanes. Inactive
    lanes are unconstrained. Both reads require a nonempty EXEC. -/
theorem readAnyLane (w : Nat) (active : BitVec w) (x : Fin w → BitVec 32)
    (uniform : ∀ i j : Fin w, active.getLsbD i.val → active.getLsbD j.val → x i = x j)
    (first anyLane : Fin w) (hf : active.getLsbD first.val)
    (ha : active.getLsbD anyLane.val) :
    x first = x anyLane ∧ ∀ i : Fin w, active.getLsbD i.val → x anyLane = x i :=
  ⟨uniform first anyLane hf ha, fun i hi => uniform anyLane i ha hi⟩

/-- Choose the first active lane in increasing lane order. No result is
    promised for an empty EXEC mask. -/
def firstActive {w : Nat} (active : BitVec w) : Option (Fin w) :=
  (List.finRange w).find? fun lane => active.getLsbD lane.val

theorem readFirstUniform (w : Nat) (active : BitVec w) (x : Fin w → BitVec 32)
    (uniform : ∀ i j : Fin w, active.getLsbD i.val → active.getLsbD j.val → x i = x j)
    (anyLane : Fin w) (ha : active.getLsbD anyLane.val) :
    (firstActive active).map x = some (x anyLane) ∧
    ∀ i : Fin w, active.getLsbD i.val → x anyLane = x i := by
  unfold firstActive
  cases h : (List.finRange w).find? (fun i => active.getLsbD i.val) with
  | none => exact False.elim (List.find?_eq_none.mp h anyLane (List.mem_finRange anyLane) ha)
  | some i =>
    have hi := List.find?_some (p := fun j : Fin w => active.getLsbD j.val) h
    obtain ⟨eq, all⟩ := readAnyLane w active x uniform i anyLane hi ha
    exact ⟨congrArg some eq, all⟩

theorem divergentReads :
    let x := fun i : Fin 32 => BitVec.ofNat 32 i.val
    firstActive (0#32) = none ∧
    (firstActive (6#32)).map x = some 1 ∧
    (6#32).getLsbD 2 ∧ (firstActive (6#32)).map x ≠ some (x 2) := by decide

end GMIR.Legalizer
