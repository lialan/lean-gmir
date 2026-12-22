import GMIR.VectorLanes

/-!
Lane-wise operations with two results (Phase 2.7, C4): `G_UADDO`, `G_SDIVREM` and the other instructions of
`Overflow`, `Carry` and `divRem`.

There is no second semantics here. The two results of lane `k` are the two scalar rules on lane `k` of the
operands. The program has the two instructions of a lane next to each other, as for the scalar instruction,
so they are the two parts of one evaluation.
-/

namespace GMIR
open VectorOp (Outside Same exec_cons)

/-- `first` and `second` read operand `j` as the register `j`. `srcs` has the lanes of each operand. -/
structure LanePair where
  w : Nat
  v : Nat
  first : Expr w
  second : Expr v
  srcs : List (List Nat)
  n : Nat

namespace LanePair

/-- The two lane-wise operations that give the results. -/
def left (op : LanePair) : LaneOp := ⟨op.w, op.first, op.srcs, op.n⟩
def right (op : LanePair) : LaneOp := ⟨op.v, op.second, op.srcs, op.n⟩

def steps (op : LanePair) : List Nat → Nat → List Inst
  | [], _ => []
  | k :: ks, b => ⟨op.w, b, op.first.subst fun _ j => .input (LaneOp.pick op.srcs k j)⟩ ::
      ⟨op.v, b + 1, op.second.subst fun _ j => .input (LaneOp.pick op.srcs k j)⟩ :: steps op ks (b + 2)

def lower (b : Nat) (op : LanePair) : List Inst := op.steps (List.range op.n) b

/-- The registers of the two result vectors. -/
def firsts (b : Nat) (op : LanePair) : List Nat := (List.range op.n).map fun k => b + 2 * k
def seconds (b : Nat) (op : LanePair) : List Nat := (List.range op.n).map fun k => b + 2 * k + 1

theorem same_pull {op : LanePair} {b k : Nat} {s t : Regs} (pos : 0 < b)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b (2 * op.n) r) (st : Same b (2 * op.n) s t) :
    t.pull (LaneOp.pick op.srcs k) = s.pull (LaneOp.pick op.srcs k) := by
  funext w j
  exact st w _ (LaneOp.pick_fresh pos fresh k j)

theorem steps_sound (op : LanePair) (b : Nat) (s : Regs) (pos : 0 < b)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b (2 * op.n) r) :
    ∀ (ks : List Nat) (c : Nat) (t : Regs), b ≤ c → c + 2 * ks.length ≤ b + 2 * op.n → Same b (2 * op.n) s t →
      (∀ k ∈ ks, op.left.trapsAt s k = false ∧ op.right.trapsAt s k = false) →
      ∃ u, execInsts (op.steps ks c) t = some u ∧ Same c (2 * ks.length) t u ∧
        ∀ i k, ks[i]? = some k →
          u op.w (c + 2 * i) = op.first.eval (s.pull (LaneOp.pick op.srcs k)).env ∧
          u op.v (c + 2 * i + 1) = op.second.eval (s.pull (LaneOp.pick op.srcs k)).env := by
  intro ks
  induction ks with
  | nil => intro c t _ _ _ _; exact ⟨t, rfl, fun _ _ _ => rfl, by simp⟩
  | cons k ks ih =>
    intro c t lo hi st runs
    simp only [List.length_cons] at hi
    have here := runs k (by simp)
    simp only [LaneOp.trapsAt, left, right] at here
    have pull := same_pull (k := k) pos fresh st
    have put : ∀ (r : Regs) (w c' : Nat) (x : Value w), b ≤ c' → c' < b + 2 * op.n → Same b (2 * op.n) s r →
        Same b (2 * op.n) s (r.set w c' x) := by
      intro r w c' x lo' hi' h w' i out
      rw [VectorOp.set_id _ _ _ _ _ _ (by unfold Outside at out; omega)]
      exact h w' i out
    have st1 := put t op.w c (op.first.eval (s.pull (LaneOp.pick op.srcs k)).env) lo (by omega) st
    have pull1 := same_pull (k := k) pos fresh st1
    have st2 := put _ op.v (c + 1) (op.second.eval (s.pull (LaneOp.pick op.srcs k)).env) (by omega) (by omega) st1
    obtain ⟨u, run, same, values⟩ := ih (c + 2) _ (by omega) (by omega) st2 fun k' h => runs k' (by simp [h])
    refine ⟨u, ?_, ?_, ?_⟩
    · show execInsts (⟨op.w, c, _⟩ :: ⟨op.v, c + 1, _⟩ :: op.steps ks (c + 2)) t = some u
      rw [VectorOp.exec_step t _ _ _ _ _ (by rw [Expr.traps_rename, pull]; exact here.1)
        (by rw [Expr.eval_rename, pull])]
      rw [VectorOp.exec_step _ _ _ _ _ _ (by rw [Expr.traps_rename, pull1]; exact here.2)
        (by rw [Expr.eval_rename, pull1])]
      exact run
    · intro w' r out
      simp only [List.length_cons] at out
      rw [same w' r (by unfold Outside at *; omega), VectorOp.set_id _ _ _ _ _ _ (by unfold Outside at out; omega),
        VectorOp.set_id _ _ _ _ _ _ (by unfold Outside at out; omega)]
    · intro i k' h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_⟩
        · rw [same op.w _ (by unfold Outside; omega), VectorOp.set_id _ _ _ _ _ _ (by omega)]
          simp
        · rw [same op.v _ (by unfold Outside; omega)]
          simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at h
        have := values i k' h
        rw [show c + 2 * (i + 1) = c + 2 + 2 * i by omega]
        exact this

/-- **The instructions compute the two operations** if no lane traps, and change no other register. -/
theorem lower_sound (op : LanePair) (b : Nat) (s : Regs) (pos : 0 < b)
    (runs : ∀ k, k < op.n → op.left.trapsAt s k = false ∧ op.right.trapsAt s k = false)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b (2 * op.n) r) :
    ∃ t, execInsts (op.lower b) s = some t ∧ (op.firsts b).map (t op.w) = op.left.eval s ∧
      (op.seconds b).map (t op.v) = op.right.eval s ∧ Same b (2 * op.n) s t := by
  obtain ⟨t, run, same, values⟩ := steps_sound op b s pos fresh (List.range op.n) b s (Nat.le_refl _) (by simp)
    (fun _ _ _ => rfl) fun k h => runs k (List.mem_range.1 h)
  have at' : ∀ k, k < op.n → _ := fun k h => values k k (by simp [h])
  refine ⟨t, run, ?_, ?_, by simpa using same⟩
  · simp only [firsts, left, LaneOp.eval, List.map_map]
    exact List.map_congr_left fun k h => (at' k (List.mem_range.1 h)).1
  · simp only [seconds, right, LaneOp.eval, List.map_map]
    exact List.map_congr_left fun k h => (at' k (List.mem_range.1 h)).2

/-- **If one lane traps, the instructions have undefined behavior**, also if no other instruction reads that lane. -/
theorem lower_traps (op : LanePair) (b : Nat) (s : Regs) (pos : 0 < b)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b (2 * op.n) r) (k : Nat) (hk : k < op.n)
    (bad : op.left.trapsAt s k = true) : execInsts (op.lower b) s = none := by
  have go : ∀ (ks : List Nat) (c : Nat) (t : Regs), b ≤ c → c + 2 * ks.length ≤ b + 2 * op.n →
      Same b (2 * op.n) s t → k ∈ ks → execInsts (op.steps ks c) t = none := by
    intro ks
    induction ks with
    | nil => intro _ _ _ _ _ h; exact absurd h (by simp)
    | cons x ks ih =>
      intro c t lo hi st mem
      simp only [List.length_cons] at hi
      show execInsts (⟨op.w, c, _⟩ :: ⟨op.v, c + 1, _⟩ :: op.steps ks (c + 2)) t = none
      by_cases one : (op.first.subst fun _ j => .input (LaneOp.pick op.srcs x j)).traps t.env = true
      · simp [execInsts, Inst.exec, one]
      · rw [exec_cons (by simpa using one)]
        by_cases two : (op.second.subst fun _ j => .input (LaneOp.pick op.srcs x j)).traps
            (t.set op.w c ((op.first.subst fun _ j => .input (LaneOp.pick op.srcs x j)).eval t.env)).env = true
        · simp [execInsts, Inst.exec, two]
        · rw [exec_cons (by simpa using two)]
          refine ih (c + 2) _ (by omega) (by omega) ?_ ?_
          · intro w r hr
            have ne : r ≠ c ∧ r ≠ c + 1 := by unfold Outside at hr; omega
            rw [VectorOp.set_id _ _ _ _ _ _ ne.2, VectorOp.set_id _ _ _ _ _ _ ne.1]
            exact st w r hr
          · rcases List.mem_cons.1 mem with rfl | h
            · refine absurd ?_ one
              rw [Expr.traps_rename, same_pull pos fresh st]
              exact bad
            · exact h
  exact go (List.range op.n) b s (Nat.le_refl _) (by simp) (fun _ _ _ => rfl) (List.mem_range.2 hk)

end LanePair
end GMIR
