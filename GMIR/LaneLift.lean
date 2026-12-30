import GMIR.Simulation
import GMIR.Quote

/-!
One proof for all lanes of a fixed vector.

The function reader gives each lane of a fixed vector its own register. So the
statement about a program with vectors of `n` lanes has `n` outputs or more. In
a lane-wise calculation these outputs are one statement about scalars, with
different input registers. `Rule.Valid.lanes` proves that statement once and
uses it for each lane. The number of lanes has no bound in the theorem.

The theorem trusts no list of lane-wise operations. `rule.outputs =
lane.onLanes lanes` says that each output of the wide rule *is* an output of the
lane rule after a change of the input numbers. The kernel checks it on the
expressions that `symExec` computes from the two complete programs. If a result
lane also reads another lane, its expression has one more input. Then the lane
rule must have an output with that input too, or the equation is false.

Each lane keeps its own poison. The lane rule holds for all values of its
inputs, poison included, and lane `k` uses it for the values that lane `k`
reads. No lane is assumed to be defined, and the poison of one lane has no
effect on the statement about another lane (`Output.onLane_local`).
-/

namespace GMIR

/-- Input `j` of the lane rule is input `ids[j]` of the wide rule. -/
def laneSlots (ids : List Nat) : Sym := fun _ j => .input (ids.getD j 0)

/-- One output of the lane rule, on the inputs of one lane. -/
def Output.onLane (o : Output) (ids : List Nat) : Output :=
  ⟨o.width, o.src.subst (laneSlots ids), o.dst.subst (laneSlots ids)⟩

/-- For each output of the wide rule, `lanes` has the output of the lane rule and the inputs that it reads. -/
def Rule.onLanes (lane : Rule) (lanes : List (Nat × List Nat)) : List Output :=
  lanes.filterMap fun (k, ids) => (lane.outputs[k]?).map (·.onLane ids)

/-- The rule of a wide vector, built from the rule of its lanes. -/
def Rule.widen (lane : Rule) (inputs : List Nat) (lanes : List (Nat × List Nat)) : Rule :=
  ⟨inputs, .always, lane.onLanes lanes⟩

/-- An expression reads the values of an environment and not its facts. -/
theorem Expr.eval_facts {read : (w i : Nat) → Value w} {f g : (w i : Nat) → Facts w} {w : Nat}
    (x : Expr w) : x.eval ⟨read, f⟩ = x.eval ⟨read, g⟩ := by
  induction x using Expr.rec (motive_2 := fun _ xs => ∀ v : Nat,
      (xs.eval ⟨read, f⟩ : Value v) = xs.eval ⟨read, g⟩) <;>
    simp only [Expr.eval, Pieces.eval, *]
  all_goals intros
  all_goals simp only [Pieces.eval, *]

/-- The values that one lane reads. The rule has no guard, so the facts carry no information. -/
def laneEnv (ids : List Nat) (e : Env) : Env := plainEnv fun w j => e.read w (ids.getD j 0)

theorem laneEnv_sound (ids : List Nat) (e : Env) : (laneEnv ids e).Sound := by
  intro w i
  refine ⟨by simp [laneEnv, plainEnv], ?_⟩
  cases (laneEnv ids e).read w i <;> simp [laneEnv, plainEnv]

theorem Expr.eval_lane (ids : List Nat) (e : Env) {w : Nat} (x : Expr w) :
    (x.subst (laneSlots ids)).eval e = x.eval (laneEnv ids e) := by
  rw [Expr.eval_subst]
  exact Expr.eval_facts x

/-- The lift. `lane.Valid` is one proof. The number of entries of `lanes` is arbitrary. -/
theorem Rule.Valid.lanes {lane rule : Rule} (valid : lane.Valid) (free : lane.guard = .always)
    (lanes : List (Nat × List Nat)) (same : rule.outputs = lane.onLanes lanes) : rule.Valid := by
  intro e _ _ o member
  rw [same] at member
  obtain ⟨⟨k, ids⟩, _, found⟩ := List.mem_filterMap.mp member
  obtain ⟨p, get, rfl⟩ := Option.map_eq_some_iff.mp found
  have local_ := valid (laneEnv ids e) (laneEnv_sound ids e) (by rw [free]; rfl) p (List.mem_of_getElem? get)
  simpa only [Output.onLane, Expr.eval_lane] using local_

/-- A lane does not see the other lanes: two entry states that agree on the inputs of a lane, poison
    included, give the same two results for it. -/
theorem Output.onLane_local (o : Output) (ids : List Nat) (e e' : Env)
    (same : ∀ w j, e.read w (ids.getD j 0) = e'.read w (ids.getD j 0)) :
    (o.onLane ids).src.eval e = (o.onLane ids).src.eval e' ∧
    (o.onLane ids).dst.eval e = (o.onLane ids).dst.eval e' := by
  have env : laneEnv ids e = laneEnv ids e' := by
    simp only [laneEnv, plainEnv, same]
  simp only [Output.onLane, Expr.eval_lane, env, and_self]

/-- A counterexample to the lane rule on the inputs of one lane. The other inputs are zero, so the
    difference is visible in one place. This is a proposal: `Assignment.refute` checks it on the wide rule. -/
def Assignment.onLane (a : Assignment) (ids : List Nat) : Assignment := fun w i =>
  match ids.idxOf? i with
  | some j => a w j
  | none => ⟨.val 0, ⟨0, 0⟩, by simp [Facts.Contains]⟩

/-- An output with a mismatch. The old value is not poison and the new value is different. -/
def Rule.mismatch (r : Rule) (a : Assignment) (k : Nat) : Bool :=
  match (r.observations a)[k]? with
  | some (x, y) => x.isSome && x != y
  | none => false

/-- The inputs of the first lane that has the mismatch. -/
def Rule.badLane (lane : Rule) (a : Assignment) (lanes : List (Nat × List Nat)) : List Nat :=
  ((lanes.find? fun (k, _) => lane.mismatch a k).map (·.2)).getD []

end GMIR
