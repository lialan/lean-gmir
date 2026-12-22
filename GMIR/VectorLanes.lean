import GMIR.Vector
import GMIR.Rename

/-!
Lane-wise operations and integer reductions on fixed-length vectors (Phase 2.7, C4 and C5).

There is no second semantics here. A lane-wise operation is one scalar rule, an
`Expr` over the operand numbers 0, 1 and 2, and lane `k` of the result is the value
of that rule on lane `k` of the operands. So a change of a scalar rule or of a flag
changes each vector form with it. A reduction is a chain of the scalar operation.

* `LaneOp.lower_sound` and `Reduction.lower_sound` prove that the instructions of
  the importer (`integration/region_vector_ops.py`) compute these operations, for
  each number of lanes, each width and each poison lane.
* The laws at the end say what a neighbor lane, the order of the lanes and the
  neutral element can change.
-/

namespace GMIR
open VectorOp (number number_sound number_length upFrom upFrom_succ Outside Same exec_cons exec_step)

/-! ## Lane-wise operations -/

/-- `rule` reads operand `j` as the register `j`. `srcs` has the lanes of each operand. A scalar operand of a
    vector operation, as the condition of `G_SELECT`, has its register once for each lane. -/
structure LaneOp where
  w : Nat
  rule : Expr w
  srcs : List (List Nat)
  n : Nat

namespace LaneOp

/-- The register of lane `k` of operand `j`. -/
def pick (srcs : List (List Nat)) (k j : Nat) : Nat := (srcs.getD j []).getD k 0

/-- Lane `k` is the scalar rule on lane `k` of each operand. -/
def eval (s : Regs) (op : LaneOp) : Lanes op.w :=
  (List.range op.n).map fun k => op.rule.eval (s.pull (pick op.srcs k)).env

def lower (b : Nat) (op : LaneOp) : List Inst :=
  number op.w ((List.range op.n).map fun k => op.rule.subst fun _ j => .input (pick op.srcs k j)) b

def results (b : Nat) (op : LaneOp) : List Nat := upFrom op.n b

/-- Lane `k` has undefined behavior: a division by zero, for example. Then the complete operation has it. -/
def trapsAt (s : Regs) (op : LaneOp) (k : Nat) : Bool := op.rule.traps (s.pull (pick op.srcs k)).env

theorem pick_fresh {srcs : List (List Nat)} {b n : Nat} (pos : 0 < b)
    (fresh : ∀ src ∈ srcs, ∀ r ∈ src, Outside b n r) (k j : Nat) : Outside b n (pick srcs k j) := by
  have zero : Outside b n 0 := Or.inl pos
  unfold pick
  by_cases hj : j < srcs.length
  · have mem : srcs.getD j [] ∈ srcs := by simp [List.getD, hj]
    by_cases hk : k < (srcs.getD j []).length
    · exact fresh _ mem _ (VectorOp.getD_mem hk)
    · rwa [show (srcs.getD j []).getD k 0 = 0 by
        rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl]
  · rwa [show srcs.getD j [] = [] by rw [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl]

/-- **The instructions of a lane-wise operation compute it** if no lane traps, and change no other register. -/
theorem lower_sound (op : LaneOp) (b : Nat) (s : Regs) (runs : ∀ k, k < op.n → op.trapsAt s k = false) (pos : 0 < b)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b op.n r) :
    ∃ t, execInsts (op.lower b) s = some t ∧ (op.results b).map (t op.w) = op.eval s ∧ Same b op.n s t := by
  have h := number_sound ((List.range op.n).map fun k => op.rule.subst fun _ j => .input (pick op.srcs k j))
    (op.eval s) b s (by simp [eval]) (by
      intro k e x he hx t st
      simp only [eval, List.getElem?_map, Option.map_eq_some_iff] at he hx
      obtain ⟨i, hi, rfl⟩ := he
      obtain ⟨i', hi', rfl⟩ := hx
      obtain rfl : i = i' := by rw [hi] at hi'; exact Option.some.inj hi'
      have same : t.pull (pick op.srcs i) = s.pull (pick op.srcs i) := by
        funext w j
        exact st w _ (by simpa using pick_fresh pos fresh i j)
      have lt : i < op.n := List.mem_range.1 (List.mem_of_getElem? hi)
      exact ⟨by rw [Expr.traps_rename, same]; exact runs i lt, by rw [Expr.eval_rename, same]⟩)
  simpa [lower, results] using h

/-- **If one lane traps, the instructions have undefined behavior**, also if the other lanes are defined. -/
theorem lower_traps (op : LaneOp) (b : Nat) (s : Regs) (pos : 0 < b)
    (fresh : ∀ src ∈ op.srcs, ∀ r ∈ src, Outside b op.n r) (k : Nat) (hk : k < op.n) (bad : op.trapsAt s k = true) :
    execInsts (op.lower b) s = none := by
  have go : ∀ (ks : List Nat) (c : Nat) (t : Regs), b ≤ c → c + ks.length ≤ b + op.n → Same b op.n s t → k ∈ ks →
      execInsts (number op.w (ks.map fun k => op.rule.subst fun _ j => .input (pick op.srcs k j)) c) t = none := by
    intro ks
    induction ks with
    | nil => intro _ _ _ _ _ h; exact absurd h (by simp)
    | cons x ks ih =>
      intro c t lo hi st mem
      simp only [List.length_cons] at hi
      show execInsts (⟨op.w, c, _⟩ :: number op.w (ks.map _) (c + 1)) t = none
      by_cases trap : (op.rule.subst fun _ j => .input (pick op.srcs x j)).traps t.env = true
      · simp [execInsts, Inst.exec, trap]
      · rw [exec_cons (by simpa using trap)]
        refine ih (c + 1) _ (by omega) (by omega) ?_ ?_
        · intro w r hr
          have ne : r ≠ c := by unfold Outside at hr; omega
          rw [VectorOp.set_id _ _ _ _ _ _ ne]
          exact st w r hr
        · rcases List.mem_cons.1 mem with rfl | h
          · refine absurd ?_ trap
            have same : t.pull (pick op.srcs k) = s.pull (pick op.srcs k) := by
              funext w j
              exact st w _ (pick_fresh pos fresh k j)
            rw [Expr.traps_rename, same]
            exact bad
          · exact h
  exact go (List.range op.n) b s (Nat.le_refl _) (by simp) (fun _ _ _ => rfl) (List.mem_range.2 hk)

/-! ### The typed form of each number of operands -/

theorem eval_unary {w v : Nat} {rule : Expr w} {f : Value v → Value w} (a : List Nat) (s : Regs)
    (h : ∀ r : Regs, rule.eval r.env = f (r v 0)) :
    eval s ⟨w, rule, [a], a.length⟩ = (a.map (s v)).map f := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < a.length <;> simp [eval, h, Regs.pull, pick, hk]

theorem eval_binary {w v u : Nat} {rule : Expr w} {f : Value v → Value u → Value w} (a c : List Nat) (s : Regs)
    (len : a.length = c.length) (h : ∀ r : Regs, rule.eval r.env = f (r v 0) (r u 1)) :
    eval s ⟨w, rule, [a, c], a.length⟩ = List.zipWith f (a.map (s v)) (c.map (s u)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < a.length
  · have hc : k < c.length := len ▸ hk
    simp [eval, h, Regs.pull, pick, hk, hc, List.getElem?_zipWith]
  · simp [eval, hk, List.getElem?_zipWith]

/-- `G_ADD` and each other operation of `Op`, without a flag. -/
theorem eval_bin {w : Nat} (op : Op) (a c : List Nat) (s : Regs) (len : a.length = c.length) :
    eval s ⟨w, .bin op (.input 0) (.input 1), [a, c], a.length⟩ =
      List.zipWith op.eval (a.map (s w)) (c.map (s w)) :=
  eval_binary a c s len fun _ => rfl

theorem eval_compare {w : Nat} (p : Pred) (a c : List Nat) (s : Regs) (len : a.length = c.length) :
    eval s ⟨1, .cmp p (.input 0 : Expr w) (.input 1), [a, c], a.length⟩ =
      List.zipWith (compareVal p) (a.map (s w)) (c.map (s w)) :=
  eval_binary a c s len fun _ => rfl

theorem eval_resize {w v : Nat} (signed : Bool) (a : List Nat) (s : Regs) :
    eval s ⟨w, .resize signed (.input 0 : Expr v), [a], a.length⟩ = (a.map (s v)).map (resizeVal signed) :=
  eval_unary a s fun _ => rfl

/-- `G_SELECT` with one condition for each lane. -/
theorem eval_select {w : Nat} (c x y : List Nat) (s : Regs) (k : Nat) (hc : k < c.length) (hx : k < x.length)
    (hy : k < y.length) :
    (eval s ⟨w, .select (.input 0) (.input 1) (.input 2), [c, x, y], c.length⟩)[k]? =
      some (choose (s 1 c[k]) (s w x[k]) (s w y[k])) := by
  simp [eval, Expr.eval, Regs.pull, Regs.env, pick, hc, hx, hy]

/-- `G_SELECT` with a scalar condition gives one of the two vectors, or poison lanes only. -/
theorem eval_select_whole {w : Nat} (c : Nat) (x y : List Nat) (s : Regs) (len : x.length = y.length) :
    eval s ⟨w, .select (.input 0) (.input 1) (.input 2), [List.replicate x.length c, x, y], x.length⟩ =
      match s 1 c with
      | .poison => List.replicate x.length .poison
      | .val b => if b = 1 then x.map (s w) else y.map (s w) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < x.length
  · have hy : k < y.length := len ▸ hk
    cases h : s 1 c with
    | poison => simp [eval, Expr.eval, Regs.pull, Regs.env, pick, hk, choose, h]
    | val b =>
      by_cases e : b = 1#1 <;> simp [eval, Expr.eval, Regs.pull, Regs.env, pick, hk, hy, choose, h, e]
  · cases h : s 1 c with
    | poison => simp [eval, hk]
    | val b =>
      have hy : ¬ k < y.length := len ▸ hk
      by_cases e : b = 1#1
      · simp [eval, e, hk]
      · simp [eval, e, hk, List.getElem?_eq_none (Nat.le_of_not_lt hy)]

/-- 27C10, 27C11 and 27C13: lane `k` reads only lane `k` of the operands. Another lane can overflow or be poison. -/
theorem eval_local (op : LaneOp) (s t : Regs) (k : Nat) (h : ∀ w j, s w (pick op.srcs k j) = t w (pick op.srcs k j)) :
    (eval s op)[k]? = (eval t op)[k]? := by
  have same : s.pull (pick op.srcs k) = t.pull (pick op.srcs k) := by funext w j; exact h w j
  by_cases hk : k < op.n <;> simp [eval, hk, same]

end LaneOp

/-! ## Reductions -/

/-- A chain of the operation from the first lane. A vector has at least two lanes. -/
def Lanes.reduce {w : Nat} (op : Op) : Lanes w → Value w
  | [] => .poison
  | x :: xs => xs.foldl op.eval x

/-- `src` has the lanes. -/
structure Reduction where
  w : Nat
  op : Op
  src : List Nat

namespace Reduction

def eval (s : Regs) (r : Reduction) : Value r.w := Lanes.reduce r.op (r.src.map (s r.w))

/-- `acc` has the result for the earlier lanes. -/
def steps (w : Nat) (op : Op) : Nat → List Nat → Nat → List Inst
  | _, [], _ => []
  | acc, x :: rest, b => ⟨w, b, .bin op (.input acc) (.input x)⟩ :: steps w op b rest (b + 1)

def lower (b : Nat) (r : Reduction) : List Inst :=
  match r.src with
  | [] => []
  | x :: rest => steps r.w r.op x rest b

/-- The register of the result. -/
def result (b : Nat) (r : Reduction) : Nat := b + r.src.length - 2

theorem steps_sound (w : Nat) (op : Op) : ∀ (xs : List Nat) (acc b : Nat) (s : Regs), xs ≠ [] →
    (∀ r ∈ xs, Outside b xs.length r) →
    ∃ t, execInsts (steps w op acc xs b) s = some t ∧
      t w (b + xs.length - 1) = (xs.map (s w)).foldl op.eval (s w acc) ∧ Same b xs.length s t
  | [], _, _, _, ne, _ => absurd rfl ne
  | x :: rest, acc, b, s, _, fresh => by
    let v := op.eval (s w acc) (s w x)
    have first : execInsts (steps w op acc (x :: rest) b) s = execInsts (steps w op b rest (b + 1)) (s.set w b v) :=
      exec_step s w b (.bin op (.input acc) (.input x)) _ v rfl rfl
    have here : Same b 1 s (s.set w b v) := Same.set _ _ _ _
    cases rest with
    | nil =>
      refine ⟨s.set w b v, first, ?_, here⟩
      show (s.set w b v) w b = v
      exact Regs.set_same _ _ _ _
    | cons y ys =>
      obtain ⟨t, run, value, same⟩ := steps_sound w op (y :: ys) b (b + 1) (s.set w b v) (by simp) (by
        intro r hr
        have := fresh r (.tail _ hr)
        simp only [List.length_cons] at *
        unfold Outside at *
        omega)
      refine ⟨t, first.trans run, ?_, here.trans same (by simp only [List.length_cons]; omega)⟩
      rw [show b + (x :: y :: ys).length - 1 = b + 1 + (y :: ys).length - 1 by simp only [List.length_cons]; omega,
        value, Regs.set_same]
      have lanes : (y :: ys).map ((s.set w b v) w) = (y :: ys).map (s w) := by
        apply List.map_congr_left
        intro r hr
        have := fresh r (.tail _ hr)
        exact here w r (by simp only [List.length_cons] at *; unfold Outside at *; omega)
      rw [lanes]
      rfl

/-- **The instructions of a reduction compute it**, and change no other register. -/
theorem lower_sound (r : Reduction) (b : Nat) (s : Regs) (two : 2 ≤ r.src.length)
    (fresh : ∀ x ∈ r.src, Outside b (r.src.length - 1) x) :
    ∃ t, execInsts (r.lower b) s = some t ∧ t r.w (r.result b) = r.eval s ∧ Same b (r.src.length - 1) s t := by
  obtain ⟨w, op, src⟩ := r
  match src, two, fresh with
  | x :: y :: rest, _, fresh =>
    obtain ⟨t, run, value, same⟩ := steps_sound w op (y :: rest) x b s (by simp) fun r hr =>
      fresh r (.tail _ hr)
    refine ⟨t, run, ?_, same⟩
    show t w (b + (rest.length + 1 + 1) - 2) = _
    rw [show b + (rest.length + 1 + 1) - 2 = b + (y :: rest).length - 1 by simp only [List.length_cons]; omega]
    exact value

end Reduction

/-! ### The nine operations -/

/-- The operation of each `G_VECREDUCE_*`, with the element that `getNeutralElementForVecReduce` in
    `LegalizerHelper.cpp` uses. -/
def Op.neutral (w : Nat) : Op → Option (BitVec w)
  | .add | .or | .xor | .umax => some 0#w
  | .mul => some 1#w
  | .and | .umin => some (BitVec.allOnes w)
  | .smax => some (BitVec.intMin w)
  | .smin => some (BitVec.intMax w)
  | _ => none

section Laws
variable {w : Nat}

theorem strict_comm {f : BitVec w → BitVec w → BitVec w} (h : ∀ x y, f x y = f y x) (a b : Value w) :
    strict f a b = strict f b a := by
  cases a <;> cases b <;> simp [strict, h]

theorem strict_assoc {f : BitVec w → BitVec w → BitVec w} (h : ∀ x y z, f (f x y) z = f x (f y z))
    (a b c : Value w) : strict f (strict f a b) c = strict f a (strict f b c) := by
  cases a <;> cases b <;> cases c <;> simp [strict, h]

theorem smax_toInt (x y : BitVec w) : (if x.slt y then y else x).toInt = max x.toInt y.toInt := by
  by_cases h : x.toInt < y.toInt <;> simp [BitVec.slt, h] <;> omega

theorem smin_toInt (x y : BitVec w) : (if x.slt y then x else y).toInt = min x.toInt y.toInt := by
  by_cases h : x.toInt < y.toInt <;> simp [BitVec.slt, h] <;> omega

theorem umax_toNat (x y : BitVec w) : (if x.ult y then y else x).toNat = max x.toNat y.toNat := by
  by_cases h : x.toNat < y.toNat <;> simp [BitVec.ult, h] <;> omega

theorem umin_toNat (x y : BitVec w) : (if x.ult y then x else y).toNat = min x.toNat y.toNat := by
  by_cases h : x.toNat < y.toNat <;> simp [BitVec.ult, h] <;> omega

/-- The operations of a reduction are commutative and associative, so no order of the lanes is special. -/
theorem Op.reduces (op : Op) (h : (op.neutral w).isSome) :
    (∀ a b : Value w, op.eval a b = op.eval b a) ∧
      ∀ a b c : Value w, op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases op <;> first | (simp [Op.neutral] at h; done) | skip
  · exact ⟨strict_comm BitVec.and_comm, strict_assoc BitVec.and_assoc⟩
  · exact ⟨strict_comm BitVec.or_comm, strict_assoc BitVec.or_assoc⟩
  · exact ⟨strict_comm BitVec.xor_comm, strict_assoc BitVec.xor_assoc⟩
  · exact ⟨strict_comm BitVec.add_comm, strict_assoc BitVec.add_assoc⟩
  · exact ⟨strict_comm BitVec.mul_comm, strict_assoc BitVec.mul_assoc⟩
  · exact ⟨strict_comm fun x y => BitVec.eq_of_toInt_eq (by simp only [smax_toInt]; omega),
      strict_assoc fun x y z => BitVec.eq_of_toInt_eq (by simp only [smax_toInt]; omega)⟩
  · exact ⟨strict_comm fun x y => BitVec.eq_of_toInt_eq (by simp only [smin_toInt]; omega),
      strict_assoc fun x y z => BitVec.eq_of_toInt_eq (by simp only [smin_toInt]; omega)⟩
  · exact ⟨strict_comm fun x y => BitVec.eq_of_toNat_eq (by simp only [umax_toNat]; omega),
      strict_assoc fun x y z => BitVec.eq_of_toNat_eq (by simp only [umax_toNat]; omega)⟩
  · exact ⟨strict_comm fun x y => BitVec.eq_of_toNat_eq (by simp only [umin_toNat]; omega),
      strict_assoc fun x y z => BitVec.eq_of_toNat_eq (by simp only [umin_toNat]; omega)⟩

/-- 27C14: the neutral element changes nothing, also next to a poison lane. -/
theorem Op.neutral_left (op : Op) (u : BitVec w) (h : op.neutral w = some u) (x : Value w) :
    op.eval (.val u) x = x := by
  cases x with
  | poison => cases op <;> first | (simp [Op.neutral] at h; done) | rfl
  | val x =>
    cases op <;> first | (simp [Op.neutral] at h; done) | skip
    all_goals
      simp only [Op.neutral, Option.some.injEq] at h
      subst h
    · simp [Op.eval, band, strict]
    · simp [Op.eval, bor, strict]
    · simp [Op.eval, bxor, strict]
    · simp [Op.eval, GMIR.add, strict]
    · simp [Op.eval, strict]
    · refine congrArg Value.val (BitVec.eq_of_toInt_eq ?_)
      rw [smax_toInt]
      have := BitVec.le_toInt x
      rcases Nat.eq_zero_or_pos w with rfl | pos
      · simp [BitVec.eq_nil x, BitVec.eq_nil (BitVec.intMin 0)]
      · rw [BitVec.toInt_intMin_of_pos pos]; omega
    · refine congrArg Value.val (BitVec.eq_of_toInt_eq ?_)
      rw [smin_toInt]
      have := @BitVec.toInt_lt w x
      rcases Nat.eq_zero_or_pos w with rfl | pos
      · simp [BitVec.eq_nil x]
      · rw [BitVec.toInt_intMax]; omega
    · refine congrArg Value.val (BitVec.eq_of_toNat_eq ?_)
      rw [umax_toNat]; simp
    · refine congrArg Value.val (BitVec.eq_of_toNat_eq ?_)
      rw [umin_toNat, BitVec.toNat_allOnes]
      have := x.isLt
      omega

theorem Op.eval_poison (op : Op) (x : Value w) : op.eval x .poison = .poison ∧ op.eval .poison x = .poison := by
  cases op <;> cases x <;> exact ⟨rfl, rfl⟩

end Laws

namespace Lanes
variable {w : Nat}

theorem foldl_start (op : Op) (h : (op.neutral w).isSome) (a b : Value w) (xs : Lanes w) :
    xs.foldl op.eval (op.eval a b) = op.eval a (xs.foldl op.eval b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, (op.reduces h).2, ih]

/-- 27C14: the reduction can start with the neutral element. -/
theorem reduce_neutral (op : Op) (u : BitVec w) (h : op.neutral w = some u) (xs : Lanes w) (ne : xs ≠ []) :
    reduce op xs = xs.foldl op.eval (.val u) := by
  cases xs with
  | nil => exact absurd rfl ne
  | cons x xs => rw [List.foldl_cons, op.neutral_left u h]; rfl

/-- 27C14: no order of the lanes is special. -/
theorem reduce_perm (op : Op) (h : (op.neutral w).isSome) {xs ys : Lanes w} (p : xs.Perm ys) :
    reduce op xs = reduce op ys := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  by_cases ne : xs = []
  · subst ne; rw [p.nil_eq]
  · have ne' : ys ≠ [] := fun e => ne (by subst e; exact p.eq_nil)
    rw [reduce_neutral op u hu xs ne, reduce_neutral op u hu ys ne']
    exact p.foldl_eq' (fun a _ b _ c => by
      rw [(op.reduces h).2, (op.reduces h).2, (op.reduces h).1 a b]) _

/-- A reduction of a concatenation is the operation on the two reductions, as in a split by the legalizer. -/
theorem reduce_append (op : Op) (h : (op.neutral w).isSome) (xs ys : Lanes w) (hx : xs ≠ []) (hy : ys ≠ []) :
    reduce op (xs ++ ys) = op.eval (reduce op xs) (reduce op ys) := by
  cases xs with
  | nil => exact absurd rfl hx
  | cons x xs =>
    cases ys with
    | nil => exact absurd rfl hy
    | cons y ys =>
      show (xs ++ y :: ys).foldl op.eval x = _
      rw [List.foldl_append, List.foldl_cons, foldl_start op h]
      rfl

/-- 27C14: one poison lane makes the result poison, also for `and` with zero and `mul` with zero. -/
theorem reduce_poison (op : Op) (h : (op.neutral w).isSome) (xs : Lanes w) (bad : .poison ∈ xs) :
    reduce op xs = .poison := by
  have start : ∀ ys : Lanes w, ys.foldl op.eval .poison = .poison := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.foldl_cons, (op.eval_poison y).2, ih]
  have p := List.perm_cons_erase bad
  rw [reduce_perm op h p]
  exact start _

end Lanes

/-! ## Examples of the assignment

The values are those of the assignment. The kernel evaluates them. -/

section Examples

private def bytes (xs : List Nat) : Lanes 8 := xs.map fun x => .val (BitVec.ofNat 8 x)

/-- 27C10: no carry leaves a lane. The sum of the packed bits has another second lane. -/
example : List.zipWith Op.add.eval (bytes [255, 0]) (bytes [1, 0]) = bytes [0, 0] := by decide
example : (0x00ff#16 + 0x0001#16).extractLsb' 8 8 = 1#8 := by decide

/-- 27C12: one condition for each lane skips the poison lanes. -/
example : List.zipWith (fun (c : Value 1) (p : Value 8 × Value 8) => choose c p.1 p.2) [.val 1, .val 0]
    [(.val 1, .poison), (.poison, .val 2)] = bytes [1, 2] := by decide

/-- 27C14: the nine results. -/
example : Lanes.reduce .add (bytes [1, 2, 3, 4]) = .val 10 := by decide
example : Lanes.reduce .mul (bytes [1, 2, 3, 4]) = .val 24 := by decide
example : Lanes.reduce .and (bytes [1, 2, 3, 4]) = .val 0 := by decide
example : Lanes.reduce .or (bytes [1, 2, 3, 4]) = .val 7 := by decide
example : Lanes.reduce .xor (bytes [1, 2, 3, 4]) = .val 4 := by decide
example : Lanes.reduce .smin (bytes [255, 0, 1, 128]) = .val 128 := by decide
example : Lanes.reduce .smax (bytes [255, 0, 1, 128]) = .val 1 := by decide
example : Lanes.reduce .umin (bytes [255, 0, 1, 128]) = .val 0 := by decide
example : Lanes.reduce .umax (bytes [255, 0, 1, 128]) = .val 255 := by decide

end Examples

end GMIR
