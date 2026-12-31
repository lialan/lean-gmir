import GMIR.MemoryStraight

/-!
Two programs with one block and equal accesses.

`Trail.of` executes a block with symbolic registers. The result, a `Trail`, has the accesses in their order, each with the
expression of its address and of its stored value, and the expressions of the observed registers. A loaded value is a new
input. So a trail contains no register, and an instruction without a use is not in it. `Trail.of_run` says that the trail
has the same exit as the block, for each entry state. Thus two blocks with equal trails have equal exits (`fixedExit.twin`).

The kernel compares the two trails. The comparison does not expand an access into its bytes, so its time grows with
the number of the accesses and not with the size of the access.
-/

namespace GMIR
open RegionCore

/-! ## Symbolic registers -/

/-- The registers after some instructions: the last value of each written register. The other registers have their entry
    value. The entry value of the register `i` is the input `2 * i`, and the loaded value `k` is the input `2 * k + 1`. -/
def slotOf : List Inst → Sym
  | [], _, i => .input (2 * i)
  | j :: l, w, i => bif Nat.beq i j.dst then (if h : w = j.w then h ▸ j.e else slotOf l w i) else slotOf l w i

theorem slotOf_cons (j : Inst) (l : List Inst) (w i : Nat) : slotOf (j :: l) w i = (slotOf l).set j.w j.dst j.e w i := by
  unfold Sym.set
  rw [slotOf]
  cases b : Nat.beq i j.dst with
  | true =>
    have e : i = j.dst := Nat.eq_of_beq_eq_true b
    simp only [Bool.cond_true, e, ite_true]
  | false =>
    have e : i ≠ j.dst := Nat.ne_of_beq_eq_false b
    simp only [Bool.cond_false, e, ite_false, dite_eq_ite, ite_self]

/-- `l` gives the registers `s`, and it does not use the loaded values from `k`. -/
structure Slots (l : List Inst) (k : Nat) (read s : Regs) : Prop where
  value : ∀ w i, (slotOf l w i).eval read.env = s w i
  free : ∀ j, k ≤ j → ∀ v x r w i, (slotOf l w i).eval (Regs.set r v (2 * j + 1) x).env = (slotOf l w i).eval r.env

theorem Slots.env {l : List Inst} {k : Nat} {read s : Regs} (h : Slots l k read s) : Sym.env (slotOf l) read.env = s.env := by
  simp only [Sym.env, Regs.env]
  congr
  funext w i
  exact h.value w i

theorem Slots.eval {l : List Inst} {k : Nat} {read s : Regs} (h : Slots l k read s) {w : Nat} (x : Expr w) :
    (x.subst (slotOf l)).eval read.env = x.eval s.env := by rw [Expr.eval_subst, h.env]

theorem Slots.start (s : Regs) : Slots [] 0 (fun w i => s w (i / 2)) s where
  value w i := by simp only [slotOf, Expr.eval, Regs.env, Nat.mul_div_right i (by decide : 0 < 2)]
  free j _ v x r w i := by
    simp only [slotOf, Expr.eval, Regs.env]
    exact Regs.set_other _ _ _ _ _ _ fun h => by omega

theorem Slots.put {l : List Inst} {k : Nat} {read s : Regs} (h : Slots l k read s) (i : Inst) :
    Slots (⟨i.w, i.dst, i.e.subst (slotOf l)⟩ :: l) k read (s.set i.w i.dst (i.e.eval s.env)) where
  value w a := by
    rw [slotOf_cons]
    by_cases q : w = i.w ∧ a = i.dst
    · obtain ⟨rfl, rfl⟩ := q
      rw [Regs.set_same]
      simp only [Sym.set, dite_true, ite_true]
      exact h.eval i.e
    · rw [Regs.set_other _ _ _ _ _ _ q, ← h.value w a]
      congr 1
      unfold Sym.set
      split <;> try rfl
      split <;> try rfl
      exact absurd ⟨by assumption, by assumption⟩ q
  free j le v x r w a := by
    rw [slotOf_cons]
    unfold Sym.set
    split
    · rename_i hw
      split
      · subst hw
        simp only
        rw [Expr.eval_subst, Expr.eval_subst]
        congr 1
        simp only [Sym.env, Regs.env]
        congr
        funext w a
        exact h.free j le v x r w a
      · exact h.free j le v x r w a
    · exact h.free j le v x r w a

theorem Slots.load {l : List Inst} {k : Nat} {read s : Regs} (h : Slots l k read s) (w d : Nat) (x : Value w) :
    Slots (⟨w, d, .input (2 * k + 1)⟩ :: l) (k + 1) (read.set w (2 * k + 1) x) (s.set w d x) where
  value v a := by
    rw [slotOf_cons]
    by_cases q : v = w ∧ a = d
    · obtain ⟨rfl, rfl⟩ := q
      simp only [Sym.set, dite_true, ite_true, Expr.eval, Regs.env, Regs.set_same]
    · rw [Regs.set_other _ _ _ _ _ _ q, ← h.value v a, ← h.free k (Nat.le_refl k) w x read v a]
      congr 1
      unfold Sym.set
      split <;> try rfl
      split <;> try rfl
      exact absurd ⟨by assumption, by assumption⟩ q
  free j le v x r w' a := by
    rw [slotOf_cons]
    unfold Sym.set
    split
    · rename_i hw
      split
      · cases (show w' = w from hw)
        simp only [Expr.eval, Regs.env]
        exact Regs.set_other _ _ _ _ _ _ fun q => by omega
      · exact h.free j (by omega) v x r w' a
    · exact h.free j (by omega) v x r w' a

/-! ## Trails -/

/-- The attributes of a load or a store in an address space, and the expression of its address. -/
structure Touch where
  space : Nat
  align : Nat
  size : Nat
  big : Bool
  aw : Nat
  addr : Expr aw
  deriving DecidableEq

/-- What a block does. `stuck` is a block without a trail. -/
inductive Trail where
  | done (outs : List (Nat × Sigma Expr))
  | load (t : Touch) (w k : Nat) (rest : Trail)
  | store (t : Touch) (w : Nat) (x : Expr w) (rest : Trail)
  | divide (signed : Bool) (w : Nat) (a b : Expr w) (rest : Trail)
  | stuck
  deriving DecidableEq

def Touch.at_ (t : Touch) (read : Regs) : Option Nat := checkedAddress t.align t.size (t.addr.eval read.env)

/-- The exit of a trail. `stuck` has the exit of undefined behavior, but no theorem uses it. -/
def Trail.run (tag : String) : Trail → Regs → MemoryState → Step MemoryConfig MemoryObs
  | .done outs, read, m => .done ⟨⟨tag, outs.map fun o => ⟨o.2.1, o.1, o.2.2.eval read.env⟩⟩, m⟩
  | .load t w k rest, read, m =>
    match t.at_ read with
    | none => .undef
    | some a =>
      if m.allows 1 (Place.space t.space).view a t.size then
        rest.run tag (read.set w (2 * k + 1) (m.load (Place.space t.space).store a t.size t.big w)) m
      else .undef
  | .store t _ x rest, read, m =>
    match t.at_ read with
    | none => .undef
    | some a =>
      if m.allows 2 (Place.space t.space).view a t.size then
        rest.run tag read (m.store (Place.space t.space).store a t.size t.big (x.eval read.env))
      else .undef
  | .divide signed _ a b rest, read, m =>
    if (Expr.division signed false false a b).traps read.env then .undef else rest.run tag read m
  | .stuck, _, _ => .undef

/-- The division of an instruction that can trap. -/
def Expr.divisor {w : Nat} : Expr w → Option (Bool × Expr w × Expr w)
  | .division signed _ _ a b => some (signed, a, b)
  | _ => none

/-- Execute the block with the symbolic registers `l`. `k` is the number of the loads before. -/
def Trail.of (obs : List (Nat × Nat)) : List MemoryInst → List Inst → Nat → Trail
  | [], l, _ => .done (obs.map fun o => (o.2, ⟨o.1, slotOf l o.1 o.2⟩))
  | .pure (.det i) :: A, l, k =>
    let rest := Trail.of obs A (⟨i.w, i.dst, i.e.subst (slotOf l)⟩ :: l) k
    match i.e.divisor with
    | some (signed, a, b) => .divide signed i.w (a.subst (slotOf l)) (b.subst (slotOf l)) rest
    | none => if i.e.canTrap then .stuck else rest
  | .access e :: A, l, k =>
    match e.place, e.kind with
    | .space n, .load => .load ⟨n, e.align, e.size, e.big, e.aw, slotOf l e.aw e.addr⟩ e.w k
        (Trail.of obs A (⟨e.w, e.reg, .input (2 * k + 1)⟩ :: l) (k + 1))
    | .space n, .store => .store ⟨n, e.align, e.size, e.big, e.aw, slotOf l e.aw e.addr⟩ e.w (slotOf l e.w e.reg)
        (Trail.of obs A l k)
    | _, _ => .stuck
  | _ :: _, _, _ => .stuck

/-- The trail does not contain `stuck`. -/
def Trail.whole : Trail → Bool
  | .done _ => true
  | .load _ _ _ A | .store _ _ _ A | .divide _ _ _ _ A => A.whole
  | .stuck => false

theorem Expr.divisor_traps {w : Nat} {x a b : Expr w} {signed : Bool} (h : x.divisor = some (signed, a, b)) (e : Env) :
    x.traps e = (Expr.division signed false false a b).traps e := by
  unfold Expr.divisor at h
  split at h
  · cases h; rfl
  · cases h

/-- **The trail of a block has the exit of the block**, for each entry state. -/
theorem Trail.of_run (tag : String) (obs : List (Nat × Nat)) : ∀ (A : List MemoryInst) (l : List Inst) (k : Nat)
    (read s : Regs) (m : MemoryState), Slots l k read s → (Trail.of obs A l k).whole = true →
    fixedExit (.ret tag obs) A s m = (Trail.of obs A l k).run tag read m
  | [], l, k, read, s, m, h, _ => by
    simp only [fixedExit.nil, Jump.close, Jump.exec, Trail.of, Trail.run, List.map_map]
    congr 3
    refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp, h.value]
  | .pure (.det i) :: A, l, k, read, s, m, h, ok => by
    rw [fixedExit.det]
    rw [Trail.of] at ok ⊢
    dsimp only at ok ⊢
    cases d : i.e.divisor with
    | some x =>
      obtain ⟨signed, a, b⟩ := x
      rw [d] at ok
      dsimp only at ok ⊢
      have t : i.e.traps s.env =
          (Expr.division signed false false (a.subst (slotOf l)) (b.subst (slotOf l))).traps read.env := by
        rw [Expr.divisor_traps d]
        simp only [Expr.traps, h.eval]
      rw [Trail.run, t, ← Trail.of_run tag obs A _ k read _ m (h.put i) ok]
    | none =>
      rw [d] at ok
      dsimp only at ok ⊢
      cases c : i.e.canTrap with
      | true => rw [c] at ok; cases ok
      | false =>
        rw [c] at ok
        simp only [Bool.false_eq_true, ite_false] at ok ⊢
        rw [Expr.traps_of_not_canTrap _ _ c, ← Trail.of_run tag obs A _ k read _ m (h.put i) ok]
        rfl
  | .access e :: A, l, k, read, s, m, h, ok => by
    rw [Trail.of] at ok ⊢
    cases p : e.place with
    | frame => rw [p] at ok; cases ok
    | space n =>
      have cell : e.cell s = checkedAddress e.align e.size ((slotOf l e.aw e.addr).eval read.env) := by
        rw [MemoryEffect.spaceCell e s ⟨n, p⟩, h.value]
      cases q : e.kind with
      | load =>
        rw [p, q] at ok
        dsimp only at ok ⊢
        rw [fixedExit.load _ _ _ _ _ q, cell, Trail.run, Touch.at_]
        simp only [MemoryEffect.level, q, p, ite_true]
        cases checkedAddress e.align e.size ((slotOf l e.aw e.addr).eval read.env) with
        | none => rfl
        | some a =>
          dsimp only
          rw [Trail.of_run tag obs A _ (k + 1) _ _ m (h.load e.w e.reg _) ok]
      | store =>
        rw [p, q] at ok
        dsimp only at ok ⊢
        rw [fixedExit.store _ _ _ _ _ q, cell, Trail.run, Touch.at_]
        simp only [MemoryEffect.level, q, p, reduceCtorEq, ite_false]
        cases checkedAddress e.align e.size ((slotOf l e.aw e.addr).eval read.env) with
        | none => rfl
        | some a =>
          dsimp only
          rw [Trail.of_run tag obs A l k read s _ h ok, h.value]
      | copy | move | fill => rw [p, q] at ok; cases ok

/-- **Two blocks with equal trails have equal exits.** The kernel computes and compares the trails. -/
theorem fixedExit.twin {tag : String} {obs : List (Nat × Nat)} {A B : List MemoryInst}
    (ok : ((Trail.of obs A [] 0).whole && decide (Trail.of obs A [] 0 = Trail.of obs B [] 0)) = true)
    (s : Regs) (m : MemoryState) : fixedExit (.ret tag obs) A s m = fixedExit (.ret tag obs) B s m := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [Trail.of_run tag obs A [] 0 _ s m (.start s) ok.1, Trail.of_run tag obs B [] 0 _ s m (.start s) (ok.2 ▸ ok.1), ok.2]

end GMIR
