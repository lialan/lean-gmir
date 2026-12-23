import GMIR.MemoryAlias
import GMIR.MemoryLoad

/-!
Stores that do more than one plain access (Phase 2.8, C1).

**One semantics.** `MemoryEffect.run` stays the only definition that writes memory. Each form is a list of instructions with
one plain `MemoryEffect`, and a theorem states the complete meaning of the list:

| Form | Instructions | Theorem |
|---|---|---|
| a store of fewer bits than its register | the low bits into a new register, the store of this register | `truncate_runs` |
| a store with an address update | the new address, the store at the old or at the new address | `indexed_runs` |

The first theorem says that exactly `size` bytes change. The second says that the update and the store are two results of
one instruction: a program that does not use the new address must still have the store.

**Vectors.** `MemoryState.storeLanes` gives the layout of a vector of fixed length: the lane 0 is at the lowest address, and
no byte is between two lanes. A poison lane makes only its own bytes poison (`storeLanes_get`). GMIR/MemoryVector.lean has the
program of a vector access, and its theorems use `storeLanes` and `loadLane`.
-/

namespace GMIR
open RegionCore

/-! ## Stores that truncate -/

/-- The two instructions of a store of the low bits of a register. `t` is a register that nothing else uses. -/
def MemoryEffect.truncate (e : MemoryEffect) (t : Nat) : Option (List MemoryInst) :=
  let narrow := { e with w := 8 * e.size, reg := t }
  if e.kind = .store ∧ 8 * e.size < e.w ∧ narrow.supported = true ∧ e.reads (8 * e.size, t) = false then
    some [.pure (.det ⟨8 * e.size, t, .resize false (.input e.reg : Expr e.w)⟩), .access narrow]
  else none

theorem MemoryEffect.cell_value (e : MemoryEffect) (w r : Nat) (s : Regs) :
    ({ e with w := w, reg := r } : MemoryEffect).cell s = e.cell s := e.cell_narrow w r e.extend s

theorem MemoryRuns.two {i : ChoiceInst} {e : MemoryEffect} {x : World} {s : Regs} (h : ∀ n, i.run x.regs n = some s)
    (r : Option World) : MemoryRuns [.pure i, .access e] x r ↔ r = e.run ⟨s, x.mem⟩ := by
  have step : ∀ n, (MemoryInst.pure i).run x n = some ⟨s, x.mem⟩ := fun n => by simp only [MemoryInst.run, h n]; rfl
  constructor
  · intro m
    cases m with
    | trap e' => rw [step] at e'; cases e'
    | cons e' rest =>
      rw [step] at e'
      cases e'
      obtain ⟨_, g⟩ := rest.single
      exact g.symm
  · rintro rfl
    refine .cons (step 0) ?_
    cases g : e.run ⟨s, x.mem⟩ with
    | none => exact .trap (n := 0) g
    | some y => exact MemoryRuns.one (n := 0) g

/-- **The meaning of a truncating store.** It writes `size` bytes, the low bytes of the register. No other byte changes, and
    it needs permission and alignment only for these bytes. -/
theorem MemoryEffect.truncate_runs {e : MemoryEffect} {t : Nat} {A : List MemoryInst} (h : e.truncate t = some A) (x : World)
    (r : Option World) :
    MemoryRuns A x r ↔ r =
      match e.cell x.regs with
      | none => none
      | some a =>
        if x.mem.allows 2 e.place.view a e.size = true then
          some ⟨x.regs.set (8 * e.size) t (resizeVal false (x.regs e.w e.reg)),
            x.mem.store e.place.store a e.size e.big (resizeVal false (x.regs e.w e.reg) : Value (8 * e.size))⟩
        else none := by
  unfold MemoryEffect.truncate at h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨kind, _, _, own⟩ := ok
    cases h
    rw [MemoryRuns.two (s := x.regs.set (8 * e.size) t (resizeVal false (x.regs e.w e.reg))) (fun _ => by
      simp only [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.false_eq_true, ite_false])]
    unfold MemoryEffect.run
    rw [MemoryEffect.cell_value, MemoryEffect.cell_keep
      (s := x.regs) (fun w q no => Regs.set_other _ _ _ _ _ _ fun ⟨p, q⟩ => no (by rw [p, q])) own]
    cases e.cell x.regs with
    | none => exact Iff.rfl
    | some a => simp only [kind, MemoryEffect.level, reduceCtorEq, ite_false, Regs.set_same]
  · cases h

/-- The bytes of the truncated value are the low bytes of the register. -/
theorem byteOf_resize {v w : Nat} (x : Value w) {i : Nat} (h : 8 * i + 8 ≤ v) :
    byteOf (resizeVal false x : Value v) i = byteOf x i := by
  cases x with
  | poison => rfl
  | val a =>
    simp only [resizeVal, Bool.false_eq_true, ite_false, byteOf, Value.val.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [byteOf_bits _ _ _ hj, byteOf_bits _ _ _ hj, BitVec.getLsbD_setWidth]
    simp [show 8 * i + j < v by omega]

/-! ## Stores with an address update -/

/-- The access of a store with an address update. -/
def MemoryEffect.plain (e : MemoryEffect) (g : Nat) (pre : Bool) : MemoryEffect :=
  { e with addr := if pre then g else e.addr, update := none }

/-- The two instructions of a store with an address update. `e.addr` is the base, `off` the register of the offset, and
    `e.update` gets the sum. A pre-indexed store uses the sum as its address, a post-indexed store uses the base. -/
def MemoryEffect.indexed (e : MemoryEffect) (off : Nat) (pre : Bool) : Option (List MemoryInst) :=
  match e.update, e.place with
  | some g, .space _ =>
    if e.kind = .store ∧ (e.plain g pre).supported = true ∧ g ≠ e.addr ∧ (e.w, e.reg) ≠ (e.aw, g) then
      some [.pure (.det ⟨e.aw, g, .bin .add (.input e.addr) (.input off)⟩), .access (e.plain g pre)]
    else none
  | _, _ => none

/-- **The meaning of an indexed store.** `new` is the base plus the offset. Each defined result has `new` in the register `g`
    **and** the stored bytes: at `new` for a pre-indexed store, at the base for a post-indexed store. -/
theorem MemoryEffect.indexed_runs {e : MemoryEffect} {off g : Nat} {pre : Bool} {A : List MemoryInst}
    (h : e.indexed off pre = some A) (hg : e.update = some g) (x : World) (r : Option World) :
    MemoryRuns A x r ↔ r =
      match (if pre then Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off) else x.regs e.aw e.addr) with
      | .poison => none
      | .val a =>
        if a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw then
          if x.mem.allows 2 e.place.view a.toNat e.size = true then
            some ⟨x.regs.set e.aw g (Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off)),
              x.mem.store e.place.store a.toNat e.size e.big (x.regs e.w e.reg)⟩
          else none
        else none := by
  unfold MemoryEffect.indexed at h
  cases p : e.place with
  | frame k b => rw [hg, p] at h; cases h
  | space n =>
    rw [hg, p] at h
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨kind, _, other, value⟩ := ok
      cases h
      rw [MemoryRuns.two (s := x.regs.set e.aw g (Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off))) (fun _ => by
        simp only [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.or_self, Bool.false_eq_true, ite_false])]
      have keep : (x.regs.set e.aw g (Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off))) e.w e.reg = x.regs e.w e.reg :=
        Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => value (by rw [a, b])
      have at' : (x.regs.set e.aw g (Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off))) e.aw (if pre then g else e.addr) =
          if pre then Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off) else x.regs e.aw e.addr := by
        cases pre with
        | true => exact Regs.set_same _ _ _ _
        | false => exact Regs.set_other _ _ _ _ _ _ fun ⟨_, b⟩ => other b.symm
      unfold MemoryEffect.run MemoryEffect.cell MemoryEffect.plain
      dsimp only
      rw [at']
      generalize (if pre then Op.add.eval (x.regs e.aw e.addr) (x.regs e.aw off) else x.regs e.aw e.addr) = v
      cases v with
      | poison => exact Iff.rfl
      | val a =>
        by_cases fits : a.toNat % e.align = 0 ∧ a.toNat + e.size ≤ 2 ^ e.aw
        · simp only [fits, and_self, ite_true, kind, p, MemoryEffect.level, reduceCtorEq, ite_false, keep]
        · simp only [fits, ite_false]
    · cases h

/-! ## The layout of a vector -/

/-- The lanes of a vector of fixed length, each with `n` bytes. The lane 0 is at the lowest address. -/
def MemoryState.storeLanes {w : Nat} (m : MemoryState) (st a n : Nat) (big : Bool) : List (Value w) → MemoryState
  | [] => m
  | x :: xs => (m.store st a n big x).storeLanes st (a + n) n big xs

def MemoryState.loadLane (m : MemoryState) (st a n : Nat) (big : Bool) (w k : Nat) : Value w := m.load st (a + k * n) n big w

theorem MemoryState.same {m m' : MemoryState} (a : m.access = m'.access) (b : ∀ st i, m.bytes st i = m'.bytes st i) : m = m' := by
  cases m
  cases m'
  have := funext fun st => funext (b st)
  simp only at a this
  subst a this
  rfl

/-- No byte outside the vector changes. -/
theorem MemoryState.storeLanes_other {w n : Nat} {big : Bool} {st st' b : Nat} : ∀ (xs : List (Value w)) (m : MemoryState) (a : Nat),
    ¬ (st' = st ∧ a ≤ b ∧ b < a + xs.length * n) → (m.storeLanes st a n big xs).bytes st' b = m.bytes st' b
  | [], _, _, _ => rfl
  | x :: xs, m, a, h => by
    have e : (x :: xs).length * n = xs.length * n + n := by rw [List.length_cons, Nat.succ_mul]
    rw [e] at h
    show ((m.store st a n big x).storeLanes st (a + n) n big xs).bytes st' b = _
    rw [storeLanes_other xs _ (a + n) fun ⟨p, q, r⟩ => h ⟨p, by omega, by omega⟩]
    exact m.store_other big x fun ⟨p, q, r⟩ => h ⟨p, q, by omega⟩

/-- **Round trip.** Each lane comes back in its place, a poison lane too. The other lanes do not change it. -/
theorem MemoryState.storeLanes_get {w n : Nat} {big : Bool} {st : Nat} (pos : 0 < n) (hw : w = 8 * n) :
    ∀ (xs : List (Value w)) (m : MemoryState) (a k : Nat) (x : Value w), xs[k]? = some x →
      (m.storeLanes st a n big xs).loadLane st a n big w k = x
  | [], _, _, _, _, h => by simp at h
  | y :: ys, m, a, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show ((m.store st a n big y).storeLanes st (a + n) n big ys).load st (a + 0 * n) n big w = _
    rw [Nat.zero_mul, Nat.add_zero, MemoryState.load_congr (m' := m.store st a n big y)
      fun i hi => storeLanes_other ys _ (a + n) fun ⟨_, q, _⟩ => by omega]
    exact m.load_store st a big y pos hw
  | y :: ys, m, a, k + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := storeLanes_get (st := st) (big := big) pos hw ys (m.store st a n big y) (a + n) k x h
    show ((m.store st a n big y).storeLanes st (a + n) n big ys).load st (a + (k + 1) * n) n big w = _
    rw [Nat.succ_mul, show a + (k * n + n) = a + n + k * n by omega]
    exact ih

end GMIR
