import GMIR.MemoryLoad

/-!
The meaning of an indexed load and of a vector load (Phase 2.8, B3; 28A13 and 28A14 for these two forms).

The importer (`integration/region_load.py`) writes these loads as ordinary instructions. This file states what each form
means and proves that the instructions compute exactly this. So `MemoryEffect.run` stays the only definition that reads
memory, and no rule of the proof search and no part of a refutation knows an index or a lane.

* **Indexed load.** The new address is the base plus the offset, modulo the width of the address. The value comes from the new
  address (pre-indexed) or from the base (post-indexed). Both are results of one execution. If the access is undefined, the
  complete instruction is undefined, also if nothing reads the value.
* **Vector load.** The access is one access: the alignment and the permissions are those of the complete range. The lane `k`
  is the value of its own bytes, so a poison byte makes only one lane poison.
-/

namespace GMIR
open RegionCore

/-! ## Instructions without a choice -/

def MemoryInst.fixed : MemoryInst → Bool
  | .pure (.det _) => true
  | .access _ => true
  | _ => false

def runFixed : List MemoryInst → World → Option World
  | [], x => some x
  | i :: A, x => (i.run x 0).bind (runFixed A)

theorem MemoryInst.run_fixed {i : MemoryInst} (h : i.fixed = true) (x : World) (n : Nat) : i.run x n = i.run x 0 := by
  cases i with
  | access e => rfl
  | pure i => cases i <;> first | rfl | cases h

theorem runFixed_spec : ∀ {A : List MemoryInst}, A.all MemoryInst.fixed = true → ∀ (x : World) (r : Option World),
    MemoryRuns A x r ↔ r = runFixed A x
  | [], _, x, r => by
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .nil x
  | i :: A, h, x, r => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [runFixed]
    constructor
    · intro m
      cases m with
      | trap e => rw [MemoryInst.run_fixed h.1] at e; rw [e]; rfl
      | cons e rest => rw [MemoryInst.run_fixed h.1] at e; rw [e]; exact (runFixed_spec h.2 _ _).1 rest
    · intro m
      cases e : i.run x 0 with
      | none => rw [e] at m; subst m; exact .trap e
      | some y => rw [e] at m; exact .cons e ((runFixed_spec h.2 _ _).2 m)

theorem runFixed_append (A B : List MemoryInst) (x : World) : runFixed (A ++ B) x = (runFixed A x).bind (runFixed B) := by
  induction A generalizing x with
  | nil => rfl
  | cons i A ih =>
    simp only [List.cons_append, runFixed]
    cases i.run x 0 with
    | none => rfl
    | some y => exact ih y

/-! ## Indexed loads -/

/-- `load` is the load at the base. `offset` has the width of the address, and `next` gets the new address. -/
structure IndexedLoad where
  load : MemoryEffect
  offset : Nat
  next : Nat
  pre : Bool

/-- The new address. -/
def IndexedLoad.sum (i : IndexedLoad) (s : Regs) : Value i.load.aw :=
  Op.add.eval (s i.load.aw i.load.addr) (s i.load.aw i.offset)

/-- The registers after the address update, and the load at its address. The load is an ordinary `MemoryEffect`. -/
def IndexedLoad.run (i : IndexedLoad) (x : World) : Option World :=
  -- The address operand of the access gets the old or the new address. Nothing else in the effect changes.
  let at' : Value i.load.aw := if i.pre then i.sum x.regs else x.regs i.load.aw i.load.addr
  match i.load.cell (x.regs.set i.load.aw i.load.addr at') with
  | none => none
  | some a =>
    if x.mem.allows 1 i.load.place.view a i.load.size = true then
      some ⟨(x.regs.set i.load.aw i.next (i.sum x.regs)).set i.load.w i.load.reg
        (x.mem.load i.load.place.store a i.load.size i.load.big i.load.w), x.mem⟩
    else none

/-- The instructions of the importer. -/
def IndexedLoad.expand (i : IndexedLoad) : List MemoryInst :=
  [.pure (.det ⟨i.load.aw, i.next, .bin .add (.input i.load.addr) (.input i.offset)⟩),
   .access { i.load with addr := if i.pre then i.next else i.load.addr }]

/-- The base register of a frame object. -/
def Place.base : Place → Option Nat
  | .space _ => none
  | .frame _ b => some b

/-- The cell depends only on the value of the address and on the base of the object. -/
theorem MemoryEffect.cell_at {e : MemoryEffect} {addr reg w size align : Nat} {s t : Regs} (sz : size = e.size) (al : align = e.align)
    (h : s e.aw addr = t e.aw e.addr) (b : ∀ q, e.place.base = some q → s e.aw q = t e.aw q) :
    ({ e with addr := addr, reg := reg, w := w, size := size, align := align } : MemoryEffect).cell s = e.cell t := by
  subst sz al
  unfold MemoryEffect.cell
  dsimp only
  rw [h]
  cases t e.aw e.addr with
  | poison => rfl
  | val a =>
    dsimp only
    split
    · cases p : e.place with
      | space n => rfl
      | frame k q => dsimp only; rw [b q (by rw [p]; rfl)]; cases t e.aw q <;> rfl
    · rfl

/-- **The instructions of the importer are the indexed load**, for the value, the new address and undefined behavior. -/
theorem IndexedLoad.expand_runs (i : IndexedLoad) (kind : i.load.kind = .load) (fresh : i.next ≠ i.load.addr)
    (object : ∀ b, i.load.place.base = some b → b ≠ i.next ∧ b ≠ i.load.addr) (x : World) (r : Option World) :
    MemoryRuns i.expand x r ↔ r = i.run x := by
  rw [runFixed_spec (by rfl)]
  have first : (MemoryInst.pure (.det ⟨i.load.aw, i.next, .bin .add (.input i.load.addr) (.input i.offset)⟩)).run x 0 =
      some ⟨x.regs.set i.load.aw i.next (i.sum x.regs), x.mem⟩ := by
    simp [MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, IndexedLoad.sum]
  have cell : ({ i.load with addr := if i.pre then i.next else i.load.addr } : MemoryEffect).cell
      (x.regs.set i.load.aw i.next (i.sum x.regs)) =
      i.load.cell (x.regs.set i.load.aw i.load.addr (if i.pre then i.sum x.regs else x.regs i.load.aw i.load.addr)) := by
    refine MemoryEffect.cell_at rfl rfl ?_ fun b hb => ?_
    · rw [Regs.set_same]
      cases i.pre with
      | true => simp only [ite_true, Regs.set_same]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => fresh q.symm
    · have o := object b hb
      rw [Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => o.1 q, Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => o.2 q]
  have eq : runFixed i.expand x = i.run x := by
    simp only [IndexedLoad.expand, runFixed, first, Option.bind_some]
    show (MemoryEffect.run _ _).bind _ = _
    unfold MemoryEffect.run IndexedLoad.run
    rw [cell]
    dsimp only
    cases i.load.cell _ with
    | none => rfl
    | some a =>
      simp only [MemoryEffect.level, kind, ite_true]
      split <;> rfl
  rw [eq]

/-! ## Vector loads -/

/-- `lane` is the load of the first lane, with the alignment of the complete vector. `all` gets the bytes of the complete range,
    and nothing reads it. For each lane there are three registers: its distance from the base, its address and its value. -/
structure VectorLoad where
  lane : MemoryEffect
  all : Nat
  lanes : List (Nat × Nat × Nat)

def VectorLoad.complete (v : VectorLoad) : MemoryEffect :=
  { v.lane with size := v.lanes.length * v.lane.size, w := 8 * (v.lanes.length * v.lane.size), reg := v.all }

/-- The instructions of the lane `k`. The first one has the address of the vector. -/
def VectorLoad.steps (v : VectorLoad) (k : Nat) (t : Nat × Nat × Nat) : List MemoryInst :=
  let load (addr : Nat) : MemoryInst :=
    .access { v.lane with addr := addr, reg := t.2.2, align := Nat.gcd v.lane.align (k * v.lane.size) }
  if k = 0 then [load v.lane.addr] else
    [.pure (.det ⟨v.lane.aw, t.1, .lit (BitVec.ofNat v.lane.aw (k * v.lane.size))⟩),
     .pure (.det ⟨v.lane.aw, t.2.1, .bin .add (.input v.lane.addr) (.input t.1)⟩), load t.2.1]

def VectorLoad.from (v : VectorLoad) : Nat → List (Nat × Nat × Nat) → List MemoryInst
  | _, [] => []
  | k, t :: ts => v.steps k t ++ v.from (k + 1) ts

/-- The instructions of the importer. -/
def VectorLoad.expand (v : VectorLoad) : List MemoryInst := .access v.complete :: v.from 0 v.lanes

/-- The registers that a list of lanes writes. -/
def temps (ts : List (Nat × Nat × Nat)) : List Nat := ts.flatMap fun t => [t.1, t.2.1, t.2.2]

theorem VectorLoad.from_fixed (v : VectorLoad) : ∀ (ts : List (Nat × Nat × Nat)) (k : Nat),
    (v.from k ts).all MemoryInst.fixed = true
  | [], _ => rfl
  | t :: ts, k => by
    rw [VectorLoad.from, List.all_append, v.from_fixed ts (k + 1), Bool.and_true]
    unfold VectorLoad.steps
    dsimp only
    split <;> rfl

theorem MemoryState.allows_part {m : MemoryState} {l v a n k size : Nat} (h : m.allows l v a (n * size) = true) (lt : k < n) :
    m.allows l v (a + k * size) size = true := by
  simp only [MemoryState.allows, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h ⊢
  intro i hi
  have le : (k + 1) * size ≤ n * size := Nat.mul_le_mul_right _ lt
  have := h (k * size + i) (by rw [Nat.succ_mul] at le; omega)
  rwa [← Nat.add_assoc] at this

/-- The cell of the lane `k`, from the cell of the complete range. -/
theorem VectorLoad.cell_lane {v : VectorLoad} (pos : 0 < v.lane.size) {s t : Regs} {a k addr reg : Nat}
    (c : v.complete.cell s = some a) (lt : k < v.lanes.length)
    (fits : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw)
    (h : t v.lane.aw addr = Op.add.eval (s v.lane.aw v.lane.addr) (.val (BitVec.ofNat v.lane.aw (k * v.lane.size))))
    (b : ∀ q, v.lane.place.base = some q → t v.lane.aw q = s v.lane.aw q) :
    ({ v.lane with addr := addr, reg := reg, align := Nat.gcd v.lane.align (k * v.lane.size) } : MemoryEffect).cell t =
      some (a + k * v.lane.size) := by
  have le : (k + 1) * v.lane.size ≤ v.lanes.length * v.lane.size := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at le
  unfold MemoryEffect.cell VectorLoad.complete at c
  unfold MemoryEffect.cell
  dsimp only at c ⊢
  rw [h]
  cases e : s v.lane.aw v.lane.addr with
  | poison => rw [e] at c; cases c
  | val x =>
    rw [e] at c
    dsimp only at c
    split at c
    · rename_i ok
      obtain ⟨al, range⟩ := ok
      have small : k * v.lane.size < 2 ^ v.lane.aw := by omega
      have num : (x + BitVec.ofNat v.lane.aw (k * v.lane.size)).toNat = x.toNat + k * v.lane.size := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
      have good : (x + BitVec.ofNat v.lane.aw (k * v.lane.size)).toNat % Nat.gcd v.lane.align (k * v.lane.size) = 0 ∧
          (x + BitVec.ofNat v.lane.aw (k * v.lane.size)).toNat + v.lane.size ≤ 2 ^ v.lane.aw := by
        rw [num]
        refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add ?_ (Nat.gcd_dvd_right _ _)), by omega⟩
        exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_of_mod_eq_zero al)
      rw [show Op.add.eval (.val x) (.val (BitVec.ofNat v.lane.aw (k * v.lane.size))) =
        .val (x + BitVec.ofNat v.lane.aw (k * v.lane.size)) from rfl]
      simp only [good, and_self, ite_true]
      cases p : v.lane.place with
      | space n =>
        rw [p] at c
        simp only [Option.some.injEq] at c ⊢
        rw [num, c]
      | frame n q =>
        rw [p] at c
        dsimp only at c ⊢
        rw [b q (by rw [p]; rfl)]
        cases z : s v.lane.aw q with
        | poison => rw [z] at c; cases c
        | val y =>
          rw [z] at c
          simp only [Option.some.injEq] at c ⊢
          rw [show x + BitVec.ofNat v.lane.aw (k * v.lane.size) - y = (x - y) + BitVec.ofNat v.lane.aw (k * v.lane.size) by
            rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat _ _), BitVec.add_assoc],
            BitVec.toNat_add, c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
    · cases c

/-- One lane: its register gets the value of its bytes. Only the three registers of the lane change. -/
theorem VectorLoad.steps_run {v : VectorLoad} (kind : v.lane.kind = .load) (pos : 0 < v.lane.size) {x y : World} {a k : Nat}
    {t : Nat × Nat × Nat} (c : v.complete.cell x.regs = some a) (p : x.mem.allows 1 v.lane.place.view a (v.lanes.length * v.lane.size) = true)
    (lt : k < v.lanes.length) (fits : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw) (mem : y.mem = x.mem)
    (addr : y.regs v.lane.aw v.lane.addr = x.regs v.lane.aw v.lane.addr)
    (base : ∀ q, v.lane.place.base = some q → y.regs v.lane.aw q = x.regs v.lane.aw q)
    (apart : ∀ n ∈ [t.1, t.2.1, t.2.2], n ≠ v.lane.addr ∧ ∀ q, v.lane.place.base = some q → n ≠ q) (two : t.1 ≠ t.2.1) :
    ∃ z, runFixed (v.steps k t) y = some z ∧ z.mem = x.mem ∧
      z.regs v.lane.w t.2.2 = x.mem.load v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big v.lane.w ∧
      ∀ w q, q ∉ [t.1, t.2.1, t.2.2] → z.regs w q = y.regs w q := by
  have load : ∀ (u : World) (at' : Nat), u.mem = x.mem →
      u.regs v.lane.aw at' = Op.add.eval (x.regs v.lane.aw v.lane.addr) (.val (BitVec.ofNat v.lane.aw (k * v.lane.size))) →
      (∀ q, v.lane.place.base = some q → u.regs v.lane.aw q = x.regs v.lane.aw q) →
      ({ v.lane with addr := at', reg := t.2.2, align := Nat.gcd v.lane.align (k * v.lane.size) } : MemoryEffect).run u =
        some ⟨u.regs.set v.lane.w t.2.2 (x.mem.load v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big v.lane.w), x.mem⟩ := by
    intro u at' um ha hb
    unfold MemoryEffect.run
    rw [VectorLoad.cell_lane pos c lt fits ha hb]
    dsimp only
    rw [um]
    simp only [MemoryEffect.level, kind, ite_true, MemoryState.allows_part p lt]
  unfold VectorLoad.steps
  dsimp only
  by_cases zero : k = 0
  · subst zero
    simp only [ite_true, runFixed, MemoryInst.run]
    rw [load y _ mem ?_ base]
    · refine ⟨_, rfl, rfl, Regs.set_same .., fun w q no => ?_⟩
      exact Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no (by simp [e])
    · rw [addr]
      cases x.regs v.lane.aw v.lane.addr with
      | poison => rfl
      | val b =>
        show Value.val b = .val (b + BitVec.ofNat v.lane.aw (0 * v.lane.size))
        rw [Nat.zero_mul, BitVec.add_zero]
  · simp only [zero, ite_false, runFixed]
    let s₁ := y.regs.set v.lane.aw t.1 (.val (BitVec.ofNat v.lane.aw (k * v.lane.size)))
    let s₂ := s₁.set v.lane.aw t.2.1 (Op.add.eval (s₁ v.lane.aw v.lane.addr) (s₁ v.lane.aw t.1))
    have one : (MemoryInst.pure (.det ⟨v.lane.aw, t.1, .lit (BitVec.ofNat v.lane.aw (k * v.lane.size))⟩)).run y 0 = some ⟨s₁, y.mem⟩ := by
      simp [MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, s₁]
    have next : (MemoryInst.pure (.det ⟨v.lane.aw, t.2.1, .bin .add (.input v.lane.addr) (.input t.1)⟩)).run ⟨s₁, y.mem⟩ 0 =
        some ⟨s₂, y.mem⟩ := by
      simp [MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, s₂]
    rw [one, Option.bind_some, next, Option.bind_some]
    have a1 := apart t.1 (by simp)
    have a2 := apart t.2.1 (by simp)
    have keep₁ : ∀ w q, q ≠ t.1 → s₁ w q = y.regs w q := fun w q no => Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no e
    have keep₂ : ∀ w q, q ≠ t.2.1 → s₂ w q = s₁ w q := fun w q no => Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no e
    simp only [MemoryInst.run]
    rw [load ⟨s₂, y.mem⟩ t.2.1 mem ?_ ?_]
    · refine ⟨_, rfl, rfl, Regs.set_same .., fun w q no => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      exact (Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no.2.2 e).trans ((keep₂ _ _ no.2.1).trans (keep₁ _ _ no.1))
    · show s₂ v.lane.aw t.2.1 = _
      simp only [s₂, Regs.set_same]
      rw [keep₁ _ _ a1.1.symm, addr]
      simp only [s₁, Regs.set_same]
    · intro q hq
      show s₂ v.lane.aw q = _
      rw [keep₂ _ _ (a2.2 q hq).symm, keep₁ _ _ (a1.2 q hq).symm, base q hq]

theorem VectorLoad.from_run {v : VectorLoad} (kind : v.lane.kind = .load) (pos : 0 < v.lane.size) {x : World} {a : Nat}
    (c : v.complete.cell x.regs = some a) (p : x.mem.allows 1 v.lane.place.view a (v.lanes.length * v.lane.size) = true)
    (fits : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw) :
    ∀ (ts : List (Nat × Nat × Nat)) (k : Nat) (y : World), k + ts.length ≤ v.lanes.length → y.mem = x.mem →
      y.regs v.lane.aw v.lane.addr = x.regs v.lane.aw v.lane.addr →
      (∀ q, v.lane.place.base = some q → y.regs v.lane.aw q = x.regs v.lane.aw q) →
      (∀ n ∈ temps ts, n ≠ v.lane.addr ∧ ∀ q, v.lane.place.base = some q → n ≠ q) → (temps ts).Nodup →
      ∃ z, runFixed (v.from k ts) y = some z ∧ z.mem = x.mem ∧ (∀ w q, q ∉ temps ts → z.regs w q = y.regs w q) ∧
        ∀ i t, ts[i]? = some t →
          z.regs v.lane.w t.2.2 = x.mem.load v.lane.place.store (a + (k + i) * v.lane.size) v.lane.size v.lane.big v.lane.w
  | [], k, y, _, mem, _, _, _, _ => ⟨y, rfl, mem, fun _ _ _ => rfl, fun i t e => by simp at e⟩
  | t :: ts, k, y, le, mem, addr, base, apart, once => by
    have split' : temps (t :: ts) = [t.1, t.2.1, t.2.2] ++ temps ts := rfl
    rw [split'] at apart once
    rw [List.nodup_append] at once
    obtain ⟨own, rest, other⟩ := once
    simp only [List.length_cons] at le
    have mine := fun n m => apart n (List.mem_append_left _ m)
    obtain ⟨u, ru, um, uv, uk⟩ := VectorLoad.steps_run (t := t) kind pos c p (show k < v.lanes.length by omega) fits mem addr base
      mine (by simp only [List.nodup_cons, List.mem_cons, not_or] at own; exact own.1.1)
    have hold : ∀ q, (∀ n ∈ [t.1, t.2.1, t.2.2], n ≠ q) → ∀ w, u.regs w q = y.regs w q := fun q no w => uk w q fun m => no q m rfl
    obtain ⟨z, rz, zm, zk, zv⟩ := VectorLoad.from_run kind pos c p fits ts (k + 1) u (by omega) um
      (by rw [hold _ fun n m => (mine n m).1, addr]) (fun q hq => by rw [hold _ fun n m => (mine n m).2 q hq, base q hq])
      (fun n m => apart n (List.mem_append_right _ m)) rest
    refine ⟨z, ?_, zm, fun w q no => ?_, fun i t' e => ?_⟩
    · rw [VectorLoad.from, runFixed_append, ru]; exact rz
    · rw [split', List.mem_append, not_or] at no
      rw [zk w q no.2, uk w q no.1]
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at e
        subst e
        rw [zk _ _ fun m => other t.2.2 (by simp) _ m rfl, uv, Nat.add_zero]
      | succ i =>
        simp only [List.getElem?_cons_succ] at e
        rw [zv i t' e, show k + 1 + i = k + (i + 1) by omega]

/-- **The instructions of the importer are the vector load.** The result is undefined behavior exactly if the complete range has a
    wrong alignment, wraps around or has a byte without permission. Else each lane has the value of its own bytes, the
    memory stays, and only registers of the importer change.

    `fresh` and `once`: the importer gives each register a new number. `fits` is true for each address space, and for each frame
    object that is not larger than its address space. -/
theorem VectorLoad.expand_runs (v : VectorLoad) (kind : v.lane.kind = .load) (pos : 0 < v.lane.size) (x : World)
    (fits : ∀ a, v.complete.cell x.regs = some a → x.mem.allows 1 v.lane.place.view a (v.lanes.length * v.lane.size) = true →
      a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw)
    (fresh : ∀ n ∈ v.all :: temps v.lanes, n ≠ v.lane.addr ∧ ∀ q, v.lane.place.base = some q → n ≠ q)
    (once : (temps v.lanes).Nodup) (r : Option World) (run : MemoryRuns v.expand x r) :
    match v.complete.cell x.regs with
    | none => r = none
    | some a =>
      if x.mem.allows 1 v.lane.place.view a (v.lanes.length * v.lane.size) = true then
        ∃ z, r = some z ∧ z.mem = x.mem ∧ (∀ w q, q ∉ v.all :: temps v.lanes → z.regs w q = x.regs w q) ∧
          ∀ k t, v.lanes[k]? = some t →
            z.regs v.lane.w t.2.2 = x.mem.load v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big v.lane.w
      else r = none := by
  rw [runFixed_spec (by rw [VectorLoad.expand, List.all_cons, v.from_fixed]; rfl)] at run
  subst run
  have head : runFixed v.expand x = (v.complete.run x).bind (runFixed (v.from 0 v.lanes)) := rfl
  rw [head]
  have k' : v.complete.kind = .load := kind
  unfold MemoryEffect.run
  cases c : v.complete.cell x.regs with
  | none => rfl
  | some a =>
    simp only [MemoryEffect.level, k', ite_true]
    by_cases p : x.mem.allows 1 v.lane.place.view a (v.lanes.length * v.lane.size) = true
    · have p' : x.mem.allows 1 v.complete.place.view a v.complete.size = true := p
      simp only [p, p', ite_true, Option.bind_some]
      have own := fresh v.all (.head _)
      have keep : ∀ q, v.all ≠ q → ∀ (w : Nat) (n : Nat) (y : Value n), (x.regs.set n v.all y) w q = x.regs w q :=
        fun q no w n y => Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no e.symm
      obtain ⟨z, rz, zm, zk, zv⟩ := VectorLoad.from_run kind pos c p (fits a c p) v.lanes 0
        ⟨x.regs.set v.complete.w v.all (x.mem.load v.complete.place.store a v.complete.size v.complete.big v.complete.w), x.mem⟩
        (by omega) rfl (keep _ own.1 _ _ _) (fun q hq => keep _ (own.2 q hq) _ _ _) (fun n m => fresh n (.tail _ m)) once
      refine ⟨z, rz, zm, fun w q no => ?_, fun k t e => ?_⟩
      · rw [List.mem_cons, not_or] at no
        rw [zk w q no.2]
        exact keep q (fun e => no.1 e.symm) _ _ _
      · rw [zv k t e, Nat.zero_add]
    · have p' : ¬ x.mem.allows 1 v.complete.place.view a v.complete.size = true := p
      simp only [p, p', ite_false, Bool.false_eq_true]
      rfl

/-- `fits` for an address space. -/
theorem VectorLoad.fits_space {v : VectorLoad} {n a : Nat} (space : v.lane.place = .space n) {s : Regs}
    (c : v.complete.cell s = some a) : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw := by
  unfold MemoryEffect.cell VectorLoad.complete at c
  dsimp only at c
  rw [space] at c
  cases e : s v.lane.aw v.lane.addr with
  | poison => rw [e] at c; cases c
  | val x =>
    rw [e] at c
    dsimp only at c
    split at c
    · rename_i ok
      cases c
      exact ok.2
    · cases c

end GMIR
