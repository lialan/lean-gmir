import GMIR.MemoryForms
import GMIR.MemoryStore

/-!
Stores of vectors of fixed length (Phase 2.8, C1: 28C04, 28A13 and 28A14).

`integration/region_load.py` writes a vector store as a store of 0 to the complete range and one store for each lane. Each
one is a plain `MemoryEffect`, so there is no second semantics. `VectorLoad.store` is this list of instructions, and
`VectorLoad.store_runs` proves its meaning:

* The result is undefined behavior exactly if the complete range has a wrong alignment, wraps around or has a byte without a
  permission to write. The store of 0 is there for this. The lanes alone have a weaker condition.
* The memory is `MemoryState.storeLanes` of the lanes. So the lane 0 is at the lowest address, a poison lane makes only its
  own bytes poison (`storeLanes_get`), and no other byte changes (`storeLanes_other`). No byte keeps the 0.

The accesses of one vector store have one `origin`. A list of accesses thus still shows that they are one instruction.
-/

namespace GMIR
open RegionCore

/-- The instructions of the importer. The third register of a lane has its value. `v.all` gets the 0. -/
def VectorLoad.store (v : VectorLoad) : List MemoryInst :=
  .pure (.det ⟨v.complete.w, v.all, .lit 0⟩) :: .access v.complete :: v.from 0 v.lanes

/-- The registers that the importer adds for the addresses of the lanes. -/
def places (ts : List (Nat × Nat × Nat)) : List Nat := ts.flatMap fun t => [t.1, t.2.1]

theorem MemoryState.same {m m' : MemoryState} (a : m.access = m'.access) (b : ∀ st i, m.bytes st i = m'.bytes st i) : m = m' := by
  cases m
  cases m'
  have := funext fun st => funext (b st)
  simp only at a this
  subst a this
  rfl

/-- What the range had before does not matter. -/
theorem MemoryState.storeLanes_over {w n : Nat} {big : Bool} {st : Nat} : ∀ (xs : List (Value w)) (m m' : MemoryState) (a : Nat),
    m.access = m'.access → (∀ st' b, ¬ (st' = st ∧ a ≤ b ∧ b < a + xs.length * n) → m.bytes st' b = m'.bytes st' b) →
      m.storeLanes st a n big xs = m'.storeLanes st a n big xs
  | [], m, m', a, acc, out => MemoryState.same acc fun st' b => out st' b fun ⟨_, p, q⟩ => by simp at q; omega
  | x :: xs, m, m', a, acc, out => by
    show (m.store st a n big x).storeLanes st (a + n) n big xs = (m'.store st a n big x).storeLanes st (a + n) n big xs
    refine MemoryState.storeLanes_over xs _ _ (a + n) acc fun st' b no => ?_
    simp only [MemoryState.store]
    split
    · rfl
    · rename_i c
      refine out st' b fun ⟨p, q, r⟩ => ?_
      rw [List.length_cons, Nat.succ_mul] at r
      by_cases low : b < a + n
      · exact c ⟨p, q, low⟩
      · exact no ⟨p, by omega, by omega⟩

/-- One lane. -/
theorem VectorLoad.steps_store {v : VectorLoad} (kind : v.lane.kind = .store) (pos : 0 < v.lane.size) {x y : World} {a k : Nat}
    {t : Nat × Nat × Nat} (c : v.complete.cell x.regs = some a)
    (p : x.mem.allows 2 v.lane.place.view a (v.lanes.length * v.lane.size) = true) (lt : k < v.lanes.length)
    (fits : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw) (acc : y.mem.access = x.mem.access)
    (addr : y.regs v.lane.aw v.lane.addr = x.regs v.lane.aw v.lane.addr)
    (base : ∀ q, v.lane.place.base = some q → y.regs v.lane.aw q = x.regs v.lane.aw q)
    (value : y.regs v.lane.w t.2.2 = x.regs v.lane.w t.2.2)
    (apart : ∀ n ∈ [t.1, t.2.1], n ≠ v.lane.addr ∧ n ≠ t.2.2 ∧ ∀ q, v.lane.place.base = some q → n ≠ q) :
    ∃ z, runFixed (v.steps k t) y = some z ∧
      z.mem = y.mem.store v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big (x.regs v.lane.w t.2.2) ∧
      ∀ w q, q ∉ [t.1, t.2.1] → z.regs w q = y.regs w q := by
  have store : ∀ (u : World) (at' : Nat), u.mem = y.mem →
      u.regs v.lane.aw at' = Op.add.eval (x.regs v.lane.aw v.lane.addr) (.val (BitVec.ofNat v.lane.aw (k * v.lane.size))) →
      (∀ q, v.lane.place.base = some q → u.regs v.lane.aw q = x.regs v.lane.aw q) →
      u.regs v.lane.w t.2.2 = x.regs v.lane.w t.2.2 →
      ({ v.lane with addr := at', reg := t.2.2, align := Nat.gcd v.lane.align (k * v.lane.size) } : MemoryEffect).run u =
        some ⟨u.regs, y.mem.store v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big (x.regs v.lane.w t.2.2)⟩ := by
    intro u at' um ha hb hv
    have al : y.mem.allows 2 v.lane.place.view (a + k * v.lane.size) v.lane.size = true := by
      rw [allows_access acc]; exact MemoryState.allows_part p lt
    unfold MemoryEffect.run
    rw [VectorLoad.cell_lane pos c lt fits ha hb]
    dsimp only
    rw [um, hv]
    simp only [MemoryEffect.level, kind, reduceCtorEq, ite_false, al, ite_true]
  unfold VectorLoad.steps
  dsimp only
  by_cases zero : k = 0
  · subst zero
    simp only [ite_true, runFixed, MemoryInst.run]
    rw [store y _ rfl ?_ base value]
    · exact ⟨_, rfl, rfl, fun _ _ _ => rfl⟩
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
    have keep : ∀ w q, q ≠ t.1 → q ≠ t.2.1 → s₂ w q = y.regs w q := fun w q n1 n2 =>
      (Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => n2 e).trans (Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => n1 e)
    simp only [MemoryInst.run]
    rw [store ⟨s₂, y.mem⟩ t.2.1 rfl ?_ ?_ ?_]
    · refine ⟨_, rfl, rfl, fun w q no => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      exact keep w q no.1 no.2
    · show s₂ v.lane.aw t.2.1 = _
      have o : s₁ v.lane.aw v.lane.addr = y.regs v.lane.aw v.lane.addr := Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => a1.1 e.symm
      simp only [s₂, Regs.set_same]
      rw [o, addr]
      simp only [s₁, Regs.set_same]
    · intro q hq
      exact (keep _ q (a1.2.2 q hq).symm (a2.2.2 q hq).symm).trans (base q hq)
    · exact (keep _ _ a1.2.1.symm a2.2.1.symm).trans value

theorem VectorLoad.from_store {v : VectorLoad} (kind : v.lane.kind = .store) (pos : 0 < v.lane.size) {x : World} {a : Nat}
    (c : v.complete.cell x.regs = some a) (p : x.mem.allows 2 v.lane.place.view a (v.lanes.length * v.lane.size) = true)
    (fits : a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw) :
    ∀ (ts : List (Nat × Nat × Nat)) (k : Nat) (y : World), k + ts.length ≤ v.lanes.length → y.mem.access = x.mem.access →
      y.regs v.lane.aw v.lane.addr = x.regs v.lane.aw v.lane.addr →
      (∀ q, v.lane.place.base = some q → y.regs v.lane.aw q = x.regs v.lane.aw q) →
      (∀ t ∈ ts, y.regs v.lane.w t.2.2 = x.regs v.lane.w t.2.2) →
      (∀ n ∈ places ts, n ≠ v.lane.addr ∧ (∀ t ∈ ts, n ≠ t.2.2) ∧ ∀ q, v.lane.place.base = some q → n ≠ q) →
      ∃ z, runFixed (v.from k ts) y = some z ∧
        z.mem = y.mem.storeLanes v.lane.place.store (a + k * v.lane.size) v.lane.size v.lane.big
          (ts.map fun t => x.regs v.lane.w t.2.2) ∧
        ∀ w q, q ∉ places ts → z.regs w q = y.regs w q
  | [], k, y, _, _, _, _, _, _ => ⟨y, rfl, rfl, fun _ _ _ => rfl⟩
  | t :: ts, k, y, le, acc, addr, base, value, apart => by
    have split' : places (t :: ts) = [t.1, t.2.1] ++ places ts := rfl
    rw [split'] at apart
    simp only [List.length_cons] at le
    have mine := fun n m => apart n (List.mem_append_left _ m)
    obtain ⟨u, ru, um, uk⟩ := VectorLoad.steps_store (t := t) kind pos c p (show k < v.lanes.length by omega) fits acc addr base
      (value t (.head _)) fun n m => ⟨(mine n m).1, (mine n m).2.1 t (.head _), (mine n m).2.2⟩
    have hold : ∀ q, (∀ n ∈ [t.1, t.2.1], n ≠ q) → ∀ w, u.regs w q = y.regs w q := fun q no w => uk w q fun m => no q m rfl
    obtain ⟨z, rz, zm, zk⟩ := VectorLoad.from_store kind pos c p fits ts (k + 1) u (by omega) (by rw [um]; exact acc)
      (by rw [hold _ fun n m => (mine n m).1, addr]) (fun q hq => by rw [hold _ fun n m => (mine n m).2.2 q hq, base q hq])
      (fun t' m => by rw [hold _ fun n m' => (mine n m').2.1 t' (.tail _ m), value t' (.tail _ m)])
      (fun n m => ⟨(apart n (List.mem_append_right _ m)).1, fun t' m' => (apart n (List.mem_append_right _ m)).2.1 t' (.tail _ m'),
        (apart n (List.mem_append_right _ m)).2.2⟩)
    refine ⟨z, ?_, ?_, fun w q no => ?_⟩
    · rw [VectorLoad.from, runFixed_append, ru]; exact rz
    · rw [zm, um, show a + (k + 1) * v.lane.size = a + k * v.lane.size + v.lane.size by rw [Nat.succ_mul]; omega]
      rfl
    · rw [split', List.mem_append, not_or] at no
      rw [zk w q no.2, uk w q no.1]

/-- **The instructions of the importer are the vector store.** `fresh`: the importer gives each register a new number.
    `VectorLoad.fits_space` gives `fits` for each address space. -/
theorem VectorLoad.store_runs (v : VectorLoad) (kind : v.lane.kind = .store) (pos : 0 < v.lane.size) (x : World)
    (fits : ∀ a, v.complete.cell x.regs = some a → a + v.lanes.length * v.lane.size ≤ 2 ^ v.lane.aw)
    (fresh : ∀ n ∈ v.all :: places v.lanes, n ≠ v.lane.addr ∧ (∀ t ∈ v.lanes, n ≠ t.2.2) ∧ ∀ q, v.lane.place.base = some q → n ≠ q)
    (r : Option World) (run : MemoryRuns v.store x r) :
    match v.complete.cell x.regs with
    | none => r = none
    | some a =>
      if x.mem.allows 2 v.lane.place.view a (v.lanes.length * v.lane.size) = true then
        ∃ z, r = some z ∧ (∀ w q, q ∉ v.all :: places v.lanes → z.regs w q = x.regs w q) ∧
          z.mem = x.mem.storeLanes v.lane.place.store a v.lane.size v.lane.big (v.lanes.map fun t => x.regs v.lane.w t.2.2)
      else r = none := by
  rw [runFixed_spec (by rw [VectorLoad.store, List.all_cons, List.all_cons, v.from_fixed]; rfl)] at run
  subst run
  let s := x.regs.set v.complete.w v.all (.val 0)
  have keep : ∀ q, v.all ≠ q → ∀ w, s w q = x.regs w q := fun q no w => Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => no e.symm
  have own := fresh v.all (.head _)
  have head : runFixed v.store x = (v.complete.run ⟨s, x.mem⟩).bind (runFixed (v.from 0 v.lanes)) := by
    simp [VectorLoad.store, runFixed, MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, s]
  have cell : v.complete.cell s = v.complete.cell x.regs :=
    MemoryEffect.cell_at (e := v.complete) (reg := v.complete.reg) (w := v.complete.w) rfl rfl (keep _ own.1 _)
      fun q hq => keep _ (own.2.2 q hq) _
  rw [head]
  have k' : v.complete.kind = .store := kind
  unfold MemoryEffect.run
  rw [cell]
  cases c : v.complete.cell x.regs with
  | none => rfl
  | some a =>
    simp only [MemoryEffect.level, k', reduceCtorEq, ite_false]
    by_cases p : x.mem.allows 2 v.lane.place.view a (v.lanes.length * v.lane.size) = true
    · have p' : x.mem.allows 2 v.complete.place.view a v.complete.size = true := p
      simp only [p, p', ite_true, Option.bind_some]
      obtain ⟨z, rz, zm, zk⟩ := VectorLoad.from_store kind pos c p (fits a c) v.lanes 0
        ⟨s, x.mem.store v.complete.place.store a v.complete.size v.complete.big (s v.complete.w v.complete.reg)⟩ (by omega) rfl
        (keep _ own.1 _) (fun q hq => keep _ (own.2.2 q hq) _) (fun t m => keep _ (own.2.1 t m) _) (fun n m => fresh n (.tail _ m))
      refine ⟨z, rz, fun w q no => ?_, ?_⟩
      · rw [List.mem_cons, not_or] at no
        rw [zk w q no.2]
        exact keep q (fun e => no.1 e.symm) _
      · rw [zm, Nat.zero_mul, Nat.add_zero]
        refine MemoryState.storeLanes_over _ _ _ a rfl fun st' b no => ?_
        rw [List.length_map] at no
        exact MemoryState.store_other _ _ _ no
    · have p' : ¬ x.mem.allows 2 v.complete.place.view a v.complete.size = true := p
      simp only [p, p', ite_false, Bool.false_eq_true]
      rfl

end GMIR
