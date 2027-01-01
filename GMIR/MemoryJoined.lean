import GMIR.ChoiceGhost
import GMIR.EntryContract
import GMIR.MemoryObjects

/-!
Live-in registers that are the lanes of one value.

A function can read a vector from live-in registers and write its lanes as larger words. `G_BITCAST` of `<8 x s16>` to `<4 x s32>` puts
two lanes into one word, so one poison lane would make the other lane poison too. The entry contract excludes this: each live-in has a
value. So lanes of equal width are the parts of one wide value. `joinedLanes` takes the lanes from that value, and the two programs start
with it. Then a proof for *each* entry state (for example with `dividedOK`) gives the claim under the entry contract.

The wide value is in a register that no instruction and no observation mentions.
-/

namespace GMIR
open RegionCore

theorem exists_bits (g : Nat → Bool) : ∀ m : Nat, ∃ v : BitVec m, ∀ i, i < m → v.getLsbD i = g i
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨v, h⟩ := exists_bits g m
    refine ⟨BitVec.cons (g m) v, fun i lt => ?_⟩
    rw [BitVec.getLsbD_cons]
    split
    · rename_i e; rw [e]
    · exact h i (by omega)

/-- The instruction neither reads nor writes the register. -/
def MemoryInst.avoids (d : Nat × Nat) : MemoryInst → Bool
  | .pure i => i.avoids d
  | .access e => match e.place with
    | .space _ => !decide ((e.aw, e.addr) = d) && !decide ((e.w, e.reg) = d)
    | .frame _ _ => false

/-- The world with another value in one register. -/
def World.put (x : World) {w : Nat} (y : Nat) (v : Value w) : World := ⟨x.regs.set w y v, x.mem⟩

theorem MemoryInst.run_put {i : MemoryInst} {w y : Nat} (ok : i.avoids (w, y) = true) (v : Value w) (x : World) (n : Nat) :
    i.run (x.put y v) n = (i.run x n).map fun z => z.put y v := by
  have comm : ∀ (s : Regs) (w' d : Nat) (u : Value w'), (w', d) ≠ (w, y) →
      (s.set w y v).set w' d u = (s.set w' d u).set w y v := fun s w' d u ne =>
    (Regs.set_comm s v u fun ⟨a, b⟩ => ne (by rw [a, b]))
  cases i with
  | pure i =>
    simp only [MemoryInst.avoids, ChoiceInst.avoids, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
    obtain ⟨val, stop⟩ := ChoiceInst.ignores_set ok.1 x.regs v n
    simp only [MemoryInst.run, World.put, ChoiceInst.run_eq, stop]
    split
    · rfl
    · simp only [Option.map_some, val]
      rw [comm x.regs i.def.1 i.def.2 _ ok.2]
  | access e =>
    obtain ⟨kind, place, aw, addr, size, align, we, reg, big, lanes, extend, order, guard, update, source, origin⟩ := e
    cases place with
    | frame k b => cases ok
    | space m =>
      simp only [MemoryInst.avoids, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
      have ra : (x.regs.set w y v) aw addr = x.regs aw addr :=
        Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ok.1 (by rw [a, b])
      have rv : (x.regs.set w y v) we reg = x.regs we reg :=
        Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ok.2 (by rw [a, b])
      simp only [MemoryInst.run, MemoryEffect.run, MemoryEffect.cell, World.put, ra, rv]
      split
      · rfl
      · split
        · cases kind <;> simp only [Option.map_some, Option.map_none, comm _ _ _ _ ok.2]
        · rfl

theorem MemoryRuns.put {w y : Nat} (v : Value w) : ∀ {A : List MemoryInst} {x : World} {r : Option World},
    A.all (MemoryInst.avoids (w, y)) = true → MemoryRuns A x r → MemoryRuns A (x.put y v) (r.map fun z => z.put y v)
  | [], _, _, _, .nil _ => .nil _
  | i :: A, x, _, ok, run => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases run with
    | @trap _ _ _ n e => exact .trap (n := n) (by rw [MemoryInst.run_put ok.1, e]; rfl)
    | @cons _ _ _ z n _ e rest =>
      exact .cons (n := n) (y := z.put y v) (by rw [MemoryInst.run_put ok.1, e]; rfl) (MemoryRuns.put v ok.2 rest)

/-- The `n` lanes of width `w` in the registers from `base`, as parts of the register `y`. -/
def joinedLanes (w n base y : Nat) : List MemoryInst :=
  (List.range n).map fun k => .pure (.det ⟨w, base + k, .part (.input (n := n * w) y) k⟩)

/-- The code does not change a state where the lanes already are the parts. -/
theorem joinedLanes_runs {w base y : Nat} {m : Nat} {x : World} {r : Option World} {A : List MemoryInst} : ∀ {ks : List Nat},
    (∀ k ∈ ks, x.regs w (base + k) = (Expr.part (.input (n := m * w) y) k : Expr w).eval x.regs.env) →
    (MemoryRuns ((ks.map fun k => .pure (.det ⟨w, base + k, .part (.input (n := m * w) y) k⟩)) ++ A) x r ↔ MemoryRuns A x r)
  | [], _ => Iff.rfl
  | k :: ks, h => by
    have one : ∀ n, (MemoryInst.pure (.det ⟨w, base + k, .part (.input (n := m * w) y) k⟩)).run x n = some x := by
      intro n
      have traps : (Expr.part (.input (n := m * w) y) k : Expr w).traps x.regs.env = false := rfl
      simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, traps, ← h k (List.mem_cons_self ..), Regs.set_id]
      rfl
    have rest := joinedLanes_runs (A := A) (r := r) (ks := ks) fun j mj => h j (List.mem_cons_of_mem _ mj)
    constructor
    · intro run
      cases run with
      | trap e => rw [one] at e; cases e
      | cons e run => rw [one] at e; cases e; exact rest.1 run
    · exact fun run => .cons (n := 0) (one 0) (rest.2 run)

/-- **Lanes of one value.** A claim about the programs that take the lanes from one register gives the claim under the entry contract. -/
theorem MemoryProgram.refinesOn_of_joined {C : MemoryContract} {A B : List MemoryInst} {tag tag' : String}
    {obs obs' : List (Nat × Nat)} (w n base y : Nat)
    {ha : closedTerms ([(⟨joinedLanes w n base y ++ A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb : closedTerms ([(⟨joinedLanes w n base y ++ B, .ret tag' obs'⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨joinedLanes w n base y ++ A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb : memoryBlocksOK [(⟨joinedLanes w n base y ++ B, .ret tag' obs'⟩ : MemoryBlock)] = true}
    {ha' : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {hb' : closedTerms ([(⟨B, .ret tag' obs'⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka' : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {kb' : memoryBlocksOK [(⟨B, .ret tag' obs'⟩ : MemoryBlock)] = true}
    (joined : (⟨[⟨joinedLanes w n base y ++ A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C
      ⟨[⟨joinedLanes w n base y ++ B, .ret tag' obs'⟩], hb, kb⟩)
    (c : EntryContract)
    (ok : ((A ++ B).all (MemoryInst.avoids (n * w, y)) && (obs ++ obs').all (fun p => !decide (p = (n * w, y))) &&
      (List.range n).all fun k => c.defined.contains (w, base + k) && !decide ((w, base + k) = (n * w, y))) = true) :
    (⟨[⟨A, .ret tag obs⟩], ha', ka'⟩ : MemoryProgram).RefinesOn C ⟨[⟨B, .ret tag' obs'⟩], hb', kb'⟩ (EntryContract.Holds c) := by
  simp only [Bool.and_eq_true, List.all_append, List.all_eq_true (p := fun k => _ && _), List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨avoidA, avoidB⟩, freeA, freeB⟩, lanes⟩ := ok
  intro z ⟨holds, hz⟩
  -- The value with each lane as a part.
  have bit : ∃ g : Nat → BitVec w, ∀ k, k < n → z.1 w (base + k) = .val (g k) := by
    refine ⟨fun k => match z.1 w (base + k) with | .val v => v | .poison => 0, fun k lt => ?_⟩
    obtain ⟨v, e⟩ := holds w (base + k) (lanes k lt).1
    simp only [e]
  obtain ⟨g, hg⟩ := bit
  obtain ⟨v, hv⟩ := exists_bits (fun i => (g (i / w)).getLsbD (i % w)) (n * w)
  let z' : Regs × MemoryState := (z.1.set (n * w) y (.val v), z.2)
  have start : ∀ k ∈ List.range n,
      z'.1 w (base + k) = (Expr.part (.input (n := n * w) y) k : Expr w).eval z'.1.env := by
    intro k m
    have lt := List.mem_range.1 m
    have own : z'.1 w (base + k) = z.1 w (base + k) :=
      Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => (lanes k lt).2 (by rw [b, ← a])
    have wide : z'.1 (n * w) y = .val v := Regs.set_same _ _ _ _
    rw [own, hg k lt]
    show _ = extractBits (k * w) (z'.1 (n * w) y)
    rw [wide]
    show Value.val (g k) = Value.val ((v >>> (k * w)).setWidth w)
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have room : k * w + i < n * w := by
      have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at this
      omega
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hv _ room]
    have d : (k * w + i) / w = k := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
    have r : (k * w + i) % w = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp [hi, d, r]
  have same : ∀ {os : List (Nat × Nat)}, (os.all fun p => !decide (p = (n * w, y))) = true → ∀ (t : String) (r : Option World),
      resultOf t os (r.map fun x => x.put y (.val v : Value (n * w))) = resultOf t os r := by
    intro os free t r
    cases r with
    | none => rfl
    | some x =>
      simp only [Option.map_some, resultOf, World.put]
      congr 3
      refine List.map_congr_left fun p m => ?_
      have ne : ¬ p = (n * w, y) := by simpa using List.all_eq_true.1 free p m
      rw [Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ne (Prod.ext a b)]
  refine ⟨NMachine.nonempty _, fun t ht => ?_⟩
  obtain ⟨r, run, rfl⟩ := (oneBlock_memory z t).1 ht
  have run' := (joinedLanes_runs (A := B) (x := ⟨z'.1, z'.2⟩) start).2 (run.put (.val v) avoidB)
  obtain ⟨s, hs, al⟩ := (joined z' hz).2 _ ((oneBlock_memory z' _).2 ⟨_, run', rfl⟩)
  obtain ⟨r₁, run₁, rfl⟩ := (oneBlock_memory z' s).1 hs
  have back := ((joinedLanes_runs (A := A) (x := ⟨z'.1, z'.2⟩) start).1 run₁).put (z.1 (n * w) y) avoidA
  have undo : World.put ⟨z'.1, z'.2⟩ y (z.1 (n * w) y) = ⟨z.1, z.2⟩ := by
    have h : (z.1.set (n * w) y (.val v)).set (n * w) y (z.1 (n * w) y) = z.1 := by
      funext w' r'
      by_cases e : w' = n * w ∧ r' = y
      · obtain ⟨rfl, rfl⟩ := e
        rw [Regs.set_same]
      · rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    simp only [World.put, z', h]
  rw [undo] at back
  refine ⟨_, (oneBlock_memory z _).2 ⟨_, back, rfl⟩, ?_⟩
  rw [same freeB] at al
  have keep : resultOf tag obs (r₁.map fun x => x.put y (z.1 (n * w) y)) = resultOf tag obs r₁ := by
    cases r₁ with
    | none => rfl
    | some x =>
      simp only [Option.map_some, resultOf, World.put]
      congr 3
      refine List.map_congr_left fun p m => ?_
      have ne : ¬ p = (n * w, y) := by simpa using List.all_eq_true.1 freeA p m
      rw [Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ne (Prod.ext a b)]
  rw [keep]
  exact al

end GMIR
