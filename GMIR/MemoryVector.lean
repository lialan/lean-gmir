import GMIR.MemorySites
import GMIR.MemoryStore

/-!
Loads and stores of a vector of fixed length (Phase 2.8, C1, 28C04).

**One semantics.** `MemoryEffect.run` stays the only definition that reads or writes memory. `MemoryEffect.vector` is a list
of instructions with plain effects: for each lane the address and one access, and then one load of the complete range into a
register that nothing uses. `vector_store_runs` and `vector_load_runs` state the complete meaning of the list:

* It has undefined behavior exactly if the address is poison, is not a multiple of the alignment, or the complete range goes
  around the address space or has a byte without permission.
* A store changes the bytes that `MemoryState.storeLanes` changes, and no other byte. The lane 0 is at the lowest address.
* A load gives the lane `k` the bytes at `k` times the size of a lane.
* A poison lane makes only its own bytes poison, and a poison byte makes only its own lane poison.

**The load of the complete range.** The lanes alone can go around the end of the address space, and the vector access can
not. This load has undefined behavior in that case. It is not necessary if the alignment is at least the size of the vector
(`c = none`): then an aligned address is never near the end.

**Frame objects.** An address of a frame object is an offset from the register of the object, and this offset goes around the
address space at another place than the address. So the theorems need `fits`: the offsets of the access do not go around.
`cell_fits` gives it for each address space. For a frame object it is true for each access inside an object that is not larger
than its address space.
-/

namespace GMIR
open RegionCore

/-- The access of the lane `k`. It has `b` bytes, its address is in the register `t` and its value in the register `r`. -/
def MemoryEffect.lane (e : MemoryEffect) (b k t r : Nat) : MemoryEffect :=
  { e with addr := t, size := b, align := Nat.gcd e.align (k * b), w := 8 * b, reg := r, lanes := 1 }

/-- The instructions of the lanes from the lane `k`. Each lane has a register for its address and one for its value. -/
def MemoryEffect.laneInsts (e : MemoryEffect) (b : Nat) : Nat → List (Nat × Nat) → List MemoryInst
  | _, [] => []
  | k, (t, r) :: l =>
    .pure (.det ⟨e.aw, t, .bin .add (.input e.addr) (.lit (BitVec.ofNat e.aw (k * b)))⟩) :: .access (e.lane b k t r) ::
      e.laneInsts b (k + 1) l

/-- The load of the complete range into the register `c`. -/
def MemoryEffect.range (e : MemoryEffect) (c : Nat) : MemoryEffect :=
  { e with kind := .load, w := 8 * e.size, reg := c, lanes := 1 }

def MemoryEffect.rangeInsts (e : MemoryEffect) : Option Nat → List MemoryInst
  | some c => [.access (e.range c)]
  | none => []

/-- The conditions on the registers. `l` has the address register and the value register of each lane. -/
def MemoryEffect.vectorOK (e : MemoryEffect) (b : Nat) (l : List (Nat × Nat)) (c : Option Nat) : Bool :=
  (match e.place with
    | .space _ => true
    | .frame _ q => l.all fun p => p.1 != q && (e.kind == .store || (8 * b, p.2) != (e.aw, q))) &&
  decide (2 ≤ l.length) && decide (0 < b) && e.size == l.length * b && e.lanes == l.length &&
  (e.laneInsts b 0 l).all MemoryInst.ok &&
  l.all (fun p => p.1 != e.addr && l.all fun q => (8 * b, q.2) != (e.aw, p.1)) &&
  (e.kind == .store || (l.all (fun p => (8 * b, p.2) != (e.aw, e.addr)) && decide (l.map Prod.snd).Nodup)) &&
  match c with
  | some c => (e.range c).supported
  | none => decide (e.size ≤ e.align) && decide (e.align ∣ 2 ^ e.aw)

/-- The instructions of a vector access. `e.size` is the size of the vector, and `b` the size of a lane. -/
def MemoryEffect.vector (e : MemoryEffect) (b : Nat) (l : List (Nat × Nat)) (c : Option Nat) : Option (List MemoryInst) :=
  if e.vectorOK b l c = true then
    some (e.laneInsts b 0 l ++ e.rangeInsts c)
  else none

/-! ## Lists without a choice -/

def runAll : List MemoryInst → World → Option World
  | [], x => some x
  | i :: A, x => (i.run x 0).bind (runAll A)

theorem runAll_append (A B : List MemoryInst) (x : World) : runAll (A ++ B) x = (runAll A x).bind (runAll B) := by
  induction A generalizing x with
  | nil => rfl
  | cons i A ih =>
    show (i.run x 0).bind (runAll (A ++ B)) = ((i.run x 0).bind (runAll A)).bind (runAll B)
    cases i.run x 0 with
    | none => rfl
    | some y => exact ih y

theorem runs_det {A : List MemoryInst} (h : ∀ i ∈ A, ∀ x n, i.run x n = i.run x 0) (x : World) (r : Option World) :
    MemoryRuns A x r ↔ r = runAll A x := by
  induction A generalizing x with
  | nil => exact ⟨fun m => by cases m; rfl, fun e => e ▸ .nil x⟩
  | cons i A ih =>
    have hi := h i (.head _)
    have ih := ih fun j m => h j (.tail _ m)
    show _ ↔ r = (i.run x 0).bind (runAll A)
    constructor
    · intro m
      cases m with
      | trap e => rw [hi] at e; rw [e]; rfl
      | cons e rest => rw [hi] at e; rw [e]; exact (ih _).1 rest
    · intro e
      cases g : i.run x 0 with
      | none => rw [g] at e; subst e; exact .trap g
      | some y => rw [g] at e; exact .cons g ((ih y).2 e)

theorem laneInsts_fixed (e : MemoryEffect) (b : Nat) : ∀ (l : List (Nat × Nat)) (k : Nat),
    ∀ i ∈ e.laneInsts b k l, ∀ x n, i.run x n = i.run x 0
  | [], _, i, m => by cases m
  | (t, r) :: l, k, i, m => by
    rcases List.mem_cons.1 m with rfl | m
    · intro x n; rfl
    · rcases List.mem_cons.1 m with rfl | m
      · intro x n; rfl
      · exact laneInsts_fixed e b l (k + 1) i m

/-! ## One lane -/

theorem allows_split (m : MemoryState) (l v a n k : Nat) :
    m.allows l v a (n + k) = (m.allows l v a n && m.allows l v (a + n) k) := by
  rw [Bool.eq_iff_iff]
  simp only [MemoryState.allows, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), fun i hi => by have := h (n + i) (by omega); rwa [← Nat.add_assoc] at this⟩
  · rintro ⟨h, g⟩ i hi
    by_cases c : i < n
    · exact h i c
    · have := g (i - n) (by omega)
      rwa [show a + n + (i - n) = a + i by omega] at this

section
variable {e : MemoryEffect} {b k t r a : Nat} {v : BitVec e.aw} {y : World}

/-- The position of the address `v` in the store. -/
def MemoryEffect.start (e : MemoryEffect) (s : Regs) (v : BitVec e.aw) : Option Nat :=
  match e.place with
  | .space _ => some v.toNat
  | .frame _ q => match s e.aw q with
    | .poison => none
    | .val c => some (v - c).toNat

theorem MemoryEffect.cell_eq (e : MemoryEffect) (s : Regs) : e.cell s = match s e.aw e.addr with
    | .poison => none
    | .val v => if v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw then e.start s v else none := by
  cases h : s e.aw e.addr with
  | poison => simp only [MemoryEffect.cell, h]
  | val v =>
    cases p : e.place with
    | space n => simp only [MemoryEffect.cell, MemoryEffect.start, h, p]
    | frame n q => cases c : s e.aw q <;> simp only [MemoryEffect.cell, MemoryEffect.start, h, p, c]

theorem MemoryEffect.cell_poison {e : MemoryEffect} {s : Regs} (h : s e.aw e.addr = .poison) : e.cell s = none := by
  simp only [MemoryEffect.cell_eq, h]

theorem MemoryEffect.cell_val {e : MemoryEffect} {s : Regs} {v : BitVec e.aw} (h : s e.aw e.addr = .val v) :
    e.cell s = if v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw then e.start s v else none := by
  simp only [MemoryEffect.cell_eq, h]

theorem MemoryEffect.start_lane (e : MemoryEffect) (b k t r : Nat) (s : Regs) (v : BitVec e.aw) :
    (e.lane b k t r).start s v = e.start s v := by
  obtain ⟨_, p, aw, addr⟩ := e
  delta MemoryEffect.start
  delta MemoryEffect.lane
  cases p with
  | space n => rfl
  | frame n q => first | rfl | (cases h : s aw q <;> first | rfl | (simp only [h]; done) | (simp only [h]; rfl))

theorem MemoryEffect.start_range (e : MemoryEffect) (c : Nat) (s : Regs) (v : BitVec e.aw) :
    (e.range c).start s v = e.start s v := by
  obtain ⟨_, p, aw, addr⟩ := e
  delta MemoryEffect.start
  delta MemoryEffect.range
  cases p with
  | space n => rfl
  | frame n q => first | rfl | (cases h : s aw q <;> first | rfl | (simp only [h]; done) | (simp only [h]; rfl))

/-- The load of the complete range has the address of the access. -/
theorem MemoryEffect.cell_range (e : MemoryEffect) (c : Nat) (s : Regs) : (e.range c).cell s = e.cell s := by
  cases h : s e.aw e.addr with
  | poison => exact (MemoryEffect.cell_poison (e := e.range c) (s := s) h).trans (MemoryEffect.cell_poison h).symm
  | val v =>
    refine (MemoryEffect.cell_val (e := e.range c) (s := s) (v := v) h).trans (.trans ?_ (MemoryEffect.cell_val h).symm)
    show (if v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw then (e.range c).start s v else none) = _
    rw [MemoryEffect.start_range]

/-- The registers keep the register of the frame object. -/
def MemoryEffect.sameBase (e : MemoryEffect) (s s' : Regs) : Prop :=
  match e.place with
  | .space _ => True
  | .frame _ q => s' e.aw q = s e.aw q

theorem MemoryEffect.start_congr {s s' : Regs} (h : e.sameBase s s') (v : BitVec e.aw) : e.start s' v = e.start s v := by
  cases p : e.place with
  | space n => unfold MemoryEffect.start; simp only [p]
  | frame n q =>
    unfold MemoryEffect.sameBase at h
    simp only [p] at h
    unfold MemoryEffect.start
    simp only [p, h]

/-- An address that is `d` bytes later has a position that is `d` bytes later. -/
theorem MemoryEffect.start_add {s : Regs} {d : Nat} (hs : e.start s v = some a) (fits : v.toNat + d < 2 ^ e.aw)
    (room : a + d < 2 ^ e.aw) : e.start s (v + BitVec.ofNat e.aw d) = some (a + d) := by
  have add : ∀ u : BitVec e.aw, u.toNat + d < 2 ^ e.aw → (u + BitVec.ofNat e.aw d).toNat = u.toNat + d := by
    intro u h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt h]
  cases p : e.place with
  | space n =>
    have st : ∀ u, e.start s u = some u.toNat := fun u => by unfold MemoryEffect.start; simp only [p]
    rw [st v] at hs
    cases hs
    rw [st]
    exact congrArg some (add v fits)
  | frame n q =>
    cases c : s e.aw q with
    | poison =>
      have st : e.start s v = none := by unfold MemoryEffect.start; simp only [p, c]
      rw [st] at hs
      cases hs
    | val c' =>
      have st : ∀ u, e.start s u = some (u - c').toNat := fun u => by unfold MemoryEffect.start; simp only [p, c]
      rw [st v] at hs
      cases hs
      rw [st]
      have move : v + BitVec.ofNat e.aw d - c' = v - c' + BitVec.ofNat e.aw d := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat _ _), BitVec.add_assoc]
      exact congrArg some ((congrArg BitVec.toNat move).trans (add (v - c') room))

/-- The registers of a lane are not the register of the frame object. -/
def MemoryEffect.offBase (e : MemoryEffect) (b : Nat) (p : Nat × Nat) : Prop :=
  match e.place with
  | .space _ => True
  | .frame _ q => p.1 ≠ q ∧ (e.kind = .store ∨ (8 * b, p.2) ≠ (e.aw, q))

/-- The register of the address of a lane. -/
def laneRegs (e : MemoryEffect) (b k t : Nat) (s : Regs) : Regs :=
  s.set e.aw t (Op.add.eval (s e.aw e.addr) (.val (BitVec.ofNat e.aw (k * b))))

theorem runAll_lane (l : List (Nat × Nat)) :
    runAll (e.laneInsts b k ((t, r) :: l)) y =
      ((e.lane b k t r).run ⟨laneRegs e b k t y.regs, y.mem⟩).bind (runAll (e.laneInsts b (k + 1) l)) := by
  show ((MemoryInst.pure _).run y 0).bind _ = _
  have p : (MemoryInst.pure (.det ⟨e.aw, t, .bin .add (.input e.addr) (.lit (BitVec.ofNat e.aw (k * b)))⟩)).run y 0 =
      some ⟨laneRegs e b k t y.regs, y.mem⟩ := by
    simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, Bool.false_eq_true,
      ite_false, Option.map_some, laneRegs]
  rw [p]
  rfl

theorem laneRegs_base (off : e.offBase b (t, r)) : e.sameBase y.regs (laneRegs e b k t y.regs) := by
  unfold MemoryEffect.offBase at off
  unfold MemoryEffect.sameBase
  split
  · trivial
  · rename_i p; rw [p] at off; exact Regs.set_other _ _ _ _ _ _ fun ⟨_, h⟩ => off.1 h.symm

theorem lane_cell (hs : e.start y.regs v = some a) (hv : y.regs e.aw e.addr = .val v) (al : v.toNat % e.align = 0)
    (fits : v.toNat + k * b + b ≤ 2 ^ e.aw) (room : a + k * b + b ≤ 2 ^ e.aw) (pos : 0 < b) (off : e.offBase b (t, r)) :
    (e.lane b k t r).cell (laneRegs e b k t y.regs) = some (a + k * b) := by
  have at' : laneRegs e b k t y.regs e.aw t = .val (v + BitVec.ofNat e.aw (k * b)) := by
    unfold laneRegs; rw [Regs.set_same, hv]; rfl
  have num : (v + BitVec.ofNat e.aw (k * b)).toNat = v.toNat + k * b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  have ok : (v.toNat + k * b) % Nat.gcd e.align (k * b) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_of_mod_eq_zero al)) (Nat.gcd_dvd_right ..))
  have good : (v + BitVec.ofNat e.aw (k * b)).toNat % Nat.gcd e.align (k * b) = 0 ∧
      (v + BitVec.ofNat e.aw (k * b)).toNat + b ≤ 2 ^ e.aw := by
    rw [num]; exact ⟨ok, fits⟩
  rw [MemoryEffect.cell_val (e := e.lane b k t r) (s := laneRegs e b k t y.regs) (v := v + BitVec.ofNat e.aw (k * b)) at',
    MemoryEffect.start_lane, MemoryEffect.start_congr (laneRegs_base off)]
  exact (ite_eq_left good).trans (MemoryEffect.start_add hs (by omega) (by omega))

/-- Without an address, or with a wrong alignment, the lane 0 has undefined behavior. -/
theorem lane_zero (off : e.offBase b (t, r))
    (h : ∀ v : BitVec e.aw, y.regs e.aw e.addr = .val v → v.toNat % e.align ≠ 0 ∨ e.start y.regs v = none) :
    (e.lane b 0 t r).run ⟨laneRegs e b 0 t y.regs, y.mem⟩ = none := by
  have c : (e.lane b 0 t r).cell (laneRegs e b 0 t y.regs) = none := by
    have at' : laneRegs e b 0 t y.regs e.aw t = Op.add.eval (y.regs e.aw e.addr) (.val (BitVec.ofNat e.aw (0 * b))) :=
      Regs.set_same ..
    cases hv : y.regs e.aw e.addr with
    | poison =>
      have p : laneRegs e b 0 t y.regs e.aw t = .poison := by rw [at', hv]; rfl
      exact MemoryEffect.cell_poison (e := e.lane b 0 t r) (s := laneRegs e b 0 t y.regs) p
    | val v =>
      have z : v + BitVec.ofNat e.aw (0 * b) = v := by simp
      have p : laneRegs e b 0 t y.regs e.aw t = .val v := by rw [at', hv]; exact congrArg Value.val z
      rw [MemoryEffect.cell_val (e := e.lane b 0 t r) (s := laneRegs e b 0 t y.regs) (v := v) p,
        MemoryEffect.start_lane, MemoryEffect.start_congr (laneRegs_base off)]
      rcases h v hv with h | h
      · refine ite_eq_right fun g => h ?_
        have g : v.toNat % Nat.gcd e.align (0 * b) = 0 := g.1
        rwa [Nat.zero_mul, Nat.gcd_zero_right] at g
      · rw [h]
        split <;> rfl
  unfold MemoryEffect.run
  rw [c]
end

/-- The lanes do not change the register of the address. -/
theorem lanes_keep {e : MemoryEffect} {b : Nat} : ∀ (l : List (Nat × Nat)) (k : Nat) (y z : World),
    (∀ p ∈ l, p.1 ≠ e.addr) → (e.kind = .store ∨ ∀ p ∈ l, (8 * b, p.2) ≠ (e.aw, e.addr)) →
    runAll (e.laneInsts b k l) y = some z → z.regs e.aw e.addr = y.regs e.aw e.addr
  | [], _, y, z, _, _, h => by cases h; rfl
  | (t, r) :: l, k, y, z, ht, hr, h => by
    rw [runAll_lane] at h
    cases g : (e.lane b k t r).run ⟨laneRegs e b k t y.regs, y.mem⟩ with
    | none => rw [g] at h; cases h
    | some u =>
      rw [g] at h
      rw [lanes_keep l (k + 1) u z (fun p m => ht p (.tail _ m)) (hr.imp id fun hr p m => hr p (.tail _ m)) h]
      have own : laneRegs e b k t y.regs e.aw e.addr = y.regs e.aw e.addr :=
        Regs.set_other _ _ _ _ _ _ fun ⟨_, q⟩ => ht _ (.head _) q.symm
      rw [← own]
      unfold MemoryEffect.run at g
      split at g
      · cases g
      · split at g
        · split at g
          · rename_i kd
            cases g
            rcases hr with hr | hr
            · have kd : e.kind = .load := kd
              rw [hr] at kd; cases kd
            · exact Regs.set_other _ _ _ _ _ _ fun ⟨p, q⟩ => hr _ (.head _) (by rw [p, q]; rfl)
          · cases g; rfl
          · cases g
        · cases g

/-! ## Stores -/

theorem store_lanes {e : MemoryEffect} {b a : Nat} {v : BitVec e.aw} (hk : e.kind = .store)
    (al : v.toNat % e.align = 0) (pos : 0 < b) : ∀ (l : List (Nat × Nat)) (k : Nat) (y : World), e.start y.regs v = some a →
    y.regs e.aw e.addr = .val v → v.toNat + (k + l.length) * b ≤ 2 ^ e.aw → a + (k + l.length) * b ≤ 2 ^ e.aw →
    (∀ p ∈ l, p.1 ≠ e.addr ∧ ∀ q ∈ l, (8 * b, q.2) ≠ (e.aw, p.1)) → (∀ p ∈ l, e.offBase b p) →
    if y.mem.allows 2 e.place.view (a + k * b) (l.length * b) = true then
      ∃ s, runAll (e.laneInsts b k l) y =
          some ⟨s, y.mem.storeLanes e.place.store (a + k * b) b e.big (l.map fun p => y.regs (8 * b) p.2)⟩ ∧
        ∀ w q, (∀ p ∈ l, (w, q) ≠ (e.aw, p.1)) → s w q = y.regs w q
    else runAll (e.laneInsts b k l) y = none
  | [], k, y, _, _, _, _, _, _ => by
    have ha : y.mem.allows 2 e.place.view (a + k * b) (([] : List (Nat × Nat)).length * b) = true := by
      simp [MemoryState.allows]
    rw [ite_eq_left ha]
    exact ⟨y.regs, rfl, fun _ _ _ => rfl⟩
  | (t, r) :: l, k, y, hs, hv, fits, room, ok, off => by
    have len : (k + ((t, r) :: l).length) * b = (k + 1 + l.length) * b := by rw [List.length_cons]; congr 1; omega
    have first : (k + 1 + l.length) * b = k * b + b + l.length * b := by rw [Nat.add_mul, Nat.succ_mul]
    have size : ((t, r) :: l).length * b = b + l.length * b := by rw [List.length_cons, Nat.succ_mul]; omega
    rw [len, first] at fits room
    have next : a + k * b + b = a + (k + 1) * b := by rw [Nat.succ_mul]; omega
    rw [runAll_lane, size, allows_split, next]
    have cell := lane_cell (e := e) (t := t) (r := r) (y := y) (k := k) hs hv al (by omega) (by omega) pos (off _ (.head _))
    have value : laneRegs e b k t y.regs (8 * b) r = y.regs (8 * b) r :=
      Regs.set_other _ _ _ _ _ _ fun ⟨p, q⟩ => (ok _ (.head _)).2 _ (.head _) (by rw [p, q])
    have run : (e.lane b k t r).run ⟨laneRegs e b k t y.regs, y.mem⟩ =
        if y.mem.allows 2 e.place.view (a + k * b) b = true then
          some ⟨laneRegs e b k t y.regs, y.mem.store e.place.store (a + k * b) b e.big (y.regs (8 * b) r)⟩ else none := by
      unfold MemoryEffect.run
      rw [cell]
      show (if y.mem.allows (if e.kind = .load then 1 else 2) e.place.view (a + k * b) b = true then
        (match e.kind with | .load => _ | .store => some (World.mk _ (y.mem.store _ _ _ _ (laneRegs e b k t y.regs (8 * b) r))) | _ => none)
        else none) = _
      rw [hk, value]
      simp only [reduceCtorEq, ite_false]
      rfl
    rw [run]
    by_cases ha : y.mem.allows 2 e.place.view (a + k * b) b = true
    · rw [ite_eq_left ha, ha, Bool.true_and]
      show if _ then ∃ s, runAll (e.laneInsts b (k + 1) l) _ = _ ∧ _ else runAll (e.laneInsts b (k + 1) l) _ = none
      have keep : ∀ w q, (w, q) ≠ (e.aw, t) → laneRegs e b k t y.regs w q = y.regs w q :=
        fun w q h => Regs.set_other _ _ _ _ _ _ fun ⟨p, g⟩ => h (by rw [p, g])
      have ih := store_lanes hk al pos l (k + 1)
        ⟨laneRegs e b k t y.regs, y.mem.store e.place.store (a + k * b) b e.big (y.regs (8 * b) r)⟩
        ((MemoryEffect.start_congr (laneRegs_base (off _ (.head _))) v).trans hs)
        (by rw [← hv]; exact keep _ _ fun h => (ok _ (.head _)).1 (Prod.mk.inj h).2.symm) (by rw [first]; exact fits)
        (by rw [first]; exact room)
        (fun p m => ⟨(ok p (.tail _ m)).1, fun q g => (ok p (.tail _ m)).2 q (.tail _ g)⟩) fun p m => off p (.tail _ m)
      have same : (l.map fun p => laneRegs e b k t y.regs (8 * b) p.2) = l.map fun p => y.regs (8 * b) p.2 :=
        List.map_congr_left fun p m => keep _ _ ((ok _ (.head _)).2 p (.tail _ m))
      dsimp only at ih
      rw [same] at ih
      have acc : (y.mem.store e.place.store (a + k * b) b e.big (y.regs (8 * b) r)).allows 2 e.place.view (a + (k + 1) * b)
          (l.length * b) = y.mem.allows 2 e.place.view (a + (k + 1) * b) (l.length * b) := rfl
      rw [acc] at ih
      by_cases a' : y.mem.allows 2 e.place.view (a + (k + 1) * b) (l.length * b) = true
      · rw [ite_eq_left a'] at ih ⊢
        obtain ⟨s, run, off⟩ := ih
        refine ⟨s, ?_, fun w q h => ?_⟩
        · rw [run]
          show _ = some (World.mk s ((y.mem.store _ _ _ _ _).storeLanes _ (a + k * b + b) _ _ _))
          rw [next]
        · rw [off w q fun p m => h p (.tail _ m)]
          exact keep _ _ (h _ (.head _))
      · rw [ite_eq_right a'] at ih ⊢
        exact ih
    · rw [ite_eq_right ha, Bool.eq_false_iff.2 ha, Bool.false_and]
      rfl

/-! ## Loads -/

theorem load_lanes {e : MemoryEffect} {b a : Nat} {v : BitVec e.aw} (hk : e.kind = .load)
    (al : v.toNat % e.align = 0) (pos : 0 < b) : ∀ (l : List (Nat × Nat)) (k : Nat) (y : World), e.start y.regs v = some a →
    y.regs e.aw e.addr = .val v → v.toNat + (k + l.length) * b ≤ 2 ^ e.aw → a + (k + l.length) * b ≤ 2 ^ e.aw →
    (∀ p ∈ l, p.1 ≠ e.addr ∧ ∀ q ∈ l, (8 * b, q.2) ≠ (e.aw, p.1)) → (∀ p ∈ l, e.offBase b p) →
    (∀ p ∈ l, (8 * b, p.2) ≠ (e.aw, e.addr)) → (l.map Prod.snd).Nodup →
    if y.mem.allows 1 e.place.view (a + k * b) (l.length * b) = true then
      ∃ s, runAll (e.laneInsts b k l) y = some ⟨s, y.mem⟩ ∧
        (∀ (j : Nat) (p : Nat × Nat), l[j]? = some p →
          s (8 * b) p.2 = y.mem.loadLane e.place.store a b e.big (8 * b) (k + j)) ∧
        ∀ w q, (∀ p ∈ l, (w, q) ≠ (e.aw, p.1) ∧ (w, q) ≠ (8 * b, p.2)) → s w q = y.regs w q
    else runAll (e.laneInsts b k l) y = none
  | [], k, y, _, _, _, _, _, _, _, _ => by
    have ha : y.mem.allows 1 e.place.view (a + k * b) (([] : List (Nat × Nat)).length * b) = true := by
      simp [MemoryState.allows]
    rw [ite_eq_left ha]
    exact ⟨y.regs, rfl, fun j p h => by simp at h, fun _ _ _ => rfl⟩
  | (t, r) :: l, k, y, hs, hv, fits, room, ok, off, own, nodup => by
    have len : (k + ((t, r) :: l).length) * b = (k + 1 + l.length) * b := by rw [List.length_cons]; congr 1; omega
    have first : (k + 1 + l.length) * b = k * b + b + l.length * b := by rw [Nat.add_mul, Nat.succ_mul]
    have size : ((t, r) :: l).length * b = b + l.length * b := by rw [List.length_cons, Nat.succ_mul]; omega
    rw [len, first] at fits room
    have next : a + k * b + b = a + (k + 1) * b := by rw [Nat.succ_mul]; omega
    rw [runAll_lane, size, allows_split, next]
    have cell := lane_cell (e := e) (t := t) (r := r) (y := y) (k := k) hs hv al (by omega) (by omega) pos (off _ (.head _))
    generalize hz : (laneRegs e b k t y.regs).set (8 * b) r
      (y.mem.loadLane e.place.store a b e.big (8 * b) k) = z
    have run : (e.lane b k t r).run ⟨laneRegs e b k t y.regs, y.mem⟩ =
        if y.mem.allows 1 e.place.view (a + k * b) b = true then some ⟨z, y.mem⟩ else none := by
      unfold MemoryEffect.run
      rw [cell, ← hz]
      show (if y.mem.allows (if e.kind = .load then 1 else 2) e.place.view (a + k * b) b = true then
        (match e.kind with | .load => some (World.mk _ _) | .store => _ | _ => none) else none) = _
      rw [hk]
      simp only [ite_true]
      rfl
    rw [run]
    have keep : ∀ w q, (w, q) ≠ (e.aw, t) → (w, q) ≠ (8 * b, r) → z w q = y.regs w q := by
      intro w q h g
      rw [← hz, Regs.set_other _ _ _ _ _ _ fun ⟨p, x⟩ => g (by rw [p, x])]
      exact Regs.set_other _ _ _ _ _ _ fun ⟨p, x⟩ => h (by rw [p, x])
    have base : e.sameBase y.regs z := by
      have o := off _ (.head _)
      unfold MemoryEffect.offBase at o
      unfold MemoryEffect.sameBase
      split
      · trivial
      · rename_i p
        rw [p] at o
        exact keep _ _ (fun h => o.1 (Prod.mk.inj h).2.symm) fun h => (o.2.resolve_left (by rw [hk]; decide)) h.symm
    by_cases ha : y.mem.allows 1 e.place.view (a + k * b) b = true
    · rw [ite_eq_left ha, ha, Bool.true_and]
      show if _ then ∃ s, runAll (e.laneInsts b (k + 1) l) _ = _ ∧ _ else runAll (e.laneInsts b (k + 1) l) _ = none
      have nd := List.nodup_cons.1 (show (r :: l.map Prod.snd).Nodup from nodup)
      have ih := load_lanes hk al pos l (k + 1) ⟨z, y.mem⟩ ((MemoryEffect.start_congr base v).trans hs)
        (by rw [← hv]
            exact keep _ _ (fun h => (ok _ (.head _)).1 (Prod.mk.inj h).2.symm) fun h => own _ (.head _) h.symm)
        (by rw [first]; exact fits) (by rw [first]; exact room)
        (fun p m => ⟨(ok p (.tail _ m)).1, fun q g => (ok p (.tail _ m)).2 q (.tail _ g)⟩) (fun p m => off p (.tail _ m))
        (fun p m => own p (.tail _ m)) nd.2
      dsimp only at ih
      by_cases a' : y.mem.allows 1 e.place.view (a + (k + 1) * b) (l.length * b) = true
      · rw [ite_eq_left a'] at ih ⊢
        obtain ⟨s, run, val, off⟩ := ih
        refine ⟨s, run, fun j p h => ?_, fun w q h => ?_⟩
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            show s (8 * b) r = _
            rw [off (8 * b) r fun p m => ⟨(ok p (.tail _ m)).2 _ (.head _), fun h =>
              nd.1 ((Prod.mk.inj h).2 ▸ List.mem_map_of_mem m)⟩, ← hz, Regs.set_same]
            rfl
          | succ j =>
            simp only [List.getElem?_cons_succ] at h
            rw [val j p h, show k + 1 + j = k + (j + 1) by omega]
        · rw [off w q fun p m => h p (.tail _ m)]
          exact keep _ _ (h _ (.head _)).1 (h _ (.head _)).2
      · rw [ite_eq_right a'] at ih ⊢
        exact ih
    · rw [ite_eq_right ha, Bool.eq_false_iff.2 ha, Bool.false_and]
      rfl

/-! ## The complete access -/

/-- The address of the complete access, or `none` for undefined behavior. -/
def MemoryEffect.whole (e : MemoryEffect) (x : World) : Option Nat :=
  match e.cell x.regs with
  | none => none
  | some a => if x.mem.allows e.level e.place.view a e.size = true then some a else none

theorem range_run {e : MemoryEffect} {c : Nat} (z : World) :
    (e.range c).run z = match z.regs e.aw e.addr with
      | .poison => none
      | .val v => if v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw then
          match e.start z.regs v with
          | none => none
          | some a => if z.mem.allows 1 e.place.view a e.size = true then
              some ⟨z.regs.set (8 * e.size) c (z.mem.load e.place.store a e.size e.big (8 * e.size)), z.mem⟩ else none
        else none := by
  unfold MemoryEffect.run
  rw [MemoryEffect.cell_range, MemoryEffect.cell_eq]
  cases z.regs e.aw e.addr with
  | poison => rfl
  | val v =>
    dsimp only
    by_cases f : v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw
    · rw [ite_eq_left f, ite_eq_left f]; cases e.start z.regs v <;> rfl
    · simp only [if_neg f] <;> rfl

theorem whole_eq {e : MemoryEffect} (x : World) :
    e.whole x = match x.regs e.aw e.addr with
      | .poison => none
      | .val v => if v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw then
          match e.start x.regs v with
          | none => none
          | some a => if x.mem.allows e.level e.place.view a e.size = true then some a else none
        else none := by
  unfold MemoryEffect.whole
  rw [MemoryEffect.cell_eq]
  cases x.regs e.aw e.addr with
  | poison => rfl
  | val v =>
    dsimp only
    by_cases f : v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw
    · simp only [if_pos f] <;> rfl
    · simp only [if_neg f] <;> rfl

/-- `fits` of the theorems below for an address space. -/
theorem MemoryEffect.cell_fits {e : MemoryEffect} {n : Nat} (hp : e.place = .space n) {s : Regs} {a : Nat}
    (h : e.cell s = some a) : a + e.size ≤ 2 ^ e.aw := by
  rw [MemoryEffect.cell_eq] at h
  split at h
  · cases h
  · rename_i v _
    split at h
    · rename_i f
      have st : e.start s v = some v.toNat := by unfold MemoryEffect.start; simp only [hp]
      rw [st] at h
      cases h
      exact f.2
    · cases h

structure VectorOK (e : MemoryEffect) (b : Nat) (l : List (Nat × Nat)) (c : Option Nat) : Prop where
  place : ∀ p ∈ l, e.offBase b p
  many : 2 ≤ l.length
  pos : 0 < b
  size : e.size = l.length * b
  regs : ∀ p ∈ l, p.1 ≠ e.addr ∧ ∀ q ∈ l, (8 * b, q.2) ≠ (e.aw, p.1)
  kind : e.kind = .store ∨ (∀ p ∈ l, (8 * b, p.2) ≠ (e.aw, e.addr)) ∧ (l.map Prod.snd).Nodup
  room : c = none → e.size ≤ e.align ∧ e.align ∣ 2 ^ e.aw

theorem MemoryEffect.vectorOK_sound {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat}
    (h : e.vectorOK b l c = true) : VectorOK e b l c := by
  simp only [MemoryEffect.vectorOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p, many⟩, pos⟩, size⟩, _⟩, _⟩, regs⟩, kind⟩, room⟩ := h
  refine ⟨?_, many, pos, size, regs, kind, fun e => ?_⟩
  · intro r m
    unfold MemoryEffect.offBase
    split
    · trivial
    · rename_i q
      simp only [q, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at p
      exact p r m
  · subst e
    simpa using room

/-- The complete list has undefined behavior if the complete access has. -/
theorem vector_none {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat} (ok : VectorOK e b l c) {x : World}
    (bad : ∀ v : BitVec e.aw, x.regs e.aw e.addr = .val v →
      ¬ (v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw) ∨ e.start x.regs v = none) :
    runAll (e.laneInsts b 0 l ++ e.rangeInsts c) x = none := by
  rw [runAll_append]
  by_cases al : ∀ v : BitVec e.aw, x.regs e.aw e.addr = .val v → v.toNat % e.align ≠ 0 ∨ e.start x.regs v = none
  · have many := ok.many
    cases l with
    | nil => simp at many
    | cons p l =>
      obtain ⟨t, r⟩ := p
      rw [runAll_lane, lane_zero (ok.place _ (.head _)) al]
      rfl
  · have ⟨v, hv, al, st⟩ : ∃ v : BitVec e.aw, x.regs e.aw e.addr = .val v ∧ v.toNat % e.align = 0 ∧ e.start x.regs v ≠ none := by
      simpa only [Classical.not_forall, not_imp, not_or, ne_eq, Classical.not_not, exists_prop] using al
    have wrap : ¬ v.toNat + e.size ≤ 2 ^ e.aw := fun f => (bad v hv).elim (fun g => g ⟨al, f⟩) st
    cases c with
    | none =>
      exfalso
      obtain ⟨le, q, hq⟩ := ok.room rfl
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero al
      have lt := v.isLt
      have : j < q := Nat.lt_of_mul_lt_mul_left (a := e.align) (by omega)
      have : e.align * (j + 1) ≤ e.align * q := Nat.mul_le_mul_left _ this
      rw [Nat.mul_succ] at this
      omega
    | some c =>
      cases g : runAll (e.laneInsts b 0 l) x with
      | none => rfl
      | some z =>
        have keep := lanes_keep l 0 x z (fun p m => (ok.regs p m).1) (ok.kind.imp id And.left) g
        show ((e.range c).run z).bind _ = none
        rw [range_run, keep, hv]
        dsimp only
        rw [ite_eq_right fun f => wrap f.2]
        rfl

theorem vector_fixed (e : MemoryEffect) (b : Nat) (l : List (Nat × Nat)) (c : Option Nat) :
    ∀ i ∈ e.laneInsts b 0 l ++ e.rangeInsts c,
      ∀ x n, i.run x n = i.run x 0 := by
  intro i m
  rcases List.mem_append.1 m with m | m
  · exact laneInsts_fixed e b l 0 i m
  · cases c with
    | none => cases m
    | some c => cases List.mem_singleton.1 m; intro _ _; rfl

/-- **The meaning of a vector store.** It writes the lanes, the lane 0 at the lowest address, and no other byte. It has
    undefined behavior exactly if the access to the complete range has. Only the added registers change. -/
theorem MemoryEffect.vector_store_runs {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat}
    {A : List MemoryInst} (h : e.vector b l c = some A) (hk : e.kind = .store) (x : World)
    (fits : ∀ a, e.cell x.regs = some a → a + e.size ≤ 2 ^ e.aw) :
    match e.whole x with
    | none => ∀ r, MemoryRuns A x r ↔ r = none
    | some a => ∃ s, (∀ r, MemoryRuns A x r ↔
        r = some ⟨s, x.mem.storeLanes e.place.store a b e.big (l.map fun p => x.regs (8 * b) p.2)⟩) ∧
        ∀ w q, (∀ p ∈ l, (w, q) ≠ (e.aw, p.1)) → (∀ d, c = some d → (w, q) ≠ (8 * e.size, d)) → s w q = x.regs w q := by
  unfold MemoryEffect.vector at h
  split at h
  · rename_i good
    cases h
    have ok := vectorOK_sound good
    have runs := runs_det (vector_fixed e b l c) x
    have bad := vector_none ok (x := x)
    have eq := whole_eq (e := e) x
    cases hv : x.regs e.aw e.addr with
    | poison =>
      rw [hv] at eq
      rw [eq]
      intro r
      rw [runs, bad fun v h => by rw [hv] at h; cases h]
    | val v =>
      rw [hv] at eq
      dsimp only at eq
      by_cases f : v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw
      · rw [ite_eq_left f] at eq
        cases hs : e.start x.regs v with
        | none =>
          rw [hs] at eq
          rw [eq]
          intro r
          rw [runs, bad fun v' h => by rw [hv] at h; cases h; exact .inr hs]
        | some a =>
          rw [hs] at eq
          dsimp only at eq
          have cell : e.cell x.regs = some a := by
            rw [MemoryEffect.cell_eq, hv]
            dsimp only
            rw [ite_eq_left f, hs]
          have room := fits a cell
          have main := store_lanes hk f.1 ok.pos l 0 x hs hv (by rw [Nat.zero_add, ← ok.size]; exact f.2)
            (by rw [Nat.zero_add, ← ok.size]; exact room) ok.regs ok.place
          simp only [Nat.zero_mul, Nat.add_zero, ← ok.size] at main
          have lev : e.level = 2 := by simp [MemoryEffect.level, hk]
          rw [lev] at eq
          by_cases ha : x.mem.allows 2 e.place.view a e.size = true
          · rw [ite_eq_left ha] at eq main
            rw [eq]
            obtain ⟨s, run, off⟩ := main
            cases c with
            | none =>
              refine ⟨s, fun r => ?_, fun w q h _ => off w q h⟩
              rw [runs, runAll_append, run]; rfl
            | some c =>
              have at' : s e.aw e.addr = .val v := by
                rw [← hv]; exact off _ _ fun p m h => (ok.regs p m).1 (Prod.mk.inj h).2.symm
              have base : e.sameBase x.regs s := by
                unfold MemoryEffect.sameBase
                split
                · trivial
                · rename_i p
                  refine off _ _ fun q m => ?_
                  have o := ok.place q m
                  unfold MemoryEffect.offBase at o
                  rw [p] at o
                  exact fun h => o.1 (Prod.mk.inj h).2.symm
              have st : e.start s v = some a := (MemoryEffect.start_congr base v).trans hs
              have acc : ∀ (xs : List (Value (8 * b))) (m : MemoryState) (a : Nat),
                  (m.storeLanes e.place.store a b e.big xs).access = m.access := by
                intro xs
                induction xs with
                | nil => intro _ _; rfl
                | cons y ys ih => intro m a; exact ih _ _
              refine ⟨s.set (8 * e.size) c ((x.mem.storeLanes e.place.store a b e.big (l.map fun p => x.regs (8 * b) p.2)).load
                e.place.store a e.size e.big (8 * e.size)), fun r => ?_, fun w q h g => ?_⟩
              · rw [runs, runAll_append, run]
                show r = ((e.range c).run _).bind some ↔ _
                rw [range_run]
                dsimp only
                rw [at']
                dsimp only
                rw [ite_eq_left f, st]
                dsimp only
                rw [ite_eq_left (by rw [allows_access (acc _ _ _)]; exact allows_less (by decide) ha)]
                exact Iff.rfl
              · rw [Regs.set_other _ _ _ _ _ _ fun ⟨p, t⟩ => g c rfl (by rw [p, t])]
                exact off w q h
          · rw [ite_eq_right ha] at eq main
            rw [eq]
            intro r
            rw [runs, runAll_append, main]; rfl
      · rw [ite_eq_right f] at eq
        rw [eq]
        intro r
        rw [runs, bad fun v' h => by rw [hv] at h; cases h; exact .inl f]
  · cases h

/-- **The meaning of a vector load.** The lane `k` gets the bytes at `k` times the size of a lane. The memory stays. It has
    undefined behavior exactly if the access to the complete range has. -/
theorem MemoryEffect.vector_load_runs {e : MemoryEffect} {b : Nat} {l : List (Nat × Nat)} {c : Option Nat}
    {A : List MemoryInst} (h : e.vector b l c = some A) (hk : e.kind = .load) (x : World)
    (fits : ∀ a, e.cell x.regs = some a → a + e.size ≤ 2 ^ e.aw) :
    match e.whole x with
    | none => ∀ r, MemoryRuns A x r ↔ r = none
    | some a => ∃ s, (∀ r, MemoryRuns A x r ↔ r = some ⟨s, x.mem⟩) ∧
        (∀ (k : Nat) (p : Nat × Nat), l[k]? = some p →
          s (8 * b) p.2 = x.mem.loadLane e.place.store a b e.big (8 * b) k) ∧
        ∀ w q, (∀ p ∈ l, (w, q) ≠ (e.aw, p.1) ∧ (w, q) ≠ (8 * b, p.2)) → (∀ d, c = some d → (w, q) ≠ (8 * e.size, d)) →
          s w q = x.regs w q := by
  unfold MemoryEffect.vector at h
  split at h
  · rename_i good
    cases h
    have ok := vectorOK_sound good
    have runs := runs_det (vector_fixed e b l c) x
    have bad := vector_none ok (x := x)
    have eq := whole_eq (e := e) x
    have own := ok.kind.resolve_left (by rw [hk]; decide)
    cases hv : x.regs e.aw e.addr with
    | poison =>
      rw [hv] at eq
      rw [eq]
      intro r
      rw [runs, bad fun v h => by rw [hv] at h; cases h]
    | val v =>
      rw [hv] at eq
      dsimp only at eq
      by_cases f : v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw
      · rw [ite_eq_left f] at eq
        cases hs : e.start x.regs v with
        | none =>
          rw [hs] at eq
          rw [eq]
          intro r
          rw [runs, bad fun v' h => by rw [hv] at h; cases h; exact .inr hs]
        | some a =>
          rw [hs] at eq
          dsimp only at eq
          have cell : e.cell x.regs = some a := by
            rw [MemoryEffect.cell_eq, hv]
            dsimp only
            rw [ite_eq_left f, hs]
          have room := fits a cell
          have main := load_lanes hk f.1 ok.pos l 0 x hs hv (by rw [Nat.zero_add, ← ok.size]; exact f.2)
            (by rw [Nat.zero_add, ← ok.size]; exact room) ok.regs ok.place own.1 own.2
          simp only [Nat.zero_mul, Nat.add_zero, ← ok.size, Nat.zero_add] at main
          have lev : e.level = 1 := by simp [MemoryEffect.level, hk]
          rw [lev] at eq
          by_cases ha : x.mem.allows 1 e.place.view a e.size = true
          · rw [ite_eq_left ha] at eq main
            rw [eq]
            obtain ⟨s, run, val, off⟩ := main
            cases c with
            | none =>
              refine ⟨s, fun r => ?_, val, fun w q h _ => off w q h⟩
              rw [runs, runAll_append, run]; rfl
            | some c =>
              have at' : s e.aw e.addr = .val v := by
                rw [← hv]; exact off _ _ fun p m => ⟨fun h => (ok.regs p m).1 (Prod.mk.inj h).2.symm, fun h => own.1 p m h.symm⟩
              have base : e.sameBase x.regs s := by
                unfold MemoryEffect.sameBase
                split
                · trivial
                · rename_i p
                  refine off _ _ fun q m => ?_
                  have o := ok.place q m
                  unfold MemoryEffect.offBase at o
                  rw [p] at o
                  exact ⟨fun h => o.1 (Prod.mk.inj h).2.symm, fun h => (o.2.resolve_left (by rw [hk]; decide)) h.symm⟩
              have st : e.start s v = some a := (MemoryEffect.start_congr base v).trans hs
              refine ⟨s.set (8 * e.size) c (x.mem.load e.place.store a e.size e.big (8 * e.size)),
                fun r => ?_, fun k p h => ?_, fun w q h g => ?_⟩
              · rw [runs, runAll_append, run]
                show r = ((e.range c).run _).bind some ↔ _
                rw [range_run]
                dsimp only
                rw [at']
                dsimp only
                rw [ite_eq_left f, st]
                dsimp only
                rw [ite_eq_left ha]
                exact Iff.rfl
              · have wide : 8 * b ≠ 8 * e.size := by
                  have := ok.pos
                  have : 2 * b ≤ l.length * b := Nat.mul_le_mul_right _ ok.many
                  rw [ok.size]; omega
                rw [Regs.set_other _ _ _ _ _ _ fun ⟨p, _⟩ => wide p]
                exact val k p h
              · rw [Regs.set_other _ _ _ _ _ _ fun ⟨p, t⟩ => g c rfl (by rw [p, t])]
                exact off w q h
          · rw [ite_eq_right ha] at eq main
            rw [eq]
            intro r
            rw [runs, runAll_append, main]; rfl
      · rw [ite_eq_right f] at eq
        rw [eq]
        intro r
        rw [runs, bad fun v' h => by rw [hv] at h; cases h; exact .inl f]
  · cases h

/-! ## Poison lanes

An old register that holds poison permits each value of the new side, also in memory. The importer writes a poison lane as a left
shift by the width of the value. -/

/-- The instruction shifts by a constant that is not less than the width, so its result is poison. -/
def Inst.poisons (fs : List RegFact) (i : Inst) : Bool :=
  match i.e.asShl with
  | some (v, _, k) =>
    match resolve fs v k with
    | (none, c) => decide (i.w ≤ c % 2 ^ v)
    | _ => false
  | none => false

theorem Inst.poisons_sound {fs : List RegFact} {i : Inst} (h : i.poisons fs = true) {s : Regs} (hf : ∀ f ∈ fs, f.Holds s) :
    i.e.eval s.env = .poison := by
  unfold Inst.poisons at h
  split at h
  · rename_i v y k e
    rw [Expr.asShl_eq e]
    have r := resolve_spec hf v k
    split at h
    · rename_i c rc
      rw [rc] at r
      show shift (· <<< ·) (s i.w y) (s v k) = _
      rw [r]
      have big : ¬ (BitVec.ofNat v c).toNat < i.w := by
        rw [BitVec.toNat_ofNat]
        exact Nat.not_lt.2 (of_decide_eq_true h)
      cases s i.w y with
      | poison => rfl
      | val a => simp only [rootValue, constVal, shift, big, ite_false]
    · cases h
  · cases h

/-- The old register `o.2.1` is a register that an old instruction made poison, plus a constant. -/
def MemRel.poisoned (J : MemRel) (o : Nat × Nat × Nat) : Bool :=
  match resolve J.facts o.1 o.2.1 with
  | (some q, _) => J.defs.any fun i => i.def == (o.1, q) && i.poisons J.facts
  | _ => false

/-- **No instruction runs.** A poison register of the old side stands for each new register. -/
theorem MemorySim.poison {D D' : Rel} {J J' : MemRel} (outs : List (Nat × Nat × Nat))
    (ok : (outs.all J.poisoned && frameOK D [] [] outs [] [] D' && J.implies J') = true) : MemorySim D J [] [] D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨poison, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  rintro w a b mem
  have p := poison _ mem
  have v := resolve_spec hj.facts w a
  unfold MemRel.poisoned at p
  dsimp only at p
  split at p
  · rename_i q k e
    obtain ⟨i, mi, h⟩ := List.any_eq_true.1 p
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨d, h⟩ := h
    have st := hj.defs i mi
    unfold Inst.Stands at st
    rw [Inst.poisons_sound h hj.facts] at st
    obtain ⟨iw, dst, ex⟩ := i
    simp only [Inst.def, Prod.mk.injEq] at d
    obtain ⟨rfl, rfl⟩ := d
    rw [e] at v
    have : so iw a = .poison := by
      rw [v]
      show plus (so iw dst) k = _
      have st : so iw dst = .poison := st
      rw [st]; rfl
    show GMIR.Refines (so iw a) (sn iw b)
    rw [this]; exact True.intro
  · cases p

/-- A choice of the old side that no related register needs, for example a dead G_IMPLICIT_DEF. The old side takes any value. -/
theorem MemorySim.forgetChoice {D D' : Rel} {J J' : MemRel} {i : ChoiceInst}
    (ok : ((match i with | .det _ => false | _ => true) && frameOK D [i.def] [] [] [] [] D' && J.free i.def &&
      (J.after i).implies J') = true) : MemorySim D J [.pure i] [] D' J' := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨site, fo⟩, free⟩, im⟩ := ok
  have sim : ChoicesSim D [i] [] D' := by
    cases i with
    | det => cases site
    | pick w d => exact .oldOnly (f := fun _ n => .val (BitVec.ofNat w n)) (fun _ _ => rfl) fo
    | freeze w d a => exact .oldOnly (f := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) fo
    | anyext v w d a => exact .oldOnly (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n)) (fun _ _ => rfl) fo
    | use w d a g => exact .oldOnly (f := fun s n => useValue (s 1 g) (s w a) (BitVec.ofNat w n)) (fun _ _ => rfl) fo
    | call m v w c run d a => exact .oldOnly (f := fun s n => siteValue w run (n % 2 ^ c) (s v a)) (fun _ _ => rfl) fo
    | call₂ m v w c run d a b =>
      exact .oldOnly (f := fun s n => siteValue₂ w run (n % 2 ^ c) (s v a) (s v b)) (fun _ _ => rfl) fo
    | call₃ m v w c run d a b k =>
      exact .oldOnly (f := fun s n => siteValue₃ w run (n % 2 ^ c) (s v a) (s v b) (s v k)) (fun _ _ => rfl) fo
  refine MemorySim.pure (A := [i]) (B := []) sim ?_
  simp only [MemRel.freeAll, MemRel.afterAll, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨free, im⟩

end GMIR
