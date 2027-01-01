import GMIR.ChoiceReorder
import GMIR.MemoryObjects
import GMIR.MemoryRefute

/-!
The effect of a poison byte in the memory at the entry. No claim of the tool uses this file. It shows why some pairs have no proof.

LangRef, Poison Values: a program can store poison (`store i32 %poison, ptr @g`), and a load of these bytes gives poison, also if the
load has fewer or more bytes (`%poison4 = load i16, ptr @g`, `%poison5 = load i64, ptr @g`, both "Returns a poison value"). A vector has
the layout of an array, so a poison byte makes only its own lane poison. So a new side that puts two old lanes into one scalar, or that
reads a byte that the old side does not read, can lose a value that the old side has. Then `Refines` is false, and no proof rule can
change this. `tests/RegionPoison.lean` has the two smallest pairs.

`gmir` does not report such a pair as `REFUTED`. A live-in register has a value at the entry (`EntryContract`), because the hardware
register always has bits. The same reason applies to the memory that the caller gives, and no claim states it. So the answer is `UNKNOWN`.

`MemoryProgram.refutes` cannot show the difference, because its entry state has no poison byte (`readsDefined`). Here the contract has no
frame object, whose bytes are not initialized, and each poison byte is in an observed space. So the caller stored each of them.

The old side can have arbitrary values. `Blur` has the registers that they can change, and it does not enumerate them. A difference is a
register or a byte that has a value in *each* execution of the old side, and poison in one execution of the new side. A register with a
`G_IMPLICIT_DEF` of the old side is never a difference, because poison is one of its readings.
-/

namespace GMIR
open RegionCore

def Value.isPoison {w : Nat} : Value w → Bool
  | .poison => true
  | .val _ => false

theorem Value.isPoison_of {w : Nat} {x : Value w} (h : x.isPoison = true) : x = .poison := by
  cases x with
  | poison => rfl
  | val _ => cases h

/-! ## All executions of the old side -/

/-- The registers that can be different in another execution. A register of `free` can have each value. A register of `wide` has a value,
and it is not poison. -/
structure Blur where
  free : List (Nat × Nat) := []
  wide : List (Nat × Nat) := []

def Blur.blurred (T : Blur) (w r : Nat) : Bool := T.free.contains (w, r) || T.wide.contains (w, r)

def Blur.forget (T : Blur) (p : Nat × Nat) : Blur := ⟨T.free.filter (· != p), T.wide.filter (· != p)⟩

/-- `x` is the execution that `Blur.inst` runs, and `y` is another one. -/
structure Blur.Under (T : Blur) (x y : World) : Prop where
  mem : y.mem = x.mem
  same : ∀ w r, T.blurred w r = false → y.regs w r = x.regs w r
  wide : ∀ p ∈ T.wide, y.regs p.1 p.2 ≠ .poison

theorem Blur.Under.refl (x : World) : Blur.Under {} x x := ⟨rfl, fun _ _ _ => rfl, fun _ m => nomatch m⟩

theorem Blur.blurred_forget {T : Blur} {p : Nat × Nat} {w r : Nat} (h : (T.forget p).blurred w r = false) (ne : (w, r) ≠ p) :
    T.blurred w r = false := by
  simp only [Blur.blurred, Blur.forget, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_filter,
    bne_iff_ne, ne_eq, not_and, Classical.not_not] at h ⊢
  exact ⟨fun m => ne (h.1 m), fun m => ne (h.2 m)⟩

/-- Both executions write the same value. -/
theorem Blur.Under.write {T : Blur} {x y : World} (h : T.Under x y) (w d : Nat) (v : Value w) :
    (T.forget (w, d)).Under ⟨x.regs.set w d v, x.mem⟩ ⟨y.regs.set w d v, y.mem⟩ := by
  refine ⟨h.mem, fun w' r k => ?_, fun p m => ?_⟩
  · by_cases e : (w', r) = (w, d)
    · cases e; show y.regs.set w d v w d = x.regs.set w d v w d; rw [Regs.set_same, Regs.set_same]
    · have ne : ¬ (w' = w ∧ r = d) := fun ⟨a, b⟩ => e (by rw [a, b])
      show y.regs.set w d v w' r = x.regs.set w d v w' r
      rw [Regs.set_other _ _ _ _ _ _ ne, Regs.set_other _ _ _ _ _ _ ne]
      exact h.same w' r (Blur.blurred_forget k e)
  · obtain ⟨m, ne⟩ := List.mem_filter.1 m
    have ne : ¬ (p.1 = w ∧ p.2 = d) := fun ⟨a, b⟩ => by simp [← a, ← b] at ne
    show y.regs.set w d v p.1 p.2 ≠ .poison
    rw [Regs.set_other _ _ _ _ _ _ ne]
    exact h.wide p m

/-- The other execution can write another value. -/
theorem Blur.Under.blur {T : Blur} {x y : World} (h : T.Under x y) (w d : Nat) (v u : Value w) :
    Blur.Under ⟨(w, d) :: (T.forget (w, d)).free, (T.forget (w, d)).wide⟩ ⟨x.regs.set w d v, x.mem⟩ ⟨y.regs.set w d u, y.mem⟩ := by
  refine ⟨h.mem, fun w' r k => ?_, fun p m => ?_⟩
  · have ne : (w', r) ≠ (w, d) := by
      intro e; simp [Blur.blurred, e] at k
    have k : (T.forget (w, d)).blurred w' r = false := by
      simp only [Blur.blurred, List.contains_cons, Bool.or_eq_false_iff] at k ⊢
      exact ⟨k.1.2, k.2⟩
    have ne' : ¬ (w' = w ∧ r = d) := fun ⟨a, b⟩ => ne (by rw [a, b])
    show y.regs.set w d u w' r = x.regs.set w d v w' r
    rw [Regs.set_other _ _ _ _ _ _ ne', Regs.set_other _ _ _ _ _ _ ne']
    exact h.same w' r (Blur.blurred_forget k ne)
  · obtain ⟨m, ne⟩ := List.mem_filter.1 m
    have ne : ¬ (p.1 = w ∧ p.2 = d) := fun ⟨a, b⟩ => by simp [← a, ← b] at ne
    show y.regs.set w d u p.1 p.2 ≠ .poison
    rw [Regs.set_other _ _ _ _ _ _ ne]
    exact h.wide p m

/-- The other execution can write another value, but not poison. -/
theorem Blur.Under.widen {T : Blur} {x y : World} (h : T.Under x y) (w d : Nat) (v u : Value w) (has : u ≠ .poison) :
    Blur.Under ⟨(T.forget (w, d)).free, (w, d) :: (T.forget (w, d)).wide⟩ ⟨x.regs.set w d v, x.mem⟩ ⟨y.regs.set w d u, y.mem⟩ := by
  have b := h.blur w d v u
  refine ⟨b.mem, fun w' r k => b.same w' r ?_, fun p m => ?_⟩
  · simp only [Blur.blurred, List.contains_cons, Bool.or_eq_false_iff] at k ⊢
    exact ⟨⟨k.2.1, k.1⟩, k.2.2⟩
  · rcases List.mem_cons.1 m with rfl | m
    · show y.regs.set w d u w d ≠ .poison
      rw [Regs.set_same]; exact has
    · exact b.wide p m

/-- One instruction. The value of a changed register has no meaning in the result. There is no result if the instruction can be undefined
behavior, or if it uses a changed register for another purpose than a copy. -/
def Blur.inst (T : Blur) (x : World) : MemoryInst → Option (World × Blur)
  | .pure (.det i) =>
    if i.e.monoOn (fun w r => !T.blurred w r) then (i.exec x.regs).map fun s => (⟨s, x.mem⟩, T.forget (i.w, i.dst))
    else match i.e with
      | .input r =>
        let U := T.forget (i.w, i.dst)
        some (⟨x.regs.set i.w i.dst .poison, x.mem⟩,
          if T.wide.contains (i.w, r) then ⟨U.free, (i.w, i.dst) :: U.wide⟩ else ⟨(i.w, i.dst) :: U.free, U.wide⟩)
      | _ => none
  | .pure (.pick w d) => some (⟨x.regs.set w d .poison, x.mem⟩, ⟨(w, d) :: (T.forget (w, d)).free, (T.forget (w, d)).wide⟩)
  | .pure (.anyext v w d s) =>
    if T.blurred v s then none
    else if (x.regs v s).isPoison then some (⟨x.regs.set w d .poison, x.mem⟩, T.forget (w, d))
    else some (⟨x.regs.set w d .poison, x.mem⟩, ⟨(T.forget (w, d)).free, (w, d) :: (T.forget (w, d)).wide⟩)
  | .access e =>
    match e.place, e.kind with
    | .space _, .load => if T.blurred e.aw e.addr then none else (e.run x).map (·, T.forget (e.w, e.reg))
    | .space _, .store => if T.blurred e.aw e.addr || T.blurred e.w e.reg then none else (e.run x).map (·, T)
    | _, _ => none
  | _ => none

theorem MemoryEffect.cell_space {e : MemoryEffect} {n : Nat} (place : e.place = .space n) {s t : Regs}
    (same : t e.aw e.addr = s e.aw e.addr) : e.cell t = e.cell s := by
  simp only [MemoryEffect.cell, same, place]

theorem Blur.inst_sound {T T' : Blur} {x y x' : World} {i : MemoryInst} (h : T.Under x y) (e : T.inst x i = some (x', T'))
    (n : Nat) : ∃ y', i.run y n = some y' ∧ T'.Under x' y' := by
  cases i with
  | access a =>
    obtain ⟨kind, place, aw, addr, size, align, w, reg, big, lanes, extend, order, guard, update, source, origin⟩ := a
    cases place with
    | frame k b => cases e
    | space m =>
      cases kind with
      | load =>
        simp only [Blur.inst] at e
        split at e
        · cases e
        rename_i known
        obtain ⟨u, run, eq⟩ := Option.map_eq_some_iff.1 e
        cases eq
        have c := MemoryEffect.cell_space (e := ⟨.load, .space m, aw, addr, size, align, w, reg, big, lanes, extend, order, guard,
          update, source, origin⟩) rfl (h.same aw addr (by simpa using known))
        simp only [MemoryEffect.run] at run
        simp only [MemoryInst.run, MemoryEffect.run, c, h.mem]
        split at run
        · cases run
        rename_i at' ec
        split at run
        · rename_i ok
          cases run
          have g := h.write w reg (x.mem.load (Place.space m).store at' size big w)
          simp only [ite_eq_left ok]
          rw [h.mem] at g
          exact ⟨_, rfl, g⟩
        · cases run
      | store =>
        simp only [Blur.inst] at e
        split at e
        · cases e
        rename_i known
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at known
        obtain ⟨u, run, eq⟩ := Option.map_eq_some_iff.1 e
        cases eq
        have c := MemoryEffect.cell_space (e := ⟨.store, .space m, aw, addr, size, align, w, reg, big, lanes, extend, order, guard,
          update, source, origin⟩) rfl (h.same aw addr known.1)
        have v := h.same w reg known.2
        simp only [MemoryEffect.run] at run
        simp only [MemoryInst.run, MemoryEffect.run, c, h.mem, v]
        split at run
        · cases run
        rename_i at' ec
        split at run
        · rename_i ok
          cases run
          simp only [ite_eq_left ok]
          exact ⟨_, rfl, rfl, h.same, h.wide⟩
        · cases run
      | _ => cases e
  | pure i =>
    cases i with
    | det i =>
      simp only [Blur.inst] at e
      split at e
      · rename_i known
        obtain ⟨s, run, eq⟩ := Option.map_eq_some_iff.1 e
        cases eq
        obtain ⟨val, trap⟩ := Expr.eval_traps_agree (s := y.regs) (t := x.regs)
          (fun w r o => h.same w r (by simpa using o)) i.e known
        simp only [Inst.exec] at run
        split at run
        · cases run
        · rename_i safe
          cases run
          refine ⟨⟨y.regs.set i.w i.dst (i.e.eval x.regs.env), y.mem⟩, ?_, h.write i.w i.dst _⟩
          simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, val, trap, safe]
          rfl
      · obtain ⟨w, d, c⟩ := i
        cases c with
        | input r =>
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨⟨y.regs.set w d (y.regs w r), y.mem⟩, rfl, ?_⟩
          split
          · rename_i has
            exact h.widen w d _ _ (h.wide (w, r) (by simpa using has))
          · exact h.blur w d _ _
        | _ => cases e
    | pick w d =>
      cases e
      exact ⟨_, rfl, h.blur w d _ _⟩
    | anyext v w d s =>
      simp only [Blur.inst] at e
      split at e
      · cases e
      rename_i known
      have same := h.same v s (by simpa using known)
      split at e
      · rename_i none
        cases e
        refine ⟨⟨y.regs.set w d .poison, y.mem⟩, ?_, h.write w d _⟩
        simp only [MemoryInst.run, ChoiceInst.run, same, Value.isPoison_of none]
        rfl
      · rename_i some
        cases e
        refine ⟨_, rfl, h.widen w d _ _ ?_⟩
        rw [same]
        cases c : x.regs v s with
        | poison => rw [c] at some; exact absurd rfl some
        | val b => intro z; cases z
    | _ => cases e

def Blur.code : List MemoryInst → World → Blur → Option (World × Blur)
  | [], x, T => some (x, T)
  | i :: A, x, T => match T.inst x i with
    | none => none
    | some (y, U) => Blur.code A y U

theorem Blur.code_sound : ∀ {A : List MemoryInst} {T T' : Blur} {x y x' : World} {r : Option World}, T.Under x y →
    Blur.code A x T = some (x', T') → MemoryRuns A y r → ∃ y', r = some y' ∧ T'.Under x' y'
  | [], _, _, _, y, _, _, h, e, run => by cases e; cases run; exact ⟨y, rfl, h⟩
  | i :: A, T, _, x, y, _, _, h, e, run => by
    rw [Blur.code] at e
    split at e
    · cases e
    rename_i z U es
    cases run with
    | @trap _ _ _ n t =>
      obtain ⟨_, t', _⟩ := Blur.inst_sound h es n
      rw [t] at t'; cases t'
    | @cons _ _ _ u n _ t rest =>
      obtain ⟨u', t', g⟩ := Blur.inst_sound h es n
      rw [t] at t'; cases t'
      exact Blur.code_sound g e rest

/-! ## The entry state -/

/-- The bytes (store, address) that the caller stored as poison. -/
structure PoisonWitness where
  state : MemoryWitness
  holes : List (Nat × Nat)

def MemoryState.spoil (m : MemoryState) (holes : List (Nat × Nat)) : MemoryState :=
  { m with bytes := fun st a => if st < 16 ∧ holes.contains (st, a) = true then .poison else m.bytes st a }

def PoisonWitness.entry (w : PoisonWitness) (C : MemoryContract) : Regs × MemoryState :=
  (entryRegs w.state.regs, (entryMemory C w.state.rows w.state.cells).spoil w.holes)

theorem PoisonWitness.entry_admitted (w : PoisonWitness) (C : MemoryContract) : C.Entry (w.entry C).2 := by
  have h := entryMemory_entry C w.state.rows w.state.cells
  refine ⟨h.live, fun k f e a => ?_, h.constant⟩
  have c : ¬ 16 + k < 16 := by omega
  simp only [PoisonWitness.entry, MemoryState.spoil, c, false_and, ite_false]
  exact h.fresh k f e a

/-! ## The kernel test -/

/-- The register `p` has a value in each execution of the old side. -/
def Blur.surely (T : Blur) (x : World) (p : Nat × Nat) : Bool :=
  T.wide.contains p || !T.free.contains p && !(x.regs p.1 p.2).isPoison

theorem Blur.surely_sound {T : Blur} {x y : World} (h : T.Under x y) {p : Nat × Nat} (s : T.surely x p = true) :
    y.regs p.1 p.2 ≠ .poison := by
  cases wide : T.wide.contains p with
  | true => exact h.wide p (by simpa using wide)
  | false =>
    simp only [Blur.surely, wide, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at s
    rw [h.same p.1 p.2 (by simp only [Blur.blurred, s.1, wide, Bool.or_self])]
    intro z
    rw [z] at s
    cases s.2

/-- `old` has a value in each execution where `new` has poison in one: in a register of the result, or in a byte of `probes`. Or `old`
returns in each execution, and one execution of `new` is undefined behavior, for example a load of a byte without permission. -/
def MemoryProgram.loses (C : MemoryContract) (old new : MemoryProgram) (w : PoisonWitness) : Bool :=
  C.frames.isEmpty && w.holes.all (fun h => decide (h.1 < 16) && C.observes h.1) &&
  match old.blocks, new.blocks with
  | [⟨A, .ret s os⟩], [⟨B, .ret t ot⟩] =>
    let start : World := ⟨(w.entry C).1, (w.entry C).2⟩
    match Blur.code A start {}, memoryRun B (w.state.coins.headD []) start with
    | some (x, T), some y => s == t && os == ot &&
      (os.any (fun p => T.surely x p && (y.regs p.1 p.2).isPoison) ||
        w.state.probes.any fun p => C.observes p.1 && !(x.mem.bytes p.1 p.2).isPoison && (y.mem.bytes p.1 p.2).isPoison)
    | some _, none => true
    | none, _ => false
  | _, _ => false

theorem SeenAll.at {x y : Regs} : ∀ {os : List (Nat × Nat)}, SeenAll (os.map fun (w, r) => ⟨w, r, x w r⟩)
    (os.map fun (w, r) => ⟨w, r, y w r⟩) → ∀ p ∈ os, GMIR.Refines (x p.1 p.2) (y p.1 p.2)
  | [], _, _, m => nomatch m
  | q :: os, h, p, m => by
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨_, _, v⟩ := h.1
      exact v
    · exact SeenAll.at h.2 p m

theorem Refines.not_lost {w : Nat} {x y : Value w} (h : GMIR.Refines x y) (has : x ≠ .poison) : y ≠ .poison := by
  cases x with
  | poison => exact absurd rfl has
  | val a => cases y with
    | poison => cases h
    | val b => intro z; cases z

/-- **A lost value.** The entry state has poison bytes that the caller stored. -/
theorem MemoryProgram.not_refinesOn_of_loses {C : MemoryContract} {old new : MemoryProgram} {w : PoisonWitness}
    {A : Regs → Prop} (legal : A (entryRegs w.state.regs)) (h : MemoryProgram.loses C old new w = true) :
    ¬ old.RefinesOn C new A := by
  intro r
  have both := r (w.entry C) ⟨legal, w.entry_admitted C⟩
  obtain ⟨bo, ho, ko⟩ := old
  obtain ⟨bn, hn, kn⟩ := new
  simp only [MemoryProgram.loses, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i P s os Q t ot
    split at h
    · rename_i x T y ex ey
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at h
      obtain ⟨⟨_, rfl⟩, lost⟩ := h
      have run := memoryRuns_run Q (w.state.coins.headD []) ⟨(w.entry C).1, (w.entry C).2⟩
      rw [ey] at run
      obtain ⟨b, hb, al⟩ := both.2 _ ((oneBlock_memory (w.entry C) _).2 ⟨_, run, rfl⟩)
      obtain ⟨m, runs, rfl⟩ := (oneBlock_memory (w.entry C) _).1 hb
      obtain ⟨z, rfl, under⟩ := Blur.code_sound (Blur.Under.refl _) ex runs
      obtain ⟨_, ⟨_, seen⟩, bytes⟩ := al
      rcases lost with ⟨p, m, sure, gone⟩ | ⟨p, _, ⟨seenByte, has⟩, gone⟩
      · exact Refines.not_lost (SeenAll.at seen p m) (Blur.surely_sound under sure) (Value.isPoison_of gone)
      · refine Refines.not_lost (bytes p.1 p.2 seenByte) ?_ (Value.isPoison_of gone)
        show z.mem.bytes p.1 p.2 ≠ .poison
        rw [under.mem]
        intro c
        rw [c] at has
        cases has
    · rename_i x T ex ey
      have run := memoryRuns_run Q (w.state.coins.headD []) ⟨(w.entry C).1, (w.entry C).2⟩
      rw [ey] at run
      obtain ⟨b, hb, al⟩ := both.2 _ ((oneBlock_memory (w.entry C) _).2 ⟨_, run, rfl⟩)
      obtain ⟨m, runs, rfl⟩ := (oneBlock_memory (w.entry C) _).1 hb
      obtain ⟨z, rfl, _⟩ := Blur.code_sound (Blur.Under.refl _) ex runs
      exact al
    · cases h
  · cases h

end GMIR
