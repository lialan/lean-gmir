import GMIR.ChoiceReorder
import GMIR.MemoryObjects

/-!
An extension as an arbitrary value of its own (G_ANYEXT on the old side).

`dividedOK` can select the value of each old `G_IMPLICIT_DEF` (GMIR/MemoryPicks.lean). Of the old extensions it can select only one, the
last instruction. `opened` writes each extension as the low bits of its operand and the high bits of a new arbitrary register. Each
execution of the opened program is an execution of the program, with the same choice numbers. So a proof about the opened program is a
proof about the program. The high bits of one extension stay one value for all uses of its result.

The arbitrary registers have numbers from `T`, and the program has only registers below `T`.
-/

namespace GMIR
open RegionCore

/-- The value of `G_ANYEXT` from the operand `a` and the arbitrary register `t`. -/
def openHigh (v w d a t : Nat) : List MemoryInst :=
  [.pure (.pick w t), .pure (.det ⟨w, d, .bin .or (.resize false (.input (n := v) a))
    (.bin .and (.input t) (.lit (~~~((BitVec.allOnes v).setWidth w))))⟩)]

def openedExt (T : Nat) : List MemoryInst → List MemoryInst
  | [] => []
  | i :: A => (match i with
    | .pure (.anyext v w d a) => openHigh v w d a (T + A.length)
    | i => [i]) ++ openedExt T A

/-- All registers of the instruction are below `T`. -/
def MemoryInst.below (T : Nat) : MemoryInst → Bool
  | .pure (.det i) => i.e.monoOn (fun _ r => decide (r < T)) && decide (i.dst < T)
  | .pure (.pick _ d) => decide (d < T)
  | .pure (.anyext _ _ d a) => decide (d < T) && decide (a < T)
  | .access e => match e.place with
    | .space _ => decide (e.addr < T) && decide (e.reg < T)
    | .frame _ _ => false
  | _ => false

/-- `y` is the world of the opened program. -/
structure Opened (T : Nat) (x y : World) : Prop where
  mem : y.mem = x.mem
  same : ∀ w r, r < T → y.regs w r = x.regs w r

theorem Opened.write {T : Nat} {x y : World} (h : Opened T x y) (w d : Nat) (v : Value w) :
    Opened T ⟨x.regs.set w d v, x.mem⟩ ⟨y.regs.set w d v, y.mem⟩ := by
  refine ⟨h.mem, fun w' r lt => ?_⟩
  by_cases e : w = w' ∧ d = r
  · obtain ⟨rfl, rfl⟩ := e
    show y.regs.set w d v w d = x.regs.set w d v w d
    rw [Regs.set_same, Regs.set_same]
  · show y.regs.set w d v w' r = x.regs.set w d v w' r
    have e : ¬ (w' = w ∧ r = d) := fun ⟨a, b⟩ => e ⟨a.symm, b.symm⟩
    rw [Regs.set_other _ _ _ _ _ _ e, Regs.set_other _ _ _ _ _ _ e]
    exact h.same w' r lt

theorem Opened.hidden {T : Nat} {x y : World} (h : Opened T x y) (w : Nat) {t : Nat} (v : Value w) (le : T ≤ t) :
    Opened T x ⟨y.regs.set w t v, y.mem⟩ := by
  refine ⟨h.mem, fun w' r lt => ?_⟩
  show y.regs.set w t v w' r = x.regs w' r
  rw [Regs.set_other _ _ _ _ _ _ fun ⟨_, b⟩ => by omega]
  exact h.same w' r lt

/-- Both worlds run one instruction. -/
theorem MemoryInst.run_opened {T : Nat} {i : MemoryInst} (ok : i.below T = true) {x y : World} (h : Opened T x y) (n : Nat) :
    (i.run y n = none ∧ i.run x n = none) ∨ ∃ x' y', i.run y n = some y' ∧ i.run x n = some x' ∧ Opened T x' y' := by
  cases i with
  | access e =>
    obtain ⟨kind, place, aw, addr, size, align, w, reg, big, lanes, extend, order, guard, update, source, origin⟩ := e
    cases place with
    | frame k b => cases ok
    | space m =>
      simp only [MemoryInst.below, Bool.and_eq_true, decide_eq_true_eq] at ok
      have ra := h.same aw addr ok.1
      have rv := h.same w reg ok.2
      simp only [MemoryInst.run, MemoryEffect.run, MemoryEffect.cell, h.mem, ra, rv]
      split
      · exact .inl ⟨rfl, rfl⟩
      · split
        · cases kind with
          | load =>
            have g := h.write w reg (x.mem.load (Place.space m).store ‹Nat› size big w)
            rw [h.mem] at g
            exact .inr ⟨_, _, rfl, rfl, g⟩
          | store => exact .inr ⟨_, _, rfl, rfl, rfl, h.same⟩
          | _ => exact .inl ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
  | pure i =>
    cases i with
    | det i =>
      simp only [MemoryInst.below, Bool.and_eq_true] at ok
      obtain ⟨val, trap⟩ := Expr.eval_traps_agree (s := y.regs) (t := x.regs)
        (fun w r o => h.same w r (by simpa using o)) i.e ok.1
      simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, val, trap]
      split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, rfl, rfl, h.write i.w i.dst _⟩
    | pick w d => exact .inr ⟨_, _, rfl, rfl, h.write w d _⟩
    | anyext v w d a =>
      simp only [MemoryInst.below, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [MemoryInst.run, ChoiceInst.run, h.same v a ok.2]
      exact .inr ⟨_, _, rfl, rfl, h.write w d _⟩
    | _ => cases ok

theorem openHigh_value {v w : Nat} (x : Value v) (c : BitVec w) :
    Op.or.eval (resizeVal false x) (Op.and.eval (.val c) (.val (~~~((BitVec.allOnes v).setWidth w)))) = anyext x c := by
  cases x <;> rfl

/-- The results of the two programs: both are undefined, or the worlds agree. -/
def OpenedEnd (T : Nat) : Option World → Option World → Prop
  | none, none => True
  | some x, some y => Opened T x y
  | _, _ => False

/-- Each execution of the opened program is one of the program. -/
theorem openedExt_runs {T : Nat} : ∀ {A : List MemoryInst} {x y : World} {r : Option World}, A.all (MemoryInst.below T) = true →
    Opened T x y → MemoryRuns (openedExt T A) y r → ∃ q, MemoryRuns A x q ∧ OpenedEnd T q r
  | [], x, _, _, _, h, run => by
    cases run
    exact ⟨some x, .nil x, h⟩
  | i :: A, x, y, r, ok, h, run => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have plain : MemoryRuns (i :: openedExt T A) y r → ∃ q, MemoryRuns (i :: A) x q ∧ OpenedEnd T q r := by
      intro run
      cases run with
      | @trap _ _ _ n e =>
        rcases MemoryInst.run_opened ok.1 h n with ⟨_, e'⟩ | ⟨_, _, s, _⟩
        · exact ⟨none, .trap e', trivial⟩
        · rw [e] at s; cases s
      | @cons _ _ _ z n _ e rest =>
        rcases MemoryInst.run_opened ok.1 h n with ⟨s, _⟩ | ⟨x', y', s, e', h'⟩
        · rw [e] at s; cases s
        · rw [e] at s; cases s
          obtain ⟨q, runs, fin⟩ := openedExt_runs ok.2 h' rest
          exact ⟨q, .cons e' runs, fin⟩
    by_cases ext : ∃ v w d a, i = .pure (.anyext v w d a)
    · obtain ⟨v, w, d, a, rfl⟩ := ext
      rw [openedExt] at run
      have below := ok.1
      simp only [MemoryInst.below, Bool.and_eq_true, decide_eq_true_eq] at below
      simp only [openHigh, List.cons_append, List.nil_append] at run
      cases run with
      | trap e => cases e
      | @cons _ _ _ z n _ e rest =>
        cases e
        have h₁ := h.hidden w (.val (BitVec.ofNat w n)) (Nat.le_add_right T A.length)
        have read := h₁.same v a below.2
        have value : (Expr.bin Op.or (.resize false (.input (n := v) a)) (.bin Op.and (.input (T + A.length))
            (.lit (~~~((BitVec.allOnes v).setWidth w)))) : Expr w).eval
              (y.regs.set w (T + A.length) (.val (BitVec.ofNat w n))).env = anyext (x.regs v a) (BitVec.ofNat w n) := by
          rw [← openHigh_value, ← read]
          show Op.or.eval (resizeVal false _) (Op.and.eval (y.regs.set w (T + A.length) _ w (T + A.length)) _) = _
          rw [Regs.set_same]
          rfl
        cases rest with
        | @trap _ _ _ m e =>
          simp only [MemoryInst.run, ChoiceInst.run, Inst.exec] at e
          cases e
        | @cons _ _ _ z' m _ e rest =>
          simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, value] at e
          cases e
          obtain ⟨q, runs, fin⟩ := openedExt_runs ok.2 (h₁.write w d (anyext (x.regs v a) (BitVec.ofNat w n))) rest
          exact ⟨q, .cons (n := n) rfl runs, fin⟩
    · refine plain ?_
      rw [openedExt] at run
      · exact run
      · exact fun v w d a e => ext ⟨v, w, d, a, e⟩

/-- **Opened extensions.** The old program can take the high bits of each extension from an arbitrary register. -/
theorem MemoryProgram.refines_of_opened {C : MemoryContract} {A : List MemoryInst} {tag : String} {obs : List (Nat × Nat)}
    {new : MemoryProgram} (T : Nat)
    {ha : closedTerms ([(⟨A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {ka : memoryBlocksOK [(⟨A, .ret tag obs⟩ : MemoryBlock)] = true}
    {hb : closedTerms ([(⟨openedExt T A, .ret tag obs⟩ : MemoryBlock)].map MemoryBlock.term) = true}
    {kb : memoryBlocksOK [(⟨openedExt T A, .ret tag obs⟩ : MemoryBlock)] = true}
    (ok : (A.all (MemoryInst.below T) && obs.all fun p => decide (p.2 < T)) = true)
    (h : (⟨[⟨openedExt T A, .ret tag obs⟩], hb, kb⟩ : MemoryProgram).Refines C new) :
    (⟨[⟨A, .ret tag obs⟩], ha, ka⟩ : MemoryProgram).Refines C new := by
  simp only [Bool.and_eq_true] at ok
  refine MemoryProgram.Refines.trans (b := ⟨[⟨openedExt T A, .ret tag obs⟩], hb, kb⟩) (fun z _ => ?_) h
  refine ⟨NMachine.nonempty _, fun t ht => ?_⟩
  obtain ⟨r, run, rfl⟩ := (oneBlock_memory z t).1 ht
  obtain ⟨q, runs, fin⟩ := openedExt_runs (x := ⟨z.1, z.2⟩) ok.1 ⟨rfl, fun _ _ _ => rfl⟩ run
  refine ⟨_, (oneBlock_memory z _).2 ⟨_, runs, rfl⟩, ?_⟩
  have same : resultOf tag obs q = resultOf tag obs r := by
    cases q <;> cases r <;> simp only [OpenedEnd] at fin
    · rfl
    · simp only [resultOf, fin.mem]
      congr 3
      refine List.map_congr_left fun p m => ?_
      rw [fin.same _ _ (by simpa using List.all_eq_true.1 ok.2 p m)]
  rw [same]
  exact Outcome.Allows.refl (MemoryObsRefines.refl C) _

end GMIR
