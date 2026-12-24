import GMIR.ChoiceReorder

/-!
A changed region that reads a register of the old side only (Phase 2.9, C2).

The rule of a step `planned` has one value for each input, and a pair of registers relates that value to both programs. The value
flag of an operation tests the result of the operation, and the new function can have no such operation. So the old register has
no partner.

`ChoicesSim.ghost` gives it one. The proof writes the old value into a register of the new state that the new instructions of the
step do not mention, that no claim before or after the step mentions, and that `kill` already excludes from the claims about
equal names. The step then holds for the state with that write. The new program does not change, and the relation after the step
says nothing about the register.
-/

namespace GMIR
open RegionCore

/-- No claim of the relation is about the new register `(w, y)`. -/
def Rel.omits (D : Rel) (w y : Nat) : Bool :=
  D.kill.testBit y && D.pairs.all (fun p => !decide ((p.1, p.2.2) = (w, y))) &&
    D.newConst.all (fun c => !decide ((c.1, c.2.1) = (w, y))) && D.flips.all (fun f => !decide ((1, f.2) = (w, y)))

theorem Rel.omits_set {D : Rel} {w y : Nat} (h : D.omits w y = true) (so sn : Regs) (v : Value w) :
    D.Holds so (sn.set w y v) ↔ D.Holds so sn := by
  simp only [Rel.omits, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨kill, pairs⟩, consts⟩, flips⟩ := h
  have other : ∀ w' r, (w', r) ≠ (w, y) → (sn.set w y v) w' r = sn w' r := fun w' r ne =>
    Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ne (by rw [a, b])
  have free : ∀ w' i, D.kill.testBit i = false → (sn.set w y v) w' i = sn w' i := fun w' i k =>
    other w' i fun e => by
      have q : i = y := congrArg Prod.snd e
      rw [q, kill] at k; cases k
  constructor <;> intro g
  · exact ⟨fun w' i k => free w' i k ▸ g.free w' i k, fun w' a b m => other w' b (pairs _ m) ▸ g.pairs w' a b m, g.oldConst,
      fun w' i n m => other w' i (consts _ m) ▸ g.newConst w' i n m, fun a b m => other 1 b (flips _ m) ▸ g.flips a b m⟩
  · exact ⟨fun w' i k => (free w' i k).symm ▸ g.free w' i k, fun w' a b m => (other w' b (pairs _ m)).symm ▸ g.pairs w' a b m,
      g.oldConst, fun w' i n m => (other w' i (consts _ m)).symm ▸ g.newConst w' i n m,
      fun a b m => (other 1 b (flips _ m)).symm ▸ g.flips a b m⟩

/-- The instruction neither reads nor writes the register. -/
def ChoiceInst.avoids (d : Nat × Nat) (i : ChoiceInst) : Bool := i.ignores d && !decide (i.def = d)

/-- A register that the instructions do not mention keeps its value, and it changes no result. -/
theorem Runs.set_unused {w y : Nat} (v : Value w) : ∀ {B : List ChoiceInst} {s : Regs} {r : Option Regs},
    B.all (ChoiceInst.avoids (w, y)) = true → Runs B s r → Runs B (s.set w y v) (r.map fun t => t.set w y v)
  | [], _, _, _, .nil s => .nil _
  | i :: rest, s, _, ok, run => by
    simp only [List.all_cons, ChoiceInst.avoids, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
    obtain ⟨⟨reads, writes⟩, more⟩ := ok
    have same := ChoiceInst.ignores_set reads s v
    have comm : ∀ n, (s.set w y v).set i.def.1 i.def.2 (i.value s n) = (s.set i.def.1 i.def.2 (i.value s n)).set w y v := by
      intro n
      funext w' r'
      by_cases a : w' = i.def.1 ∧ r' = i.def.2
      · obtain ⟨rfl, rfl⟩ := a
        rw [Regs.set_same, Regs.set_other _ w y _ _ _ fun ⟨p, q⟩ => writes (Prod.ext p q), Regs.set_same]
      · by_cases b : w' = w ∧ r' = y
        · obtain ⟨rfl, rfl⟩ := b
          rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ a, Regs.set_same]
        · rw [Regs.set_other _ _ _ _ _ _ a, Regs.set_other _ _ _ _ _ _ b, Regs.set_other _ _ _ _ _ _ b,
            Regs.set_other _ _ _ _ _ _ a]
    cases run with
    | @trap _ _ _ n e =>
      refine .trap (n := n) ?_
      rw [ChoiceInst.run_eq] at e ⊢
      rw [(same n).2]
      cases st : i.stops s with
      | true => rfl
      | false => simp [st] at e
    | @cons _ _ _ t n _ e tail =>
      rw [ChoiceInst.run_eq] at e
      cases st : i.stops s with
      | true => simp [st] at e
      | false =>
        simp only [st, Bool.false_eq_true, ite_false, Option.some.injEq] at e
        subst e
        refine .cons (n := n) (t := (s.set i.def.1 i.def.2 (i.value s n)).set w y v) ?_
          (Runs.set_unused v (by simpa only [ChoiceInst.avoids] using more) tail)
        rw [ChoiceInst.run_eq, (same n).2, st, (same n).1, ← comm n]
        rfl

/-- The old register `a` can be an input of the step. `y` is a new register that nothing mentions. -/
theorem ChoicesSim.ghost {D D' : Rel} {A B : List ChoiceInst} (w a y : Nat)
    (ok : (D.omits w y && D'.omits w y && B.all (ChoiceInst.avoids (w, y))) = true)
    (h : ChoicesSim { D with pairs := (w, a, y) :: D.pairs } A B D') : ChoicesSim D A B D' := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨before, after⟩, unused⟩ := ok
  intro so sn hd rn run
  have g := (Rel.omits_set before so sn (so w a)).2 hd
  have start : Rel.Holds { D with pairs := (w, a, y) :: D.pairs } so (sn.set w y (so w a)) := by
    refine ⟨g.free, fun w' p q m => ?_, g.oldConst, g.newConst, g.flips⟩
    rcases List.mem_cons.1 m with e | m
    · cases e; rw [Regs.set_same]; exact .refl _
    · exact g.pairs w' p q m
  rcases h so _ start _ (run.set_unused (so w a) unused) with u | ⟨to, tn, ra, e, ht⟩
  · exact .inl u
  · cases rn with
    | none => cases e
    | some t =>
      cases e
      exact .inr ⟨to, t, ra, rfl, (Rel.omits_set after to t (so w a)).1 ht⟩

end GMIR
