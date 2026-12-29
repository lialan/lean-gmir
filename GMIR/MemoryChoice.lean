import GMIR.MemoryResize
import GMIR.MemoryVector

/-!
Values that the old side leaves free (Phase 2.8, deferred findings of stage D).

| Rule | Old | New | Use |
|---|---|---|---|
| `MemorySim.dead` | nothing | nothing | an old register that is poison stands for each new register |
| `MemorySim.fadeBytes` | nothing | nothing | the bytes of a poison value are no difference of the memories |
| `MemorySim.fill` | an extension without a rule | nothing | the old side selects its high bits, for example 0 |

`MemRel.dead` finds a poison value through the operations and the memory: a shift by the width or more, an operation on
constants that gives poison (for example an addition with `nuw` that overflows), an operation on a poison operand, and a load
of a byte of a poison value.
-/

namespace GMIR
open RegionCore

/-! ## Poison -/

/-- One of the operands in `look` makes the result poison. -/
def Expr.dead (look : Nat → Nat → Bool) : {w : Nat} → Expr w → Bool
  | w, .input i => look w i
  | _, .bin _ a b => a.dead look || b.dead look
  | _, .shl a b => a.dead look || b.dead look
  | _, .lshr a b => a.dead look || b.dead look
  | _, .ashr a b => a.dead look || b.dead look
  | _, .cmp _ a b => a.dead look || b.dead look
  | _, .sextInReg _ a => a.dead look
  | _, .resize _ a => a.dead look
  | _, .select c _ _ => c.dead look
  | _, _ => false

theorem Op.eval_dead {w : Nat} (op : Op) (x y : Value w) (h : x = .poison ∨ y = .poison) : op.eval x y = .poison := by
  rcases h with rfl | rfl
  · cases op <;> rfl
  · cases op <;> cases x <;> rfl

theorem shift_dead {w v : Nat} (f : BitVec w → Nat → BitVec w) (x : Value w) (y : Value v) (h : x = .poison ∨ y = .poison) :
    shift f x y = .poison := by
  rcases h with rfl | rfl
  · rfl
  · cases x <;> rfl

theorem Expr.dead_sound {look : Nat → Nat → Bool} {s : Regs} (h : ∀ w q, look w q = true → s w q = .poison) :
    {w : Nat} → (e : Expr w) → e.dead look = true → e.eval s.env = .poison
  | _, .input i, k => h _ i (by simpa [Expr.dead] using k)
  | _, .bin op x y, k => by
    simp only [Expr.dead, Bool.or_eq_true] at k
    exact Op.eval_dead op _ _ (k.imp (Expr.dead_sound h x) (Expr.dead_sound h y))
  | _, .shl x y, k => by
    simp only [Expr.dead, Bool.or_eq_true] at k
    exact shift_dead _ _ _ (k.imp (Expr.dead_sound h x) (Expr.dead_sound h y))
  | _, .lshr x y, k => by
    simp only [Expr.dead, Bool.or_eq_true] at k
    exact shift_dead _ _ _ (k.imp (Expr.dead_sound h x) (Expr.dead_sound h y))
  | _, .ashr x y, k => by
    simp only [Expr.dead, Bool.or_eq_true] at k
    exact shift_dead _ _ _ (k.imp (Expr.dead_sound h x) (Expr.dead_sound h y))
  | _, .cmp p x y, k => by
    simp only [Expr.dead, Bool.or_eq_true] at k
    show compareVal p (x.eval s.env) (y.eval s.env) = .poison
    rcases k with k | k
    · rw [Expr.dead_sound h x k]; rfl
    · rw [Expr.dead_sound h y k]; cases x.eval s.env <;> rfl
  | _, .sextInReg n x, k => by
    simp only [Expr.dead] at k
    show resizeVal true (resizeVal (w := n) false (x.eval s.env)) = .poison
    rw [Expr.dead_sound h x k]; rfl
  | _, .resize signed x, k => by
    simp only [Expr.dead] at k
    show resizeVal signed (x.eval s.env) = .poison
    rw [Expr.dead_sound h x k]; rfl
  | _, .select c x y, k => by
    simp only [Expr.dead] at k
    show choose (c.eval s.env) (x.eval s.env) (y.eval s.env) = .poison
    rw [Expr.dead_sound h c k]; rfl
  | _, .lit _, k | _, .requireBit _ _, k | _, .within _ _ _ _, k | _, .mulLow _ _ _ _ _, k | _, .maskedField _ _ _ _ _, k
  | _, .frexpMant .., k | _, .frexpExp .., k | _, .ldexp .., k
  | _, .classMask _ _ _, k | _, .fraction _ _, k | _, .exponent _ _, k | _, .scaledNibble _ _, k | _, .orc _, k
  | _, .division _ _ _ _ _, k | _, .rotateBy _ _ _, k | _, .shlSat _ _ _, k | _, .cmp3 _ _ _, k | _, .fpSign _ _, k
  | _, .copySign _ _, k | _, .fpClass _ _, k | _, .fcmp _ _ _, k | _, .fpResize _, k | _, .fromFPSat _ _, k
  | _, .fromFP _ _, k | _, .toFP _ _, k | _, .abs _, k | _, .truncSat _ _, k | _, .bfx _ _ _ _, k | _, .extract _ _, k
  | _, .insert _ _ _, k | _, .part _ _, k | _, .field _ _ _ _ _, k | _, .fix _ _ _ _ _ _ _, k | _, .fixRuns _ _ _ _ _ _, k
  | _, .merge _, k | _, .count _ _, k | _, .reverse _ _, k | _, .truth _, k | _, .funnelShift _ _ _ _, k
  | _, .carryLow _ _ _ _, k | _, .carryOut _ _ _ _, k | _, .wrapped _ _ _, k | _, .overflow _ _ _, k => by
    simp [Expr.dead] at k

/-- A shift by a known number that is the width or more. -/
def Expr.over (fs : List RegFact) : {w : Nat} → Expr w → Bool
  | w, .shl (m := v) _ (.input k) | w, .lshr (m := v) _ (.input k) | w, .ashr (m := v) _ (.input k) =>
    match resolve fs v k with
    | (none, c) => decide (w ≤ c % 2 ^ v)
    | _ => false
  | _, _ => false

theorem shift_over {w v : Nat} (f : BitVec w → Nat → BitVec w) (x : Value w) {c : Nat} (h : w ≤ c % 2 ^ v) :
    shift f x (constVal v c) = .poison := by
  cases x with
  | poison => rfl
  | val a =>
    have no : ¬ c % 2 ^ v < w := by omega
    simp [shift, constVal, no]

theorem Expr.over_sound {fs : List RegFact} {s : Regs} (hf : ∀ f ∈ fs, f.Holds s) {w : Nat} (e : Expr w) (h : e.over fs = true) :
    e.eval s.env = .poison := by
  have value : ∀ {v k c : Nat}, resolve fs v k = (none, c) → s v k = constVal v c := fun {v k c} r => by
    rw [resolve_spec hf v k, r]; rfl
  unfold Expr.over at h
  split at h
  all_goals first
    | (split at h
       · rename_i r
         simp only [decide_eq_true_eq] at h
         simp only [Expr.eval, Regs.env, value r]
         exact shift_over _ _ h
       · cases h)
    | cases h

/-- The instruction reads constants only, and its result is poison. -/
def Inst.broken (fs : List RegFact) (i : Inst) : Bool :=
  i.e.monoOn (fun w q => (resolve fs w q).1 == none) && match i.e.eval (constants fs) with
    | .poison => true
    | .val _ => false

theorem Inst.broken_sound {fs : List RegFact} {i : Inst} (h : i.broken fs = true) {s : Regs} (hf : ∀ f ∈ fs, f.Holds s) :
    i.e.eval s.env = .poison := by
  simp only [Inst.broken, Bool.and_eq_true] at h
  obtain ⟨mono, h⟩ := h
  have env : EnvRefines (fun w q => (resolve fs w q).1 == none) s.env (constants fs) := by
    intro w q k
    show Refines (s w q) (match resolve fs w q with | (none, k) => constVal w k | _ => .poison)
    have v := resolve_spec hf w q
    split
    · rename_i k e
      rw [v, e]
      exact .refl _
    · rename_i no
      cases e : resolve fs w q with
      | mk r c =>
        have k : (resolve fs w q).1 = none := beq_iff_eq.1 k
        rw [e] at k
        exact absurd (by rw [e, show r = none from k]) (no c)
  have m := Expr.eval_mono env i.e mono
  split at h
  · rename_i e
    rw [e] at m
    cases x : i.e.eval s.env with
    | poison => rfl
    | val v => rw [x] at m; exact absurd m.eq_of_val (by simp)
  · cases h

/-- The old register is poison, by at most `n` steps through old instructions that still stand and old loads. -/
def MemRel.dead (J : MemRel) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, w, q =>
    (match resolve J.facts w q with
      | (some p, _) => p != q && J.dead n w p
      | _ => false) ||
    (J.defs.any fun i => i.def == (w, q) && (i.e.over J.facts || i.broken J.facts || i.e.dead (J.dead n))) ||
    J.held.any fun h => h.w == w && h.v == q && J.ready h.span 1 && (List.range h.span.size).any fun i =>
      match J.partAt h.span i with
      | some (v, r, _) => J.dead n v r
      | none => false

theorem MemoryState.load_dead {m : MemoryState} {st a n w i : Nat} {big : Bool} (hi : i < n) (h : m.bytes st (a + i) = .poison) :
    m.load st a n big w = .poison := by
  unfold MemoryState.load
  rw [joinBytes_none (List.mem_map.2 ⟨slot big n i, List.mem_range.2 (slot_lt hi), by rw [slot_slot hi]; exact h⟩)]

theorem MemRel.dead_sound {J : MemRel} {so : Regs} {mo mn : MemoryState} (hj : J.Holds so mo mn) :
    ∀ n w q, J.dead n w q = true → so w q = .poison
  | 0, _, _, h => by cases h
  | n+1, w, q, h => by
    have ih := MemRel.dead_sound hj n
    simp only [MemRel.dead, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨i, mi, d, h⟩) | ⟨x, mx, ⟨⟨rfl, rfl⟩, rd⟩, i, hi, h⟩
    · split at h
      · rename_i p k e
        simp only [Bool.and_eq_true] at h
        rw [resolve_spec hj.facts w q, e]
        show plus (so w p) k = _
        rw [ih _ _ h.2]; rfl
      · cases h
    · have st := hj.defs i mi
      unfold Inst.Stands at st
      obtain ⟨iw, dst, ex⟩ := i
      simp only [Inst.def, Prod.mk.injEq] at d
      obtain ⟨rfl, rfl⟩ := d
      refine st.trans ?_
      rcases h with (h | h) | h
      · exact Expr.over_sound hj.facts ex h
      · exact Inst.broken_sound h hj.facts
      · exact Expr.dead_sound ih ex h
    · split at h
      · rename_i v r k e
        have hi := List.mem_range.1 hi
        obtain ⟨b, _⟩ := partAt_sound hj (hj.ready rd).1 hi e
        rw [ih _ _ h] at b
        rw [← (hj.held x mx).1]
        exact MemoryState.load_dead hi b
      · cases h

/-- **No instruction runs.** A poison register of the old side stands for each new register. -/
theorem MemorySim.dead {D D' : Rel} {J J' : MemRel} (n : Nat) (outs : List (Nat × Nat × Nat))
    (ok : ((outs.all fun o => J.dead n o.1 o.2.1) && frameOK D [] [] outs [] [] D' && J.implies J') = true) :
    MemorySim D J [] [] D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨poison, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  rintro w a b mem
  show GMIR.Refines (so w a) (sn w b)
  rw [MemRel.dead_sound hj n _ _ (poison _ mem)]; exact True.intro

/-- **No instruction runs.** Each old byte of a dirty range is a byte of a poison value, so each new byte refines it. -/
theorem MemorySim.fadeBytes {D : Rel} {J J' : MemRel} (n : Nat) (l : Span)
    (ok : (J.whole l && ((List.range l.size).all fun i => match J.partAt l i with
        | some (v, r, _) => J.dead n v r
        | none => false) &&
      ({ J with dirty := J.dirty.filter fun x => x != l }).implies J') = true) : MemorySim D J [] [] D J' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨whole, parts⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  have fits := J.whole_sound hj whole
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, hd, MemRel.Holds.weaken ?_ im⟩
  refine ⟨hj.access, hj.facts, hj.held, fun st a no clean => ?_, hj.done, hj.defs, hj.bits, hj.parts, hj.aparts⟩
  by_cases at' : l.Has so st a
  · obtain ⟨rfl, lo, up⟩ := at'
    have p := parts (a - l.at so) (List.mem_range.2 (by omega))
    split at p
    · rename_i v r k e
      obtain ⟨b, _⟩ := partAt_sound hj fits (by omega) e
      rw [show l.at so + (a - l.at so) = a by omega, MemRel.dead_sound hj n _ _ p] at b
      rw [b]
      exact True.intro
    · cases p
  · exact hj.bytes st a no fun d m has => by
      by_cases e : d = l
      · exact at' (e ▸ has)
      · exact clean d (List.mem_filter.2 ⟨m, by simpa using e⟩) has

/-! ## The high bits that no rule fixes -/

/-- The bits of an extension of a value with the fact `f`, if the old side selects `high` for the others. -/
def Fact.filled (f : Fact) (v w : Nat) (high : Bit) : Fact := .make f.root w fun i => if i < v then f.bit i else high

/-- A bit that the old side can select: a constant, or the sign of the operand. -/
def Bit.free (high : Bit) (f : Fact) (v : Nat) : Bool :=
  match high with
  | .zero | .one => true
  | .src _ => high == f.bit (v - 1) && decide (0 < v)
  | .any => false

/-- The relation after the choice. -/
def MemRel.filled (J : MemRel) (v w d a : Nat) (high : Bit) : MemRel :=
  let J' := J.forget (w, d)
  { J' with bits := (if (rowFact J.bits v a).root = some (w, d) then [] else [⟨w, d, (rowFact J.bits v a).filled v w high⟩]) ++ J'.bits }

theorem Fact.Of.filled {f : Fact} {s : Regs} {v w : Nat} {x : Value v} (h : f.Of s x) {high : Bit}
    (ok : high.free f v = true) : ∃ n, (f.filled v w high).Of s (GMIR.anyext x (BitVec.ofNat w n)) := by
  have src : (f.filled v w high).source s = f.source s := rfl
  unfold Fact.Of at h ⊢
  rw [src]
  cases e : f.source s with
  | none => rw [e] at h; subst h; exact ⟨0, rfl⟩
  | some g =>
    rw [e] at h
    obtain ⟨b, rfl, hb⟩ := h
    -- One value for all high bits.
    have pick : ∃ t : Bool, high.Is t g := by
      cases high with
      | zero => exact ⟨false, rfl⟩
      | one => exact ⟨true, rfl⟩
      | src j => exact ⟨g j, rfl⟩
      | any => cases ok
    obtain ⟨t, ht⟩ := pick
    let c : BitVec w := if t then BitVec.allOnes w else 0
    refine ⟨c.toNat, _, rfl, fun i hi => ?_⟩
    rw [Fact.filled, Fact.bit_make hi]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have value : (b.setWidth w ||| (c &&& ~~~((BitVec.allOnes v).setWidth w))).getLsbD i =
        if i < v then b.getLsbD i else t := by
      by_cases k : i < v
      · simp [k, hi]
      · have no : b.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
        cases t <;> simp [c, k, hi, no]
    rw [value]
    split
    · rename_i k; exact hb i k
    · exact ht

/-- **The old side selects the high bits of an extension.** No new register is related to the result. -/
theorem MemorySim.fill {D D' : Rel} {J J' : MemRel} {v w d a : Nat} (high : Bit)
    (ok : (high.free (rowFact J.bits v a) v && frameOK D [(w, d)] [] [] [] [] D' && J.free (w, d) &&
      (J.filled v w d a high).implies J') = true) : MemorySim D J [.pure (.anyext v w d a)] [] D' J' := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨good, fo⟩, free⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  obtain ⟨n, fact⟩ := (rowFact_spec hj.bits v a).filled (w := w) good
  have step : (ChoiceInst.anyext v w d a).run so n = some (so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n))) := rfl
  refine .inr ⟨⟨so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n)), mo⟩, _,
    MemoryRuns.one (i := .pure (.anyext v w d a)) (n := n) (by simp only [MemoryInst.run, step]; rfl), rfl,
    hd.frame fo (Regs.keep_one so w d _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp), MemRel.Holds.weaken ?_ im⟩
  have keep : ∀ w' r, (w', r) ≠ (w, d) → (so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n))) w' r = so w' r :=
    fun w' r no => ChoiceInst.run_keep step no
  have base := hj.forget keep free
  refine ⟨base.access, base.facts, base.held, base.bytes, base.done, base.defs, fun r m => ?_, base.parts, base.aparts⟩
  rcases List.mem_append.1 m with m | m
  · split at m
    · cases m
    · rename_i other
      simp only [List.mem_singleton] at m
      subst m
      show Fact.Of _ _ (Regs.set so w d _ w d)
      rw [Regs.set_same]
      exact fact.keep keep other
  · exact base.bits r m

end GMIR
