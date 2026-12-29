import GMIR.Simulation
import GMIR.Refute

/-!
The optional conclusion `total_on_admissible_inputs` for GMIR programs
(plan `02-region-simulation.md`, sections 3.2, 6.2 and 6.3; rows S04, S22).

`Program.Total` is the behavioral contract plus `OldTotal`. `OldTotal` is about
the old program only. This file gives three ways to prove it.

* `Program.total_of_refines`: the reduction. Totality is the default
  conclusion, one admissible input, and old-side termination.
* `Program.returns_of_countdown`: the semantic countdown rule. One iteration
  from the loop header with counter `k ≠ 0` reaches the header again with
  counter `k - 1`; from counter `0` the program returns. The induction on
  `toNat k` is done here once.
* `Program.countdownOK`: a Bool certificate for programs of straight-line blocks
  and countdown loops, with the soundness theorem `Program.returns_of_countdownOK`.
  Each block has facts at its entry (defined registers, constants, registers
  that are defined and not zero) and a rank `(stage, counter, pos)`. The kernel
  checks each block by symbolic execution; the measure of the counter is `toNat`.
-/

namespace GMIR
open RegionCore RegionCore.Machine

/-! ## The reduction -/

/-- `total_on_admissible_inputs` from the default conclusion and old-side termination. -/
theorem Program.total_of_refines {old new : Program} {adm : Regs → Prop}
    (nonempty : ∃ z, adm z) (refines : old.Refines new)
    (returns : ∀ z, adm z → ∃ o, old.machine.Returns (Program.init z) o) :
    old.Total new adm :=
  ⟨⟨nonempty, returns⟩, fun z _ => refines z trivial⟩

/-- The converse direction for the old side: totality gives old-side termination. -/
theorem Program.Total.oldReturns {old new : Program} {adm : Regs → Prop}
    (h : old.Total new adm) : ∀ z, adm z → ∃ o, old.machine.Returns (Program.init z) o :=
  h.1.2

/-! ## Lexicographic termination of one machine -/

/-- The lexicographic order on `(stage, counter, pos)`. -/
def Lex3 (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

/-- A machine returns from each state of `Inv` if each such state returns or
    reaches a state of `Inv` with a smaller lexicographic measure. -/
theorem returns_of_lex {M : Machine} (Inv : M.State → Prop) (μ : M.State → Nat × Nat × Nat)
    (H : ∀ s, Inv s → (∃ o, M.Returns s o) ∨ ∃ t, M.Reaches s t ∧ Inv t ∧ Lex3 (μ t) (μ s)) :
    ∀ s, Inv s → ∃ o, M.Returns s o := by
  suffices h : ∀ a b c s, μ s = (a, b, c) → Inv s → ∃ o, M.Returns s o from
    fun s i => h _ _ _ s rfl i
  intro a
  induction a using Nat.strongRecOn with
  | _ a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | _ b ihb =>
  intro c
  induction c using Nat.strongRecOn with
  | _ c ihc =>
  intro s hs inv
  rcases H s inv with done | ⟨t, reach, invt, lt⟩
  · exact done
  · have key : ∃ o, M.Returns t o := by
      generalize e : μ t = m at lt
      obtain ⟨a', b', c'⟩ := m
      rw [hs] at lt
      simp only [Lex3] at lt
      rcases lt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
      · exact iha a' h b' c' t e invt
      · exact ihb b' h c' t e invt
      · exact ihc c' h t e invt
    obtain ⟨o, r⟩ := key
    exact ⟨o, Returns.of_reaches reach r⟩

/-! ## The semantic countdown rule -/

theorem BitVec.toNat_sub_lt {w : Nat} {x c : BitVec w} (hx : x ≠ 0) (hc : c.toNat = 1) :
    (x - c).toNat < x.toNat := by
  have pos : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simp [h])) hx
    · exact h
  have le : c ≤ x := by rw [BitVec.le_def]; omega
  rw [BitVec.toNat_sub_of_le le]
  omega

theorem BitVec.toNat_add_lt {w : Nat} {x c : BitVec w} (hx : x ≠ 0) (hc : c.toNat = 2^w - 1) :
    (x + c).toNat < x.toNat := by
  have pos : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simp [h])) hx
    · exact h
  have lt := x.isLt
  rw [BitVec.toNat_add, hc]
  have e : x.toNat + (2^w - 1) = (x.toNat - 1) + 2^w := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem BitVec.toNat_sub_one_lt {w : Nat} {x : BitVec w} (hx : x ≠ 0) : (x - 1).toNat < x.toNat := by
  have pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; exact absurd (BitVec.eq_of_toNat_eq (by have := x.isLt; simp at this; simp [this])) hx
    · exact h
  exact BitVec.toNat_sub_lt hx (BitVec.toNat_one pos)

/-- The countdown rule for one machine. `Inv s k` says that the state `s` is at
    the loop header with counter `k`. One iteration with `k ≠ 0` reaches the
    header again with `k - 1`; with `k = 0` the machine returns. The measure is
    `toNat k`, so the rule is never applied at zero. -/
theorem returns_of_countdown {M : Machine} {w : Nat} (Inv : M.State → BitVec w → Prop)
    (iter : ∀ s k, Inv s k → k ≠ 0 → ∃ t, M.Reaches s t ∧ Inv t (k - 1))
    (exit : ∀ s, Inv s 0 → ∃ o, M.Returns s o) :
    ∀ s k, Inv s k → ∃ o, M.Returns s o := by
  suffices h : ∀ m s k, k.toNat = m → Inv s k → ∃ o, M.Returns s o from
    fun s k i => h _ s k rfl i
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro s k hk inv
  by_cases z : k = 0
  · subst z
    exact exit s inv
  · obtain ⟨t, r, it⟩ := iter s k inv z
    obtain ⟨o, ret⟩ := ih _ (hk ▸ BitVec.toNat_sub_one_lt z) t (k - 1) rfl it
    exact ⟨o, Returns.of_reaches r ret⟩

/-- The countdown rule for a GMIR program. The loop header is block `h`, the
    counter is register `(w, r)`, and `Inv` is the rest of the header invariant. -/
theorem Program.returns_of_countdown (p : Program) (h w r : Nat) (Inv : Regs → Prop)
    (iter : ∀ s k, Inv s → s w r = .val k → k ≠ 0 →
      ∃ s', p.machine.Reaches ⟨h, s⟩ ⟨h, s'⟩ ∧ Inv s' ∧ s' w r = .val (k - 1))
    (exit : ∀ s, Inv s → s w r = .val 0 → ∃ o, p.machine.Returns ⟨h, s⟩ o) :
    ∀ s k, Inv s → s w r = .val k → ∃ o, p.machine.Returns ⟨h, s⟩ o := by
  intro s k i e
  refine GMIR.returns_of_countdown (M := p.machine) (w := w)
    (fun c k => ∃ s, c = ⟨h, s⟩ ∧ Inv s ∧ s w r = .val k) ?_ ?_ ⟨h, s⟩ k ⟨s, rfl, i, e⟩
  · rintro _ k ⟨s, rfl, i, e⟩ nz
    obtain ⟨s', reach, i', e'⟩ := iter s k i e nz
    exact ⟨_, reach, s', rfl, i', e'⟩
  · rintro _ ⟨s, rfl, i, e⟩
    exact exit s i e

/-- `total_on_admissible_inputs` from the countdown rule: each admissible input
    reaches the loop header with a defined counter. -/
theorem Program.total_of_countdown {old new : Program} {adm : Regs → Prop}
    (nonempty : ∃ z, adm z) (refines : old.Refines new) (h w r : Nat) (Inv : Regs → Prop)
    (entry : ∀ z, adm z → ∃ s k, old.machine.Reaches (Program.init z) ⟨h, s⟩ ∧ Inv s ∧
      s w r = .val k)
    (iter : ∀ s k, Inv s → s w r = .val k → k ≠ 0 →
      ∃ s', old.machine.Reaches ⟨h, s⟩ ⟨h, s'⟩ ∧ Inv s' ∧ s' w r = .val (k - 1))
    (exit : ∀ s, Inv s → s w r = .val 0 → ∃ o, old.machine.Returns ⟨h, s⟩ o) :
    old.Total new adm := by
  refine Program.total_of_refines nonempty refines fun z az => ?_
  obtain ⟨s, k, reach, i, e⟩ := entry z az
  obtain ⟨o, ret⟩ := old.returns_of_countdown h w r Inv iter exit s k i e
  exact ⟨o, Returns.of_reaches reach ret⟩

/-! ## The Bool certificate

### Definedness and syntactic recognizers -/

mutual
/-- `x` is defined when the registers that `ok` lists are defined. An operation is
    accepted only if defined operands always give a defined result. Shifts, divisions,
    the zero-poison counts and `requireBit` (a flag) are not accepted. -/
def Expr.defd (ok : Nat → Nat → Bool) : {w : Nat} → Expr w → Bool
  | w, .input i => ok w i
  | _, .lit _ => true
  | _, .bin _ x y | _, .cmp _ x y | _, .cmp3 _ x y => Expr.defd ok x && Expr.defd ok y
  | _, .wrapped _ x y | _, .overflow _ x y => Expr.defd ok x && Expr.defd ok y
  | _, .insert _ x y => Expr.defd ok x && Expr.defd ok y
  | _, .select c x y | _, .carryLow _ x y c | _, .carryOut _ x y c =>
    Expr.defd ok c && (Expr.defd ok x && Expr.defd ok y)
  | _, .resize _ x | _, .truth x | _, .sextInReg _ x | _, .abs x | _, .truncSat _ x | _, .extract _ x
  | _, .bfx _ x _ _ | _, .part x _ | _, .reverse _ x => Expr.defd ok x
  | _, .count op x => op.total && Expr.defd ok x
  | _, .merge xs => Pieces.defd ok xs
  | _, _ => false

def Pieces.defd (ok : Nat → Nat → Bool) : {v : Nat} → Pieces v → Bool
  | _, .last x => Expr.defd ok x
  | _, .more x rest => Expr.defd ok x && Pieces.defd ok rest
end

theorem Op.eval_val {w : Nat} (op : Op) (a b : BitVec w) : ∃ v, op.eval (.val a) (.val b) = .val v := by
  cases op <;> exact ⟨_, rfl⟩

theorem Overflow.eval_val {w : Nat} (op : Overflow) (a b : BitVec w) :
    ∃ x y, op.eval (.val a) (.val b) = (.val x, .val y) := by
  cases op <;> exact ⟨_, _, rfl⟩

theorem Count.eval_val {v w : Nat} (op : Count) (h : op.total = true) (a : BitVec v) :
    ∃ x, (op.eval (.val a) : Value w) = .val x := by
  cases op <;> first | exact ⟨_, rfl⟩ | cases h

mutual
theorem Expr.defd_eval {ok : Nat → Nat → Bool} {e : Env}
    (h : ∀ w i, ok w i = true → ∃ x, e.read w i = .val x) :
    ∀ {w : Nat} (x : Expr w), x.defd ok = true → ∃ v, x.eval e = .val v
  | _, .input i, d => h _ i (by simpa [Expr.defd] using d)
  | _, .lit x, _ => ⟨x, rfl⟩
  | _, .bin op x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    simp only [Expr.eval, ha, hb]
    exact Op.eval_val op a b
  | _, .cmp p x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    simp only [Expr.eval, ha, hb, compareVal]
    exact ⟨_, rfl⟩
  | _, .cmp3 s x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    simp only [Expr.eval, ha, hb]
    exact ⟨_, rfl⟩
  | _, .wrapped op x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    obtain ⟨r, s, hr⟩ := Overflow.eval_val op a b
    simp only [Expr.eval, ha, hb, hr]
    exact ⟨_, rfl⟩
  | _, .overflow op x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    obtain ⟨r, s, hr⟩ := Overflow.eval_val op a b
    simp only [Expr.eval, ha, hb, hr]
    exact ⟨_, rfl⟩
  | _, .insert i x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2
    simp only [Expr.eval, ha, hb]
    exact ⟨_, rfl⟩
  | _, .select c x y, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨k, hk⟩ := Expr.defd_eval h c d.1
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.2.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2.2
    simp only [Expr.eval, ha, hb, hk, choose]
    split <;> exact ⟨_, rfl⟩
  | _, .carryLow op x y c, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨k, hk⟩ := Expr.defd_eval h c d.1
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.2.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2.2
    simp only [Expr.eval, ha, hb, hk]
    exact ⟨_, rfl⟩
  | _, .carryOut op x y c, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨k, hk⟩ := Expr.defd_eval h c d.1
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.2.1
    obtain ⟨b, hb⟩ := Expr.defd_eval h y d.2.2
    simp only [Expr.eval, ha, hb, hk]
    exact ⟨_, rfl⟩
  | _, .resize _ x, d | _, .truth x, d | _, .sextInReg _ x, d | _, .abs x, d | _, .truncSat _ x, d | _, .extract _ x, d
  | _, .bfx _ x _ _, d | _, .part x _, d => by
    simp only [Expr.defd] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d
    simp only [Expr.eval, ha]
    exact ⟨_, rfl⟩
  | _, .reverse bytes x, d => by
    simp only [Expr.defd] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d
    simp only [Expr.eval, ha]
    cases bytes <;> exact ⟨_, rfl⟩
  | _, .count op x, d => by
    simp only [Expr.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.2
    simp only [Expr.eval, ha]
    exact Count.eval_val op d.1 a
  | _, .merge xs, d => by
    simp only [Expr.defd] at d
    simp only [Expr.eval]
    exact Pieces.defd_eval h xs d
  | _, .requireBit .., d | _, .within .., d | _, .mulLow .., d | _, .maskedField .., d
  | _, .frexpMant .., d | _, .frexpExp .., d | _, .ldexp .., d
  | _, .classMask .., d | _, .fraction .., d | _, .exponent .., d | _, .scaledNibble .., d
  | _, .orc .., d | _, .division .., d | _, .rotateBy .., d | _, .shlSat .., d
  | _, .shl .., d | _, .lshr .., d | _, .ashr .., d | _, .fpSign .., d
  | _, .copySign .., d | _, .fpClass .., d | _, .fcmp .., d | _, .fpResize .., d
  | _, .fromFPSat .., d | _, .fromFP .., d | _, .toFP .., d | _, .funnelShift .., d
  | _, .field .., d | _, .fix .., d | _, .fixRuns .., d => by
    simp [Expr.defd] at d

theorem Pieces.defd_eval {ok : Nat → Nat → Bool} {e : Env}
    (h : ∀ w i, ok w i = true → ∃ x, e.read w i = .val x) :
    ∀ {v w : Nat} (x : Pieces v), x.defd ok = true → ∃ r, (x.eval e : Value w) = .val r
  | _, _, .last x, d => by
    simp only [Pieces.defd] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d
    simp only [Pieces.eval, ha]
    exact ⟨_, rfl⟩
  | _, w, .more x rest, d => by
    simp only [Pieces.defd, Bool.and_eq_true] at d
    obtain ⟨a, ha⟩ := Expr.defd_eval h x d.1
    obtain ⟨b, hb⟩ := Pieces.defd_eval (w := w) h rest d.2
    simp only [Pieces.eval, ha, hb]
    exact ⟨_, rfl⟩
end

def Expr.asInput {w : Nat} : Expr w → Option Nat
  | .input j => some j
  | _ => none

def Expr.asLit {w : Nat} : Expr w → Option (BitVec w)
  | .lit x => some x
  | _ => none

def Expr.asBin {w : Nat} : Expr w → Option (Op × Expr w × Expr w)
  | .bin op a b => some (op, a, b)
  | _ => none

theorem Expr.asInput_eq {w : Nat} {e : Expr w} {j : Nat} (h : e.asInput = some j) :
    e = .input j := by
  cases e <;> cases h <;> rfl

theorem Expr.asLit_eq {w : Nat} {e : Expr w} {x : BitVec w} (h : e.asLit = some x) :
    e = .lit x := by
  cases e <;> cases h <;> rfl

theorem Expr.asBin_eq {w : Nat} {e : Expr w} {op : Op} {a b : Expr w}
    (h : e.asBin = some (op, a, b)) : e = .bin op a b := by
  cases e <;> cases h <;> rfl

/-- The predicate `ne` (if `ne`) or `eq` (otherwise). -/
def predIs (ne : Bool) : Pred → Bool
  | .eq => !ne
  | .ne => ne
  | _ => false

theorem predIs_eq {ne : Bool} {p : Pred} (h : predIs ne p = true) :
    p = if ne then .ne else .eq := by
  cases p <;> cases ne <;> simp [predIs] at h ⊢

/-- `e` is `cmp ne (input j) 0` (if `ne`) or `cmp eq (input j) 0` on operands of
    width `w`: the result is `(w, j)`. -/
def guardNz (ne : Bool) : Expr 1 → Option (Nat × Nat)
  | @Expr.cmp m p a b =>
    if predIs ne p && (b.asLit.any fun z => z.toNat == 0) then a.asInput.map fun j => (m, j)
    else none
  | _ => none

theorem guardNz_eval {ne : Bool} {e : Expr 1} {w j : Nat} (h : guardNz ne e = some (w, j))
    (E : Env) : e.eval E =
      compareVal (if ne then .ne else .eq) (E.read w j) (Value.val (0 : BitVec w)) := by
  cases e <;> simp only [guardNz, reduceCtorEq] at h
  rename_i m p a b
  split at h
  · rename_i c
    simp only [Bool.and_eq_true] at c
    obtain ⟨cp, cb⟩ := c
    cases ha : a.asInput with
    | none => simp [ha] at h
    | some j' =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hb : b.asLit with
      | none => simp [hb] at cb
      | some z =>
        simp only [hb, Option.any_some, beq_iff_eq] at cb
        have z0 : z = 0 := BitVec.eq_of_toNat_eq (by simp [cb])
        subst z0
        rw [Expr.asInput_eq ha, Expr.asLit_eq hb, predIs_eq cp]
        rfl
  · cases h

/-- A `.val` comparison with zero that takes the edge where the register is not zero. -/
theorem nz_of_compare {w : Nat} {v : Value w} {x : BitVec 1}
    (h : compareVal .ne v (Value.val (0 : BitVec w)) = .val x) (hx : x = 1) :
    ∃ y, v = .val y ∧ y ≠ 0 := by
  cases v with
  | poison => cases h
  | val y =>
    refine ⟨y, rfl, fun e => ?_⟩
    subst e hx
    simp [compareVal] at h

theorem nz_of_compare_eq {w : Nat} {v : Value w} {x : BitVec 1}
    (h : compareVal .eq v (Value.val (0 : BitVec w)) = .val x) (hx : x ≠ 1) :
    ∃ y, v = .val y ∧ y ≠ 0 := by
  cases v with
  | poison => cases h
  | val y =>
    refine ⟨y, rfl, fun e => ?_⟩
    subst e
    simp [compareVal] at h
    exact hx h.symm

/-- The counter keeps its register: `input r`. -/
def keepIs {w : Nat} (r : Nat) (e : Expr w) : Bool := e.asInput == some r

/-- The counter decreases by one: `r - 1` or `r + (2^w - 1)`. -/
def decIs {w : Nat} (r : Nat) (e : Expr w) : Bool :=
  match e.asBin with
  | some (.sub, a, b) => a.asInput == some r && b.asLit.any (·.toNat == 1)
  | some (.add, a, b) => a.asInput == some r && b.asLit.any (·.toNat == 2^w - 1)
  | _ => false

/-- The register holds the literal `n`. -/
def litIs {w : Nat} (n : Nat) (e : Expr w) : Bool := e.asLit.any (· == BitVec.ofNat w n)

theorem keepIs_eval {w r : Nat} {e : Expr w} (h : keepIs r e = true) (E : Env) :
    e.eval E = E.read w r := by
  simp only [keepIs, beq_iff_eq] at h
  rw [Expr.asInput_eq h]
  rfl

theorem litIs_eval {w n : Nat} {e : Expr w} (h : litIs n e = true) (E : Env) :
    e.eval E = constVal w n := by
  simp only [litIs] at h
  cases hl : e.asLit with
  | none => simp [hl] at h
  | some x =>
    simp only [hl, Option.any_some, beq_iff_eq] at h
    subst h
    rw [Expr.asLit_eq hl]
    rfl

theorem decIs_eval {w r : Nat} {e : Expr w} (h : decIs r e = true) (E : Env) {x : BitVec w}
    (hx : E.read w r = .val x) (nz : x ≠ 0) : ∃ y, e.eval E = .val y ∧ y.toNat < x.toNat := by
  unfold decIs at h
  cases hb : e.asBin with
  | none => simp [hb] at h
  | some t =>
    obtain ⟨op, a, b⟩ := t
    rw [Expr.asBin_eq hb]
    rw [hb] at h
    cases op <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    · -- add
      obtain ⟨ha, hl⟩ := h
      cases hl' : b.asLit with
      | none => simp [hl'] at hl
      | some c =>
        simp only [hl', Option.any_some, beq_iff_eq] at hl
        rw [Expr.asInput_eq ha, Expr.asLit_eq hl']
        simp only [Expr.eval, hx, Op.eval, GMIR.add, strict]
        exact ⟨_, rfl, BitVec.toNat_add_lt nz hl⟩
    · -- sub
      obtain ⟨ha, hl⟩ := h
      cases hl' : b.asLit with
      | none => simp [hl'] at hl
      | some c =>
        simp only [hl', Option.any_some, beq_iff_eq] at hl
        rw [Expr.asInput_eq ha, Expr.asLit_eq hl']
        simp only [Expr.eval, hx, Op.eval, GMIR.sub, strict]
        exact ⟨_, rfl, BitVec.toNat_sub_lt nz hl⟩

/-! ### Block facts and the check -/

/-- The certificate at the entry of one block.
    * `defs`: registers that hold a defined value;
    * `consts`: `(w, id, n)`, the register holds `constVal w n`;
    * `nz`: registers that hold a defined value that is not zero;
    * `stage`, `ctr`, `pos`: the rank `(stage, toNat counter, pos)`. Blocks of one
      loop share a stage and a counter register `ctr`. An edge either goes to a
      lower stage, or stays in the stage and keeps the counter with a lower
      `pos`, or decreases the counter by one from a value that is not zero. -/
structure TermFacts where
  defs : List (Nat × Nat) := []
  consts : List (Nat × Nat × Nat) := []
  nz : List (Nat × Nat) := []
  stage : Nat := 0
  pos : Nat := 0
  ctr : Option (Nat × Nat) := none

def TermFacts.Holds (F : TermFacts) (s : Regs) : Prop :=
  (∀ w i, (w, i) ∈ F.defs → ∃ x, s w i = .val x) ∧
  (∀ w i n, (w, i, n) ∈ F.consts → s w i = constVal w n) ∧
  (∀ w i, (w, i) ∈ F.nz → ∃ x, s w i = .val x ∧ x ≠ 0)

/-- The registers that the facts say are defined. -/
def TermFacts.ok (F : TermFacts) : Nat → Nat → Bool := fun w i =>
  decide ((w, i) ∈ F.defs) || decide ((w, i) ∈ F.nz)

/-- The old-side measure `toNat(k)` of the counter, `0` without a counter. -/
def TermFacts.count (F : TermFacts) (s : Regs) : Nat :=
  match F.ctr with
  | none => 0
  | some (w, r) =>
    match s w r with
    | .val x => x.toNat
    | .poison => 0

def TermFacts.rank (F : TermFacts) (s : Regs) : Nat × Nat × Nat := (F.stage, F.count s, F.pos)

/-- The symbolic register file after the PHIs of one edge. -/
def edgeSym (σ : Sym) (phis : List Inst) : Sym :=
  phis.foldl (fun τ i => τ.set i.w i.dst (i.e.subst σ)) σ

/-- The rank decreases on the edge. `path` is a register that is not zero on
    this edge, from the branch condition. -/
def rankOK (F G : TermFacts) (path : Option (Nat × Nat)) (τ : Sym) : Bool :=
  decide (G.stage < F.stage) ||
  (G.stage == F.stage && G.ctr == F.ctr &&
    match F.ctr with
    | none => decide (G.pos < F.pos)
    | some (w, r) => (keepIs r (τ w r) && decide (G.pos < F.pos)) ||
        (decIs r (τ w r) && (decide ((w, r) ∈ F.nz) || path == some (w, r))))

/-- A register that is not zero: one of the `nz` facts or the branch condition. -/
def nzIs (F : TermFacts) (path : Option (Nat × Nat)) (w : Nat) (e : Expr w) : Bool :=
  match e.asInput with
  | some j => decide ((w, j) ∈ F.nz) || path == some (w, j)
  | none => false

/-- One edge to block `t`: the facts of `t` hold after the PHIs and the rank decreases. -/
def termEdgeOK (Γ : Nat → TermFacts) (F : TermFacts) (σ : Sym) (path : Option (Nat × Nat))
    (t : Nat) (phis : List Inst) : Bool :=
  (Γ t).defs.all (fun d => (edgeSym σ phis d.1 d.2).defd F.ok) &&
  (Γ t).consts.all (fun c => litIs c.2.2 (edgeSym σ phis c.1 c.2.1)) &&
  (Γ t).nz.all (fun d => nzIs F path d.1 (edgeSym σ phis d.1 d.2)) &&
  rankOK F (Γ t) path (edgeSym σ phis)

/-- One block of a program with `n` blocks: no instruction can trap, the branch
    condition is defined, each target exists, and each edge is checked. -/
def termBlockOK (Γ : Nat → TermFacts) (n i : Nat) (b : Block) : Bool :=
  b.insts.all (fun x => !x.e.canTrap) &&
  match b.term with
  | .br t phis =>
    decide (t < n) && termEdgeOK Γ (Γ i) (symExec b.insts (initSym [] (Γ i).consts)) none t phis
  | .brcond c t tp f fp =>
    let σ := symExec b.insts (initSym [] (Γ i).consts)
    (σ 1 c).defd (Γ i).ok && decide (t < n) && decide (f < n) &&
    termEdgeOK Γ (Γ i) σ (guardNz true (σ 1 c)) t tp &&
    termEdgeOK Γ (Γ i) σ (guardNz false (σ 1 c)) f fp
  | .ret _ _ => true

def termBlocksOK (Γ : Nat → TermFacts) (n : Nat) : Nat → List Block → Bool
  | _, [] => true
  | i, b :: bs => termBlockOK Γ n i b && termBlocksOK Γ n (i+1) bs

/-- The Bool certificate of old-side termination. -/
def Program.countdownOK (p : Program) (Γ : Nat → TermFacts) : Bool :=
  decide (0 < p.blocks.length) && termBlocksOK Γ p.blocks.length 0 p.blocks

/-! ### Soundness -/

theorem termBlocksOK_get {Γ : Nat → TermFacts} {n : Nat} :
    ∀ {k : Nat} {bs : List Block}, termBlocksOK Γ n k bs = true →
      ∀ i b, bs[i]? = some b → termBlockOK Γ n (k+i) b
  | _, [], _, i, b, e => by simp at e
  | k, c :: bs, h, i, b, e => by
    simp only [termBlocksOK, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      simpa using h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at e
      have := termBlocksOK_get h.2 i b e
      rw [show k + (i+1) = k + 1 + i by omega]
      exact this

theorem initSym_nil_eval (consts : List (Nat × Nat × Nat)) (s : Regs)
    (hc : ∀ w i n, (w, i, n) ∈ consts → s w i = constVal w n) :
    ∀ w i, (initSym [] consts w i).eval (plainEnv s) = s w i := by
  have h := initSym_eval [] consts s hc
  have e : initRead [] s = s := by
    funext w j
    simp [initRead]
  rw [e] at h
  exact h

theorem edgeSym_eval (σ : Sym) (phis : List Inst) (s u : Regs)
    (hσ : ∀ w i, (σ w i).eval (plainEnv s) = u w i) :
    ∀ w i, (edgeSym σ phis w i).eval (plainEnv s) = transfer phis u w i := by
  have env : Sym.env σ (plainEnv s) = u.env := by
    simp only [Sym.env, Regs.env, plainEnv]
    congr
    funext w i
    exact hσ w i
  unfold edgeSym transfer
  suffices g : ∀ (τ : Sym) (v : Regs), (∀ w i, (τ w i).eval (plainEnv s) = v w i) →
      ∀ w i, ((phis.foldl (fun τ i => τ.set i.w i.dst (i.e.subst σ)) τ) w i).eval (plainEnv s) =
        (phis.foldl (fun t i => t.set i.w i.dst (i.e.eval u.env)) v) w i from g σ u hσ
  induction phis with
  | nil => intro τ v h; exact h
  | cons x xs ih =>
    intro τ v h
    simp only [List.foldl_cons]
    apply ih
    intro w i
    unfold Sym.set Regs.set
    by_cases hw : w = x.w
    · subst hw
      by_cases hi : i = x.dst
      · simp only [hi, dite_true, ite_true]
        rw [Expr.eval_subst, env]
      · simp only [hi, dite_true, ite_false]
        exact h _ i
    · simp only [hw, dite_false]
      exact h w i

theorem TermFacts.Holds.ok {F : TermFacts} {s : Regs} (h : F.Holds s) :
    ∀ w i, F.ok w i = true → ∃ x, (plainEnv s).read w i = .val x := by
  intro w i m
  simp only [TermFacts.ok, Bool.or_eq_true, decide_eq_true_eq] at m
  rcases m with m | m
  · exact h.1 w i m
  · obtain ⟨x, hx, _⟩ := h.2.2 w i m
    exact ⟨x, hx⟩

theorem termEdge_sound {Γ : Nat → TermFacts} {F : TermFacts} {σ : Sym}
    {path : Option (Nat × Nat)} {t : Nat} {phis : List Inst} {s u : Regs}
    (ok : termEdgeOK Γ F σ path t phis = true) (hF : F.Holds s)
    (hσ : ∀ w i, (σ w i).eval (plainEnv s) = u w i)
    (hpath : ∀ w j, path = some (w, j) → ∃ y, s w j = .val y ∧ y ≠ 0) :
    (Γ t).Holds (transfer phis u) ∧ Lex3 ((Γ t).rank (transfer phis u)) (F.rank s) := by
  simp only [termEdgeOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨hd, hc⟩, hn⟩, hr⟩ := ok
  have hτ := edgeSym_eval σ phis s u hσ
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro w i m
    have := Expr.defd_eval hF.ok _ (hd (w, i) m)
    rw [hτ] at this
    exact this
  · intro w i n m
    have := litIs_eval (hc (w, i, n) m) (plainEnv s)
    rw [hτ] at this
    exact this
  · intro w i m
    have h := hn (w, i) m
    simp only [nzIs] at h
    rw [← hτ]
    cases hj : (edgeSym σ phis w i).asInput with
    | none => simp [hj] at h
    | some j =>
      simp only [hj, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [Expr.asInput_eq hj]
      rcases h with m | m
      · exact hF.2.2 w j m
      · exact hpath w j m
  · simp only [rankOK, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hr
    rcases hr with lt | ⟨⟨hs, hc⟩, hm⟩
    · exact .inl lt
    · refine .inr ⟨hs, ?_⟩
      simp only [TermFacts.rank, TermFacts.count, hc]
      cases hcF : F.ctr with
      | none =>
        simp only [hcF, decide_eq_true_eq] at hm
        exact .inr ⟨rfl, hm⟩
      | some wr =>
        obtain ⟨w, r⟩ := wr
        simp only [hcF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        rcases hm with ⟨k, lt⟩ | ⟨d, nz⟩
        · have e := keepIs_eval k (plainEnv s)
          rw [hτ] at e
          dsimp only
          rw [e]
          exact .inr ⟨rfl, lt⟩
        · obtain ⟨x, hx, x0⟩ : ∃ x, s w r = .val x ∧ x ≠ 0 := by
            rcases nz with m | m
            · exact hF.2.2 w r m
            · exact hpath w r m
          obtain ⟨y, hy, lt⟩ := decIs_eval d (plainEnv s) hx x0
          rw [hτ] at hy
          dsimp only
          simp only [hy, hx]
          exact .inl lt

/-- One step from a block whose facts hold: a return, or a next block whose
    facts hold, with a smaller rank. -/
theorem Program.countdown_step {p : Program} {Γ : Nat → TermFacts} (ok : p.countdownOK Γ = true)
    (c : Config) (hpc : c.pc < p.blocks.length) (h : (Γ c.pc).Holds c.regs) :
    (∃ o, p.step c = .done o) ∨ ∃ c', p.step c = .next c' ∧
      (c'.pc < p.blocks.length ∧ (Γ c'.pc).Holds c'.regs) ∧
      Lex3 ((Γ c'.pc).rank c'.regs) ((Γ c.pc).rank c.regs) := by
  obtain ⟨pc, s⟩ := c
  simp only at hpc h ⊢
  simp only [Program.countdownOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hb : p.blocks[pc]? = some p.blocks[pc] := List.getElem?_eq_getElem hpc
  have bok := termBlocksOK_get ok.2 pc _ hb
  rw [Nat.zero_add] at bok
  generalize p.blocks[pc] = b at hb bok
  simp only [Program.step, hb, Block.exec]
  unfold termBlockOK at bok
  simp only [Bool.and_eq_true] at bok
  obtain ⟨nt, tm⟩ := bok
  rw [execInsts_of_noTrap s nt]
  have hσ := symExec_eval b.insts (initSym [] (Γ pc).consts) s s (initSym_nil_eval _ s h.2.1)
  cases ht : b.term with
  | ret tag obs =>
    exact .inl ⟨_, rfl⟩
  | br t phis =>
    rw [ht] at tm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at tm
    have e := termEdge_sound tm.2 h hσ (by simp)
    exact .inr ⟨⟨t, transfer phis _⟩, rfl, ⟨tm.1, e.1⟩, e.2⟩
  | brcond c t tp f fp =>
    rw [ht] at tm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at tm
    obtain ⟨⟨⟨⟨hd, lt⟩, lf⟩, et⟩, ef⟩ := tm
    obtain ⟨v, hv⟩ := Expr.defd_eval h.ok _ hd
    have hv' := hv
    rw [hσ] at hv'
    simp only [Jump.exec, hv']
    by_cases one : v = 1
    · simp only [one, ite_true]
      have e := termEdge_sound et h hσ (by
        intro w j m
        have g := guardNz_eval m (plainEnv s)
        rw [hv] at g
        exact nz_of_compare (v := s w j) g.symm one)
      exact .inr ⟨_, rfl, ⟨lt, e.1⟩, e.2⟩
    · simp only [one, ite_false]
      have e := termEdge_sound ef h hσ (by
        intro w j m
        have g := guardNz_eval m (plainEnv s)
        rw [hv] at g
        exact nz_of_compare_eq (v := s w j) g.symm one)
      exact .inr ⟨_, rfl, ⟨lf, e.1⟩, e.2⟩

/-- Old-side termination from the Bool certificate. `entry` says that the
    admissible inputs establish the facts of block 0. -/
theorem Program.returns_of_countdownOK {p : Program} {Γ : Nat → TermFacts}
    (ok : p.countdownOK Γ = true) {adm : Regs → Prop} (entry : ∀ z, adm z → (Γ 0).Holds z) :
    ∀ z, adm z → ∃ o, p.machine.Returns (Program.init z) o := by
  intro z az
  have pos : 0 < p.blocks.length := by
    simp only [Program.countdownOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  refine returns_of_lex (M := p.machine)
    (fun c => c.pc < p.blocks.length ∧ (Γ c.pc).Holds c.regs) (fun c => (Γ c.pc).rank c.regs)
    ?_ _ ⟨pos, entry z az⟩
  intro c ⟨hpc, h⟩
  rcases Program.countdown_step ok c hpc h with ⟨o, e⟩ | ⟨c', e, inv, lt⟩
  · exact .inl ⟨o, Returns.of_step (M := p.machine) e⟩
  · exact .inr ⟨c', Reaches.step (M := p.machine) e, inv, lt⟩

/-- `total_on_admissible_inputs` from the default conclusion and the Bool
    certificate of old-side termination. -/
theorem Program.total_of_countdownOK {old new : Program} {adm : Regs → Prop} {Γ : Nat → TermFacts}
    (nonempty : ∃ z, adm z) (refines : old.Refines new) (ok : old.countdownOK Γ = true)
    (entry : ∀ z, adm z → (Γ 0).Holds z) : old.Total new adm :=
  Program.total_of_refines nonempty refines (Program.returns_of_countdownOK ok entry)

/-! ## The form that the checker renders -/

/-- Each listed register holds a defined value at the entry. -/
def DefinedOn (ins : List (Nat × Nat)) : Regs → Prop :=
  fun z => ∀ w i, (w, i) ∈ ins → ∃ x, z w i = .val x

theorem DefinedOn.nonempty (ins : List (Nat × Nat)) : ∃ z, DefinedOn ins z :=
  ⟨fun _ _ => .val 0, fun _ _ _ => ⟨0, rfl⟩⟩

/-- The facts of block 0 follow from `DefinedOn ins`: no constants, no nonzero
    facts, and each defined register is in `ins`. -/
def TermFacts.entryOK (F : TermFacts) (ins : List (Nat × Nat)) : Bool :=
  F.consts.isEmpty && F.nz.isEmpty && F.defs.all (fun d => ins.contains d)

theorem TermFacts.holds_of_entryOK {F : TermFacts} {ins : List (Nat × Nat)}
    (h : F.entryOK ins = true) {z : Regs} (a : DefinedOn ins z) : F.Holds z := by
  simp only [TermFacts.entryOK, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨hc, hn⟩, hd⟩ := h
  refine ⟨fun w i m => a w i (hd (w, i) m), ?_, ?_⟩
  · intro w i n m
    rw [hc] at m
    cases m
  · intro w i m
    rw [hn] at m
    cases m

/-- `total_on_admissible_inputs` on the inputs `DefinedOn ins`, from the default
    conclusion and two Bool checks. -/
theorem Program.total_of_certificate {old new : Program} {Γ : Nat → TermFacts}
    {ins : List (Nat × Nat)} (refines : old.Refines new) (ok : old.countdownOK Γ = true)
    (entry : (Γ 0).entryOK ins = true) : old.Total new (DefinedOn ins) :=
  Program.total_of_countdownOK (DefinedOn.nonempty ins) refines ok
    (fun _ a => TermFacts.holds_of_entryOK entry a)

/-! ## A counterexample to the total conclusion -/

/-- Each register of `ins` is among the defined entry values `xs`. -/
def definedOnB (ins : List (Nat × Nat)) (xs : List (Nat × Nat × Nat)) : Bool :=
  ins.all fun d => (xs.find? (fun x => x.1 == d.1 && x.2.1 == d.2)).isSome

theorem DefinedOn.of_entryRegs {ins : List (Nat × Nat)} {xs : List (Nat × Nat × Nat)}
    (h : definedOnB ins xs = true) : DefinedOn ins (entryRegs xs) := by
  intro w i m
  have := List.all_eq_true.mp h (w, i) m
  simp only [entryRegs]
  cases f : xs.find? (fun x => x.1 == w && x.2.1 == i) with
  | none => simp [f] at this
  | some x => exact ⟨_, rfl⟩

/-- An admissible entry state that separates the two programs refutes the total
    conclusion: its second part is the refinement on the admissible inputs. -/
theorem Program.not_total_of_refutes {old new : Program} {ins : List (Nat × Nat)}
    {xs : List (Nat × Nat × Nat)} {eo en : Ending} (d : definedOnB ins xs = true)
    (h : old.refutes new (entryRegs xs) eo en = true) : ¬ old.Total new (DefinedOn ins) :=
  fun t => Program.not_refinesOn_of_refutes (DefinedOn.of_entryRegs d) h t.2

/-- A checked failure to return on the source side also defeats totality
    when both programs have the same behavior. Both endings must be known. -/
def Program.refutesTotal (old new : Program) (z : Regs) (eo en : Ending) : Bool :=
  match old.fate z eo, new.fate z en with
  | some (.returns o), some g => (Fate.returns o).clash g
  | some .undefined, some _ | some .diverges, some _ => true
  | _, _ => false

theorem Program.not_total_of_endings {old new : Program} {ins : List (Nat × Nat)}
    {xs : List (Nat × Nat × Nat)} {eo en : Ending} (d : definedOnB ins xs = true)
    (h : old.refutesTotal new (entryRegs xs) eo en = true) : ¬ old.Total new (DefinedOn ins) := by
  intro t
  have az := DefinedOn.of_entryRegs d
  obtain ⟨o, ret⟩ := t.1.2 _ az
  unfold Program.refutesTotal at h
  cases ho : old.fate (entryRegs xs) eo with
  | none => simp [ho] at h
  | some f =>
    cases f with
    | undefined => exact Machine.not_returns_of_undefined (Program.fate_sound ho) ret
    | diverges => exact Machine.not_returns_of_diverges (Program.fate_sound ho) ret
    | returns v =>
      apply Program.not_total_of_refutes (old := old) (new := new) (eo := eo) (en := en) d _ t
      cases hn : new.fate (entryRegs xs) en with
      | none => simp [ho, hn] at h
      | some g => simpa [Program.refutes, ho, hn] using h

end GMIR
