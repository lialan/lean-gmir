import GMIR.MemoryFlow

/-!
Alias answers and bytes of several stores (Phase 2.8, C1 and C2).

**Answers.** `Span.alias` compares two ranges of bytes and `Span.alias_sound` says what each answer means:

| Answer | Meaning |
|---|---|
| `same` | the same start and the same bytes |
| `start` | the same start and a different number of bytes. No value goes from one access to the other as it is. |
| `overlap` | different starts and at least one common byte |
| `apart` | no common byte |
| `unknown` | nothing. It is neither a proof of an overlap nor of its absence. |

Only `apart` permits a rule to ignore a store, and only `same` gives a stored value to a load. The rules use `Span.apart`
and `Span.covers`, and `Span.alias_apart` and `Span.alias_same` connect them with the answers.

**Evidence** for ranges whose addresses have different registers. The kernel computes `MemRel.evidence` from facts that
hold at this point of the old execution:

* The address is a base plus a register, and known bits or a comparison on the path bound this register. Then the access is
  inside a larger range with a constant offset from the base (`MemRel.zones`). All sums go around the address space, so a sum
  that can wrap gives a range that is too large and no evidence.
* The path has compared two addresses and they are different. This alone does not separate two accesses. The evidence
  also needs that both addresses are multiples of the size (`Apart.la`). An access that ran gives its alignment.

**Bytes.** `MemRel.parts` says which bytes of memory are still bytes of a stored register. A load whose bytes come from several
stores gets known bits from them (`MemRel.gathered`).

`MemorySim.learn` adds these facts to the relation. No instruction runs.
-/

namespace GMIR
open RegionCore

/-! ## Answers -/

inductive AliasAnswer where
  | same
  | start
  | overlap
  | apart
  | unknown
  deriving DecidableEq, Repr

/-- The distance from the start of `l` to the start of `d`. `none` if `d` starts before a constant `l`. -/
def Span.ahead (l d : Span) : Option Nat :=
  match l.root with
  | none => if l.off ≤ d.off then some (d.off - l.off) else none
  | some (w, _) => some (l.gap d w)

def Span.alias (l d : Span) : AliasAnswer :=
  if l.apart d then .apart
  else if l.store = d.store ∧ l.root = d.root then
    if l.ahead d = some 0 then if l.size = d.size then .same else .start
    else if (l.ahead d).any (fun k => decide (k < l.size)) || (d.ahead l).any (fun k => decide (k < d.size)) then .overlap
    else .unknown
  else .unknown

theorem Span.ahead_at {l d : Span} {s : Regs} {k : Nat} (h : l.ahead d = some k) (r : l.root = d.root)
    (fits : l.Fits s) (small : k = 0 ∨ k < l.size) (_pos : 0 < l.size) : d.at s = l.at s + k := by
  unfold Span.ahead at h
  unfold Span.Fits at fits
  unfold Span.at at *
  rw [← r]
  cases e : l.root with
  | none =>
    simp only [e] at h ⊢
    split at h
    · cases h; omega
    · cases h
  | some p =>
    obtain ⟨w, q⟩ := p
    have f := fits w q e
    simp only [e, Option.some.injEq] at h f ⊢
    have g := gap_at (num (s w q)) l.off d.off (2 ^ w) (Nat.two_pow_pos w)
    change _ = (_ + l.gap d w) % 2 ^ w at g
    rw [h] at g
    rw [g]
    exact Nat.mod_eq_of_lt (by omega)

/-- **What each answer means**, for two ranges that an access can have. -/
theorem Span.alias_sound {l d : Span} {s : Regs} (fl : l.Fits s) (fd : d.Fits s) (pl : 0 < l.size) (pd : 0 < d.size) :
    match l.alias d with
    | .same => ∀ st a, l.Has s st a ↔ d.Has s st a
    | .start => l.at s = d.at s ∧ l.size ≠ d.size ∧ ∃ st a, l.Has s st a ∧ d.Has s st a
    | .overlap => l.at s ≠ d.at s ∧ ∃ st a, l.Has s st a ∧ d.Has s st a
    | .apart => ∀ st a, l.Has s st a → d.Has s st a → False
    | .unknown => True := by
  unfold Span.alias
  by_cases ap : l.apart d = true
  · simp only [ap, ite_true]
    exact fun st a x y => l.apart_sound ap s x y
  · simp only [ap, ite_false, Bool.false_eq_true]
    by_cases c : l.store = d.store ∧ l.root = d.root
    · obtain ⟨es, er⟩ := c
      simp only [es, er, and_self, ite_true]
      by_cases z : l.ahead d = some 0
      · have at' := Span.ahead_at z er fl (.inl rfl) pl
        simp only [z, ite_true]
        by_cases n : l.size = d.size
        · simp only [n, ite_true]
          intro st a
          unfold Span.Has
          rw [es, at', n]
          exact Iff.rfl
        · simp only [n, ite_false]
          exact ⟨by omega, n, l.store, l.at s, ⟨rfl, by omega, by omega⟩, ⟨es, by omega, by omega⟩⟩
      · simp only [z, ite_false]
        by_cases o : ((l.ahead d).any (fun k => decide (k < l.size)) || (d.ahead l).any fun k => decide (k < d.size)) = true
        · simp only [o, ite_true]
          have ne : ∀ k, l.ahead d = some k → k ≠ 0 := fun k h g => z (by rw [h, g])
          simp only [Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at o
          rcases o with ⟨k, h, lt⟩ | ⟨k, h, lt⟩
          · have at' := Span.ahead_at h er fl (.inr lt) pl
            have := ne k h
            exact ⟨by omega, d.store, d.at s, ⟨es.symm, by omega, by omega⟩, ⟨rfl, by omega, by omega⟩⟩
          · have at' := Span.ahead_at h er.symm fd (.inr lt) pd
            refine ⟨fun same => ?_, l.store, l.at s, ⟨rfl, by omega, by omega⟩, ⟨es, by omega, by omega⟩⟩
            -- Equal starts give the distance 0.
            apply z
            obtain rfl : k = 0 := by omega
            unfold Span.ahead at h ⊢
            rw [← er] at h
            cases e : l.root with
            | none =>
              simp only [e] at h ⊢
              split at h
              · have q : d.off = l.off := by unfold Span.at at same; rw [← er] at same; simp only [e] at same; exact same.symm
                simp [q]
              · cases h
            | some p =>
              obtain ⟨w, q⟩ := p
              simp only [e, Option.some.injEq] at h ⊢
              have pos := Nat.two_pow_pos w
              unfold Span.gap at h ⊢
              have a1 := Nat.mod_lt l.off pos
              have a2 := Nat.mod_lt d.off pos
              generalize 2 ^ w = M at *
              have b1 := Nat.div_add_mod l.off M
              have b2 := Nat.div_add_mod d.off M
              have e1 : (l.off + (M - d.off % M)) % M = (l.off % M + (M - d.off % M)) % M :=
                (Nat.mod_add_mod _ _ _).symm
              have e2 : (d.off + (M - l.off % M)) % M = (d.off % M + (M - l.off % M)) % M :=
                (Nat.mod_add_mod _ _ _).symm
              rw [e1] at h
              rw [e2]
              have eq : l.off % M = d.off % M := by
                by_cases c : l.off % M + (M - d.off % M) < M
                · rw [Nat.mod_eq_of_lt c] at h; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
              rw [eq, show d.off % M + (M - d.off % M) = M by omega, Nat.mod_self]
        · simp only [o, ite_false, Bool.false_eq_true]
    · simp only [c, ite_false]

/-- The rules use `Span.apart`. This is the answer `apart`. -/
theorem Span.alias_apart {l d : Span} : l.alias d = .apart ↔ l.apart d = true := by
  unfold Span.alias
  by_cases h : l.apart d = true
  · simp [h]
  · simp only [h, ite_false, iff_false, Bool.false_eq_true]
    split
    · split
      · split <;> exact fun e => by cases e
      · split <;> exact fun e => by cases e
    · exact fun e => by cases e

/-- After a store to a range with the answer `same`, no byte of the other range is a different one (`MemorySim.store`). -/
theorem Span.alias_same {l d : Span} (h : l.alias d = .same) : l.covers d = true := by
  unfold Span.alias at h
  split at h
  · cases h
  · split at h
    · rename_i c
      split at h
      · rename_i z
        split at h
        · rename_i n
          simp only [Span.covers, c, beq_self_eq_true, Bool.true_and]
          unfold Span.ahead at z
          rw [c.2] at z
          cases e : d.root with
          | none =>
            simp only [e] at z ⊢
            split at z
            · simp only [Option.some.injEq] at z
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              omega
            · cases z
          | some p =>
            obtain ⟨w, q⟩ := p
            simp only [e, Option.some.injEq] at z ⊢
            simp only [decide_eq_true_eq]
            omega
        · cases h
      · split at h <;> cases h
    · cases h

/-! ## Bounds of a register -/

/-- The condition `c` has this value. -/
def MemRel.truth (J : MemRel) (c : Nat) : Option Bool :=
  if rowFact J.bits 1 c = ⟨none, [.one]⟩ then some true
  else if rowFact J.bits 1 c = ⟨none, [.zero]⟩ then some false else none

theorem MemRel.truth_sound {J : MemRel} {s : Regs} (h : ∀ r ∈ J.bits, r.Holds s) {c : Nat} {b : Bool}
    (e : J.truth c = some b) : s 1 c = .val (BitVec.ofBool b) := by
  have f := rowFact_spec h 1 c
  unfold MemRel.truth at e
  have one : ∀ (y : BitVec 1) (x : Bool), y.getLsbD 0 = x → y = BitVec.ofBool x := by
    intro y x g
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have z : i = 0 := by omega
    subst z
    rw [g]; cases x <;> rfl
  split at e
  · rename_i k
    cases e
    rw [k] at f
    obtain ⟨y, ey, hy⟩ := f
    rw [ey, one y true (hy 0 (by omega))]
  · split at e
    · rename_i k
      cases e
      rw [k] at f
      obtain ⟨y, ey, hy⟩ := f
      rw [ey, one y false (hy 0 (by omega))]
    · cases e

/-- The numbers `x` for which the comparison of `x` with the constant `c` has the answer `b`. -/
def Pred.range (p : Pred) (b : Bool) (c w : Nat) : Option (Nat × Nat) :=
  match p, b with
  | .ult, true | .uge, false => some (0, c - 1)
  | .ult, false | .uge, true => some (c, 2 ^ w - 1)
  | .ule, true | .ugt, false => some (0, c)
  | .ule, false | .ugt, true => some (c + 1, 2 ^ w - 1)
  | .eq, true | .ne, false => some (c, c)
  | _, _ => none

theorem Pred.range_sound {p : Pred} {b : Bool} {c w : Nat} {r : Nat × Nat} (h : p.range b c w = some r) {x y : BitVec w}
    (hy : y.toNat = c) (e : compareVal p (.val x) (.val y) = .val (BitVec.ofBool b)) : r.1 ≤ x.toNat ∧ x.toNat ≤ r.2 := by
  have lt := x.isLt
  have inj : ∀ a b : Bool, BitVec.ofBool a = BitVec.ofBool b → a = b := by decide
  cases p <;> cases b <;> simp only [Pred.range, Option.some.injEq, reduceCtorEq] at h <;>
    (subst h
     simp only [compareVal, Value.val.injEq] at e
     have e := inj _ _ e
     simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq,
       bne_eq_false_iff_eq] at e
     first
       | (subst e; exact ⟨by omega, by omega⟩)
       | (dsimp only; omega))

def meet (a : Nat × Nat) (b : Option (Nat × Nat)) : Nat × Nat :=
  match b with
  | none => a
  | some b => (max a.1 b.1, min a.2 b.2)

/-! The forms of an operation that the evidence reads. Each operand is a register. -/

def Expr.asResize {w : Nat} : Expr w → Option (Nat × Bool × Nat)
  | .resize (m := v) signed (.input y) => some (v, signed, y)
  | _ => none

def Expr.asShl {w : Nat} : Expr w → Option (Nat × Nat × Nat)
  | .shl (m := v) (.input y) (.input k) => some (v, y, k)
  | _ => none

def Expr.asAdd {w : Nat} : Expr w → Option (Nat × Nat)
  | .bin .add (.input p) (.input x) => some (p, x)
  | _ => none

/-- A comparison `(result, width, predicate, a, b)`. -/
def Inst.asCmp : Inst → Option (Nat × Nat × Pred × Nat × Nat)
  | ⟨1, d, .cmp (n := v) p (.input a) (.input b)⟩ => some (d, v, p, a, b)
  | _ => none

theorem Expr.asResize_eq {w v y : Nat} {b : Bool} {e : Expr w} (h : e.asResize = some (v, b, y)) :
    e = .resize (m := v) b (.input y) := by
  cases e with
  | resize s a => cases a with
    | input q => cases h; rfl
    | _ => cases h
  | _ => cases h

theorem Expr.asShl_eq {w v y k : Nat} {e : Expr w} (h : e.asShl = some (v, y, k)) :
    e = .shl (m := v) (.input y) (.input k) := by
  cases e with
  | shl a b => cases a with
    | input q => cases b with
      | input r => cases h; rfl
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem Expr.asAdd_eq {w p x : Nat} {e : Expr w} (h : e.asAdd = some (p, x)) : e = .bin .add (.input p) (.input x) := by
  cases e with
  | bin op a b => cases op with
    | add => cases a with
      | input q => cases b with
        | input r => cases h; rfl
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem Inst.asCmp_eq {i : Inst} {d v a b : Nat} {p : Pred} (h : i.asCmp = some (d, v, p, a, b)) :
    i = ⟨1, d, .cmp (n := v) p (.input a) (.input b)⟩ := by
  unfold Inst.asCmp at h
  split at h
  · cases h; rfl
  · cases h

/-- What the old instruction `i` says about the number in `x`. `known` gives bounds of its operands. -/
def MemRel.hint (J : MemRel) (known : Nat → Nat → Nat × Nat) (w x : Nat) (i : Inst) : Option (Nat × Nat) :=
  if i.w = w ∧ i.dst = x then
    match i.e.asResize, i.e.asShl with
    | some (v, signed, y), _ =>
      if v ≤ i.w ∧ (signed = true → (known v y).2 < 2 ^ (v - 1)) then some (known v y) else none
    | none, some (v, y, k) =>
      match resolve J.facts v k with
      | (none, c) => if c % 2 ^ v < i.w ∧ (known i.w y).2 * 2 ^ (c % 2 ^ v) < 2 ^ i.w then
          some ((known i.w y).1 * 2 ^ (c % 2 ^ v), (known i.w y).2 * 2 ^ (c % 2 ^ v)) else none
      | _ => none
    | none, none => none
  else
    match i.asCmp with
    | some (d, v, p, a, b) =>
      if v = w ∧ a = x then
        match resolve J.facts v b, J.truth d with
        | (none, c), some t => p.range t (c % 2 ^ v) w
        | _, _ => none
      else none
    | none => none

/-- The smallest and the largest number that `x` can have. -/
def MemRel.bound (J : MemRel) : Nat → Nat → Nat → Nat × Nat
  | 0, w, x => ((rowFact J.bits w x).low w, (rowFact J.bits w x).high w)
  | n+1, w, x => J.defs.foldl (fun b i => meet b (J.hint (J.bound n) w x i))
      ((rowFact J.bits w x).low w, (rowFact J.bits w x).high w)

def Inside (s : Regs) (w x : Nat) (b : Nat × Nat) : Prop := ∀ v, s w x = .val v → b.1 ≤ v.toNat ∧ v.toNat ≤ b.2

theorem Inside.meet {s : Regs} {w x : Nat} {a : Nat × Nat} {b : Option (Nat × Nat)} (h : Inside s w x a)
    (g : ∀ r, b = some r → Inside s w x r) : Inside s w x (meet a b) := by
  cases b with
  | none => exact h
  | some r =>
    intro v e
    have p := h v e
    have q := g r rfl v e
    exact ⟨Nat.max_le.2 ⟨p.1, q.1⟩, Nat.le_min.2 ⟨p.2, q.2⟩⟩

theorem inside_bits {J : MemRel} {s : Regs} (h : ∀ r ∈ J.bits, r.Holds s) (w x : Nat) :
    Inside s w x ((rowFact J.bits w x).low w, (rowFact J.bits w x).high w) := by
  intro v e
  have f := rowFact_spec h w x
  unfold Fact.Of at f
  split at f
  · rw [e] at f; cases f
  · obtain ⟨b, eb, hb⟩ := f
    rw [e] at eb
    cases eb
    exact hb.range

theorem hint_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    {known : Nat → Nat → Nat × Nat} (hk : ∀ w x, Inside s w x (known w x)) {i : Inst} (hi : i.Stands s) {w x : Nat}
    {r : Nat × Nat} (e : J.hint known w x i = some r) : Inside s w x r := by
  unfold MemRel.hint at e
  split at e
  · rename_i c
    obtain ⟨iw, d, ex⟩ := i
    dsimp only at c e
    obtain ⟨rfl, rfl⟩ := c
    unfold Inst.Stands at hi
    dsimp only at hi
    intro v ev
    rw [ev] at hi
    split at e
    · rename_i u signed y er
      rw [Expr.asResize_eq er] at hi
      split at e
      · rename_i c
        cases e
        obtain ⟨le, sg⟩ := c
        simp only [Expr.eval, Regs.env] at hi
        cases y' : s u y with
        | poison => rw [y'] at hi; cases hi
        | val a =>
          rw [y'] at hi
          have b := hk u y a y'
          have small : a.toNat < 2 ^ iw := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) le)
          have eq : v.toNat = a.toNat := by
            cases signed with
            | false =>
              have hi : (Value.val v : Value iw) = .val (a.setWidth iw) := hi
              cases hi
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
            | true =>
              have hi : (Value.val v : Value iw) = .val (a.signExtend iw) := hi
              cases hi
              have sm := sg rfl
              have m : a.msb = false := by
                rw [BitVec.msb_eq_decide]
                exact decide_eq_false (by omega)
              rw [BitVec.signExtend_eq_setWidth_of_msb_false m, BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
          rw [eq]
          exact b
      · cases e
    · rename_i u y k _ er
      rw [Expr.asShl_eq er] at hi
      split at e
      · rename_i c ec
        split at e
        · rename_i lt
          cases e
          have ck := resolve_spec hf u k
          rw [ec] at ck
          simp only [Expr.eval, Regs.env] at hi
          have ck : s u k = .val (BitVec.ofNat u c) := ck
          rw [ck] at hi
          cases y' : s iw y with
          | poison => rw [y'] at hi; cases hi
          | val a =>
            rw [y'] at hi
            have b := hk iw y a y'
            simp only [shift, BitVec.toNat_ofNat, lt.1, ite_true, Value.val.injEq] at hi
            have eq : v.toNat = a.toNat * 2 ^ (c % 2 ^ u) := by
              rw [hi]
              simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ b.2) lt.2)
            rw [eq]
            exact ⟨Nat.mul_le_mul_right _ b.1, Nat.mul_le_mul_right _ b.2⟩
        · cases e
      · cases e
    · cases e
  · split at e
    · rename_i d u p a b er
      rw [Inst.asCmp_eq er] at hi
      split at e
      · rename_i c
        obtain ⟨rfl, rfl⟩ := c
        split at e
        · rename_i c t ec et
          have tv := J.truth_sound hb et
          have cv := resolve_spec hf u b
          rw [ec] at cv
          have cv : s u b = .val (BitVec.ofNat u c) := cv
          unfold Inst.Stands at hi
          simp only [Expr.eval, Regs.env] at hi
          rw [tv, cv] at hi
          intro v ev
          rw [ev] at hi
          exact Pred.range_sound e (by rw [BitVec.toNat_ofNat]) hi.symm
        · cases e
      · cases e
    · cases e

theorem bound_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    (hd : ∀ i ∈ J.defs, i.Stands s) : ∀ n w x, Inside s w x (J.bound n w x)
  | 0, w, x => inside_bits hb w x
  | n+1, w, x => by
    have ih := bound_sound hf hb hd n
    unfold MemRel.bound
    have go : ∀ (l : List Inst) (b : Nat × Nat), (∀ i ∈ l, i.Stands s) → Inside s w x b →
        Inside s w x (l.foldl (fun b i => meet b (J.hint (J.bound n) w x i)) b) := by
      intro l
      induction l with
      | nil => exact fun b _ h => h
      | cons i l il =>
        intro b hl h
        exact il _ (fun j m => hl j (.tail _ m)) (h.meet fun r e => hint_sound hf hb ih (hl i (.head _)) e)
    exact go J.defs _ hd (inside_bits hb w x)

/-! ## Zones -/

/-- The range around the address space: some offset of the range from the root. The root is not poison. -/
def Span.Near (z : Span) (s : Regs) (st a : Nat) : Prop :=
  st = z.store ∧ ∃ w r v, z.root = some (w, r) ∧ s w r = .val v ∧ ∃ i, i < z.size ∧ a = (v.toNat + z.off + i) % 2 ^ w

theorem Span.Ready.near {l : Span} {g : Nat} {s : Regs} (h : l.Ready g s) (r : l.root.isSome = true) {st a : Nat}
    (x : l.Has s st a) : l.Near s st a := by
  obtain ⟨e, lo, up⟩ := x
  obtain ⟨p, er⟩ := Option.isSome_iff_exists.1 r
  obtain ⟨w, q⟩ := p
  have f := h.1 w q er
  cases v' : s w q with
  | poison => exact absurd v' (h.2.1 w q er)
  | val v =>
    refine ⟨e, w, q, v, er, v', a - l.at s, by omega, ?_⟩
    have at' : l.at s = (v.toNat + l.off) % 2 ^ w := by unfold Span.at; simp only [er, v', num]
    have pos := Nat.two_pow_pos w
    rw [Nat.add_mod, ← at', Nat.mod_eq_of_lt (a := a - l.at s) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem Span.apart_near {l d : Span} (h : l.apart d = true) {s : Regs} {st a : Nat} (x : l.Near s st a)
    (y : d.Near s st a) : False := by
  obtain ⟨xs, w, r, v, er, ev, i, hi, ea⟩ := x
  obtain ⟨ys, w', r', v', er', ev', j, hj, ea'⟩ := y
  simp only [Span.apart, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨same, h⟩
  · exact h (xs.symm.trans ys)
  · rw [er, er'] at same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    rw [ev] at ev'
    cases ev'
    simp only [er, Bool.and_eq_true, decide_eq_true_eq] at h
    have pos := Nat.two_pow_pos w
    have g := gap_at v.toNat l.off d.off (2 ^ w) pos
    change _ = (_ + l.gap d w) % 2 ^ w at g
    rw [Nat.add_mod, g] at ea'
    rw [Nat.add_mod] at ea
    have A := Nat.mod_lt (v.toNat + l.off) pos
    generalize (v.toNat + l.off) % 2 ^ w = A' at *
    generalize l.gap d w = δ at *
    rw [Nat.mod_eq_of_lt (a := i) (by omega)] at ea
    rw [Nat.mod_eq_of_lt (a := j) (by omega)] at ea'
    generalize 2 ^ w = M at *
    have one : (A' + i) % M = if A' + i < M then A' + i else A' + i - M := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have two : ((A' + δ) % M + j) % M = if A' + (δ + j) < M then A' + (δ + j) else A' + (δ + j) - M := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [one] at ea
    rw [two] at ea'
    split at ea <;> split at ea' <;> omega

/-- If the root of the range is a sum, a range with the first operand as root that contains it. -/
def MemRel.widen (J : MemRel) (z : Span) : Option Span :=
  match z.root with
  | none => none
  | some (w, q) => J.defs.findSome? fun i =>
    if i.w = w ∧ i.dst = q then
      match i.e.asAdd with
      | some (p, x) =>
        match resolve J.facts w p with
        | (some p', k) => if (J.bound 3 w x).1 ≤ (J.bound 3 w x).2 then
            some ⟨z.store, some (w, p'), k + (J.bound 3 w x).1 + z.off, (J.bound 3 w x).2 - (J.bound 3 w x).1 + z.size⟩ else none
        | _ => none
      | none => none
    else none

theorem widen_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    (hd : ∀ i ∈ J.defs, i.Stands s) {z y : Span} (e : J.widen z = some y) {st a : Nat} (h : z.Near s st a) : y.Near s st a := by
  obtain ⟨es, w, q, v, er, ev, i, hi, ea⟩ := h
  unfold MemRel.widen at e
  simp only [er] at e
  replace e := List.exists_of_findSome?_eq_some e
  obtain ⟨⟨iw, d, ex⟩, m, e⟩ := e
  split at e
  · rename_i c
    dsimp only at c
    obtain ⟨rfl, rfl⟩ := c
    have st' := hd _ m
    unfold Inst.Stands at st'
    dsimp only at st' e
    split at e
    · rename_i p x ea'
      rw [Expr.asAdd_eq ea'] at st'
      split at e
      · rename_i p' k er'
        split at e
        · cases e
          have rp := resolve_spec hf iw p
          rw [er'] at rp
          have rp : s iw p = plus (s iw p') k := rp
          have sum : s iw d = Op.add.eval (s iw p) (s iw x) := st'
          rw [ev, rp] at sum
          cases vp : s iw p' with
          | poison => rw [vp] at sum; cases sum
          | val b =>
            cases vx : s iw x with
            | poison => rw [vp, vx] at sum; cases sum
            | val c =>
              rw [vp, vx] at sum
              have sum : (Value.val v : Value iw) = .val (b + BitVec.ofNat iw k + c) := sum
              cases sum
              have bd := bound_sound hf hb hd 3 iw x c vx
              generalize J.bound 3 iw x = B at *
              refine ⟨es, iw, p', b, rfl, vp, c.toNat - B.1 + i, by dsimp only; omega, ?_⟩
              rw [ea]
              dsimp only
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [show b.toNat + (k + B.1 + z.off) + (c.toNat - B.1 + i) = b.toNat + k + c.toNat + (z.off + i) by omega]
              rw [Nat.add_assoc _ z.off i, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [Nat.add_assoc _ c.toNat, Nat.add_mod _ (c.toNat + _), Nat.mod_mod, Nat.add_mod b.toNat, Nat.mod_mod,
                ← Nat.add_mod b.toNat, ← Nat.add_mod, ← Nat.add_assoc]
        · cases e
      · cases e
    · cases e
  · cases e

/-- The range itself, and larger ranges with an earlier root. -/
def MemRel.zones (J : MemRel) : Nat → Span → List Span
  | 0, z => [z]
  | n+1, z => z :: match J.widen z with
    | some y => J.zones n y
    | none => []

theorem zones_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    (hd : ∀ i ∈ J.defs, i.Stands s) {st a : Nat} : ∀ n z, z.Near s st a → ∀ y ∈ J.zones n z, y.Near s st a
  | 0, z, h, y, m => by
    simp only [MemRel.zones, List.mem_singleton] at m
    subst m; exact h
  | n+1, z, h, y, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact h
    · split at m
      · rename_i x ex
        exact zones_sound hf hb hd n x (widen_sound hf hb hd ex h) y m
      · cases m

/-! ## Evidence -/

/-- The path has compared the registers `p` and `q`, and they are different. -/
def MemRel.distinct (J : MemRel) (w p q : Nat) : Bool := J.defs.any fun i =>
  match i.asCmp with
  | some (d, v, r, a, b) =>
    v == w && (resolve J.facts v a == (some p, 0) && resolve J.facts v b == (some q, 0) ||
      resolve J.facts v a == (some q, 0) && resolve J.facts v b == (some p, 0)) &&
      (r == .ne && J.truth d == some true || r == .eq && J.truth d == some false)
  | none => false

theorem distinct_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    (hd : ∀ i ∈ J.defs, i.Stands s) {w p q : Nat} (e : J.distinct w p q = true) {x y : BitVec w} (hx : s w p = .val x)
    (hy : s w q = .val y) : x ≠ y := by
  simp only [MemRel.distinct, List.any_eq_true] at e
  obtain ⟨i, m, e⟩ := e
  have st := hd i m
  split at e
  · rename_i d v r a b er
    rw [Inst.asCmp_eq er] at st
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl, reg⟩, ans⟩ := e
    unfold Inst.Stands at st
    simp only [Expr.eval, Regs.env] at st
    have va := resolve_spec hf v a
    have vb := resolve_spec hf v b
    have ne : ∀ {x y : BitVec v}, s 1 d = compareVal r (.val x) (.val y) → x ≠ y := by
      intro x y h g
      subst g
      rcases ans with ⟨rfl, t⟩ | ⟨rfl, t⟩
      · rw [J.truth_sound hb t] at h
        simp [compareVal] at h
      · rw [J.truth_sound hb t] at h
        simp [compareVal] at h
    rcases reg with ⟨ra, rb⟩ | ⟨ra, rb⟩
    · rw [ra] at va
      rw [rb] at vb
      simp only [rootValue, plus_zero] at va vb
      rw [va, vb, hx, hy] at st
      exact ne st
    · rw [ra] at va
      rw [rb] at vb
      simp only [rootValue, plus_zero] at va vb
      rw [va, vb, hx, hy] at st
      exact fun g => ne st g.symm
  · cases e

/-- The kernel accepts the two ranges as ranges without a common byte. -/
def MemRel.evidence (J : MemRel) (x : Apart) : Bool :=
  (x.l.root.isSome && x.d.root.isSome && (J.zones 3 x.l).any fun l => (J.zones 3 x.d).any fun d => l.apart d) ||
  (match x.l.root, x.d.root with
    | some (w, p), some (v, q) => w == v && J.distinct w p q && x.l.off % 2 ^ w == x.d.off % 2 ^ w && x.la == x.da &&
        decide (x.l.size ≤ x.la) && decide (x.d.size ≤ x.la)
    | _, _ => false)

theorem multiples {a b g i j : Nat} (ha : a % g = 0) (hb : b % g = 0) (hi : i < g) (hj : j < g) (e : a + i = b + j) :
    a = b := by
  have pos : 0 < g := by omega
  have p : (a + i) % g = i := by rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have q : (b + j) % g = j := by rw [Nat.add_mod, hb, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  rw [e, q] at p
  omega

theorem evidence_sound {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) (hb : ∀ r ∈ J.bits, r.Holds s)
    (hd : ∀ i ∈ J.defs, i.Stands s) {x : Apart} (e : J.evidence x = true) : x.Holds s := by
  intro hl hr st a xl xd
  simp only [MemRel.evidence, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at e
  rcases e with ⟨⟨rl, rd⟩, l, ml, d, md, ap⟩ | e
  · exact Span.apart_near ap (zones_sound hf hb hd 3 _ (hl.near rl xl) l ml) (zones_sound hf hb hd 3 _ (hr.near rd xd) d md)
  · split at e
    · rename_i w p v q el ed
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
      obtain ⟨⟨⟨⟨⟨rfl, ne⟩, off⟩, al⟩, sl⟩, sd⟩ := e
      cases vp : s w p with
      | poison => exact hl.2.1 w p el vp
      | val y =>
        cases vq : s w q with
        | poison => exact hr.2.1 w q ed vq
        | val z =>
          have diff := distinct_sound hf hb hd ne vp vq
          have al1 := hl.2.2
          have al2 := hr.2.2
          rw [← al] at al2
          obtain ⟨_, lo, up⟩ := xl
          obtain ⟨_, lo', up'⟩ := xd
          have same := multiples al1 al2 (i := a - x.l.at s) (j := a - x.d.at s) (by omega) (by omega) (by omega)
          have a1 : x.l.at s = (y.toNat + x.l.off) % 2 ^ w := by unfold Span.at; simp only [el, vp, num]
          have a2 : x.d.at s = (z.toNat + x.d.off) % 2 ^ w := by unfold Span.at; simp only [ed, vq, num]
          rw [a1, a2, Nat.add_mod, Nat.add_mod z.toNat, off] at same
          apply diff
          apply BitVec.eq_of_toNat_eq
          have ly := y.isLt
          have lz := z.isLt
          rw [Nat.mod_eq_of_lt ly, Nat.mod_eq_of_lt lz] at same
          have o := Nat.mod_lt x.d.off (Nat.two_pow_pos w)
          generalize x.d.off % 2 ^ w = O at *
          generalize 2 ^ w = M at *
          have f : ∀ n, n < M → (n + O) % M = if n + O < M then n + O else n + O - M := by
            intro n hn
            split
            · exact Nat.mod_eq_of_lt (by omega)
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [f _ ly, f _ lz] at same
          split at same <;> split at same <;> omega
    · cases e

/-! ## A value from the bytes of several stores -/

/-- The byte `j` of `l` is the byte with this index of `d`. -/
def Span.index (l d : Span) (j : Nat) : Nat :=
  match l.root with
  | none => l.off + j - d.off
  | some (w, _) => (l.off + j + (2 ^ w - d.off % 2 ^ w)) % 2 ^ w

/-- The byte `j` of the range is the byte of significance `q` of a stored register, and `f` is the fact of the register. -/
def MemRel.byteAt (J : MemRel) (l : Span) (j : Nat) : Option (Fact × Nat) := J.parts.findSome? fun p =>
  let k := l.index p.span j
  if p.span.store = l.store ∧ p.span.root = l.root ∧ (l.root = none → p.span.off ≤ l.off + j) ∧ k ∈ p.keep ∧ k < p.span.size ∧
      8 * slot p.big p.span.size k + 8 ≤ p.w ∧ (rowFact J.bits p.w p.v).fits p.w = true then
    some (rowFact J.bits p.w p.v, slot p.big p.span.size k) else none

theorem byteAt_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {l : Span} (fits : l.Fits s)
    {j : Nat} (hj : j < l.size) {f : Fact} {q : Nat} (e : J.byteAt l j = some (f, q)) :
    ∃ w, ∃ x : Value w, f.Of s x ∧ mo.bytes l.store (l.at s + j) = byteOf x q ∧ 8 * q + 8 ≤ w ∧ f.fits w = true := by
  replace e := List.exists_of_findSome?_eq_some e
  obtain ⟨p, m, e⟩ := e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨es, er, low, kk, lt, wd, ft⟩ := c
    cases e
    obtain ⟨pf, pb⟩ := h.parts p m
    refine ⟨p.w, s p.w p.v, rowFact_spec h.bits _ _, ?_, wd, ft⟩
    have b := pb _ kk lt
    rw [← b, es]
    congr 1
    unfold Span.Fits at pf fits
    unfold Span.at at *
    unfold Span.index at lt ⊢
    rw [er] at pf ⊢
    cases r : l.root with
    | none =>
      simp only [r] at low lt ⊢
      have := low trivial
      omega
    | some w' =>
      obtain ⟨w, r'⟩ := w'
      have f1 := pf w r' r
      have f2 := fits w r' r
      simp only [r] at f1 f2 lt ⊢
      have pos := Nat.two_pow_pos w
      have g := gap_at (num (s w r')) p.span.off (l.off + j) (2 ^ w) pos
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)] at g
      rw [g]
      exact Nat.mod_eq_of_lt (by omega)
  · cases e

theorem joinBytes_defined : ∀ {bs : List (Value 8)}, (∀ b ∈ bs, b ≠ .poison) → ∃ N, joinBytes bs = some N
  | [], _ => ⟨0, rfl⟩
  | b :: bs, h => by
    obtain ⟨N, e⟩ := joinBytes_defined fun b m => h b (.tail _ m)
    cases b with
    | poison => exact absurd rfl (h _ (.head _))
    | val x => exact ⟨x.toNat + 256 * N, by rw [joinBytes, e]⟩

theorem joinBytes_bits : ∀ {bs : List (Value 8)} {N : Nat}, joinBytes bs = some N → ∀ {i : Nat} {x : BitVec 8},
    bs[i]? = some (.val x) → ∀ t, t < 8 → N.testBit (8 * i + t) = x.getLsbD t
  | [], _, _, i, x, m, _, _ => by simp at m
  | b :: bs, N, h, i, x, m, t, ht => by
    rw [joinBytes] at h
    cases e : joinBytes bs with
    | none => rw [e] at h; cases h
    | some M =>
      rw [e] at h
      cases b with
      | poison => cases h
      | val y =>
        simp only [Option.some.injEq] at h
        subst h
        have ly := y.isLt
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Value.val.injEq] at m
          subst m
          have p : (y.toNat + 256 * M) % 2 ^ 8 = y.toNat := by omega
          rw [Nat.mul_zero, Nat.zero_add]
          show _ = y.toNat.testBit t
          rw [← p, Nat.testBit_mod_two_pow, p]
          simp [ht]
        | succ i =>
          simp only [List.getElem?_cons_succ] at m
          have ih := joinBytes_bits e m t ht
          have q : (y.toNat + 256 * M) / 2 ^ 8 = M := by omega
          rw [← ih, ← q, Nat.testBit_div_two_pow, q]
          congr 1
          omega

theorem byteOf_bits {w : Nat} (v : BitVec w) (q t : Nat) (ht : t < 8) :
    (BitVec.ofNat 8 (v.toNat / 256 ^ q)).getLsbD t = v.getLsbD (8 * q + t) := by
  have e : (256 : Nat) ^ q = 2 ^ (8 * q) := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [BitVec.getLsbD_ofNat, e, Nat.testBit_div_two_pow, Nat.add_comm t]
  simp only [ht, decide_true, Bool.true_and]
  rfl

def everyByte (f : Nat → Option (Fact × Nat)) : List Nat → Option (List (Fact × Nat))
  | [] => some []
  | i :: l => match f i, everyByte f l with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem everyByte_get {f : Nat → Option (Fact × Nat)} : ∀ {l : List Nat} {xs : List (Fact × Nat)}, everyByte f l = some xs →
    xs.length = l.length ∧ ∀ (k i : Nat), l[k]? = some i → ∃ x, xs[k]? = some x ∧ f i = some x
  | [], xs, h => by cases h; exact ⟨rfl, fun k i e => by simp at e⟩
  | a :: l, xs, h => by
    rw [everyByte] at h
    split at h
    · rename_i x ys ex ey
      cases h
      obtain ⟨n, g⟩ := everyByte_get ey
      refine ⟨by simp [n], fun k i e => ?_⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨x, rfl, ex⟩
      | succ k => simp only [List.getElem?_cons_succ] at e ⊢; exact g k i e
    · cases h

/-- The fact of a load of the range, if each byte comes from a stored register and at most one root is there. -/
def MemRel.joined (J : MemRel) (l : Span) (big : Bool) (w : Nat) : Option Fact :=
  if w = 8 * l.size then
    match everyByte (fun i => J.byteAt l (slot big l.size i)) (List.range l.size) with
    | none => none
    | some xs =>
      let root := xs.findSome? fun x => x.1.root
      if xs.all (fun x => decide (x.1.root = none ∨ x.1.root = root)) then
        some (.make root w fun b => match xs[b / 8]? with
          | some (f, q) => f.bit (8 * q + b % 8)
          | none => .any)
      else none
  else none

theorem joined_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {l : Span} (fits : l.Fits s)
    {big : Bool} {w : Nat} {f : Fact} (e : J.joined l big w = some f) : f.Of s (mo.load l.store (l.at s) l.size big w) := by
  unfold MemRel.joined at e
  split at e
  · rename_i wd
    split at e
    · cases e
    · rename_i xs ex
      dsimp only at e
      split at e
      · rename_i roots
        cases e
        obtain ⟨len, get⟩ := everyByte_get ex
        simp only [List.length_range] at len
        simp only [List.all_eq_true, decide_eq_true_eq] at roots
        have byte : ∀ i, i < l.size → ∃ g q v, ∃ x : Value v, xs[i]? = some (g, q) ∧ g.Of s x ∧
            mo.bytes l.store (l.at s + slot big l.size i) = byteOf x q ∧ 8 * q + 8 ≤ v ∧ g.fits v = true := by
          intro i hi
          obtain ⟨⟨g, q⟩, eg, eb⟩ := get i i (by simp [hi])
          obtain ⟨v, x, a, b, c, d⟩ := byteAt_sound h fits (slot_lt hi) eb
          exact ⟨g, q, v, x, eg, a, b, c, d⟩
        generalize er : (xs.findSome? fun x => x.1.root) = root at roots ⊢
        unfold MemoryState.load
        generalize eb : ((List.range l.size).map fun i => mo.bytes l.store (l.at s + slot big l.size i)) = bs
        have bget : ∀ i, i < l.size → bs[i]? = some (mo.bytes l.store (l.at s + slot big l.size i)) := by
          intro i hi; rw [← eb]; simp [hi]
        unfold Fact.Of
        cases src : (Fact.make root w fun b => match xs[b / 8]? with
          | some (f, q) => f.bit (8 * q + b % 8)
          | none => .any).source s with
        | none =>
          -- The root is poison, and one byte comes from it.
          have hr : root ≠ none := by rintro rfl; simp [Fact.source, Fact.make] at src
          cases root with
          | none => exact absurd rfl hr
          | some R =>
            obtain ⟨⟨g, q⟩, mg, eg⟩ := List.exists_of_findSome?_eq_some er
            obtain ⟨i, hi, gi⟩ := List.getElem_of_mem mg
            obtain ⟨g', q', v, x, e1, o, b, _, _⟩ := byte i (by omega)
            rw [List.getElem?_eq_getElem hi, gi] at e1
            cases e1
            have gs : g.source s = none := by rw [← src]; simp only [Fact.source, Fact.make, show g.root = some R from eg]
            unfold Fact.Of at o
            rw [gs] at o
            subst o
            have p : Value.poison ∈ bs := by
              refine List.mem_of_getElem? (i := i) ?_
              rw [bget i (by omega), b]; rfl
            rw [joinBytes_none p]
        | some bits =>
          have val : ∀ i, i < l.size → ∃ g q, xs[i]? = some (g, q) ∧ ∃ y : BitVec 8, bs[i]? = some (.val y) ∧
              ∀ t, t < 8 → (g.bit (8 * q + t)).Is (y.getLsbD t) bits := by
            intro i hi
            obtain ⟨g, q, v, x, e1, o, b, wide, ft⟩ := byte i hi
            refine ⟨g, q, e1, ?_⟩
            have some' : ∃ a : BitVec v, x = .val a ∧ g.Bits bits a := by
              rcases roots (g, q) (List.mem_of_getElem? e1) with r | r
              · dsimp only at r
                unfold Fact.Of at o
                have gs : g.source s = some fun _ => false := by simp only [Fact.source, r]
                rw [gs] at o
                obtain ⟨a, ea, ha⟩ := o
                exact ⟨a, ea, ha.free ft r⟩
              · dsimp only at r
                unfold Fact.Of at o
                have gs : g.source s = some bits := by rw [← src]; simp only [Fact.source, Fact.make, r]
                rw [gs] at o
                exact o
            obtain ⟨a, rfl, ha⟩ := some'
            refine ⟨BitVec.ofNat 8 (a.toNat / 256 ^ q), by rw [bget i hi, b]; rfl, fun t ht => ?_⟩
            rw [byteOf_bits a q t ht]
            exact ha _ (by omega)
          have len' : bs.length = l.size := by rw [← eb]; simp
          obtain ⟨N, eN⟩ : ∃ N, joinBytes bs = some N := by
            apply joinBytes_defined
            intro b m
            obtain ⟨i, hi, gi⟩ := List.getElem_of_mem m
            obtain ⟨_, _, _, y, ey, _⟩ := val i (by omega)
            rw [List.getElem?_eq_getElem hi, gi] at ey
            cases ey
            exact fun z => by cases z
          rw [eN]
          refine ⟨_, rfl, fun i hi => ?_⟩
          rw [Fact.bit_make hi, BitVec.getLsbD_ofNat]
          obtain ⟨g, q, e1, y, ey, hy⟩ := val (i / 8) (by omega)
          have t := joinBytes_bits eN ey (i % 8) (Nat.mod_lt _ (by omega))
          rw [show 8 * (i / 8) + i % 8 = i by omega] at t
          simp only [hi, decide_true, Bool.true_and, e1, t]
          exact hy _ (Nat.mod_lt _ (by omega))
      · cases e
  · cases e

/-- The register of the row is the result of a load, and the bytes of the stores give this fact. -/
def MemRel.gathered (J : MemRel) (r : Row) : Bool := J.held.any fun h =>
  h.w == r.w && h.v == r.q && J.done.any (fun g => g.locate J.facts == some h.span) && J.joined h.span h.big h.w == some r.f

theorem gathered_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {r : Row}
    (e : J.gathered r = true) : r.Holds s := by
  simp only [MemRel.gathered, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨hs, hb, hw, hv, hx⟩, m, ⟨⟨rfl, rfl⟩, g, mg, el⟩, j⟩ := e
  obtain ⟨_, c, _⟩ := h.done g mg
  have fits := (MemoryEffect.locate_ready el h.facts c).1
  have v := (h.held _ m).1
  have o := joined_sound h fits j
  dsimp only at v o ⊢
  rw [v] at o
  exact o

/-! ## The rule -/

/-- Each new fact of `J'` has evidence in `J`. -/
def MemRel.learns (J J' : MemRel) : Bool :=
  J.implies { J' with bits := [], aparts := [] } && J'.bits.all (fun r => decide (r ∈ J.bits) || J.gathered r) &&
    J'.aparts.all (fun x => decide (x ∈ J.aparts) || J.evidence x)

/-- **No instruction runs.** The relation gets facts that follow from the facts that it has. -/
theorem MemorySim.learn {D : Rel} {J J' : MemRel} (ok : J.learns J' = true) : MemorySim D J [] [] D J' := by
  simp only [MemRel.learns, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨im, rows⟩, far⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  have base := hj.weaken im
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, hd, base.access, base.facts, base.held, base.bytes, base.done, base.defs,
    fun r m => ?_, base.parts, fun x m => ?_⟩
  · rcases rows r m with g | g
    · exact hj.bits r g
    · exact gathered_sound hj g
  · rcases far x m with g | g
    · exact hj.aparts x g
    · exact evidence_sound hj.facts hj.bits hj.defs g

end GMIR
