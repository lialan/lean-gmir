import GMIR.MemoryOrigin
import GMIR.Flags

/-!
Accesses with other sizes on the new side (Phase 2.8, C3): merged and divided loads and stores, and forwarding of a
part of a stored value.

The rule `MemorySim.weave` runs a list of new instructions and no old one. Each new access needs

* a permission of an old access that ran, for each of its bytes. So no byte is read or written that the old side has
  not used in the same way, also not a gap between two ranges;
* an alignment that follows from an old access with the same root;
* a range that does not go around the end of the address space. The ranges of the old accesses do not show this: two
  bytes can be the last and the first byte. The evidence is one old access that contains the range, or an aligned
  block that contains it.

A new store that writes the bytes of the old memory makes them equal. Each other new store makes its range dirty.

| Rule | Old | New | Use |
|---|---|---|---|
| `MemorySim.split` | nothing | nothing | a dirty range becomes its bytes, so that several stores can cover it |
| `MemorySim.weave` | nothing | accesses, operations | the old side has used all bytes already |
-/

namespace GMIR
open RegionCore

/-! ## The registers of the new side -/

/-- What is known about a register that a new instruction wrote: a root of the old side plus a constant, and the bits. -/
structure Fresh where
  w : Nat
  q : Nat
  root : Option (Option Nat × Nat)
  bits : Option Weave

def Fresh.is (w q : Nat) (k : Fresh) : Bool := k.w == w && k.q == q

/-- The old register that a new register stands for. -/
def Rel.partner (D : Rel) (w q : Nat) : Option Nat := D.pairs.findSome? fun p => if p.1 = w ∧ p.2.2 = q then some p.2.1 else none

theorem Rel.partner_sound {D : Rel} {so sn : Regs} (h : D.Holds so sn) {w q a : Nat} (e : D.partner w q = some a) :
    GMIR.Refines (so w a) (sn w q) := by
  obtain ⟨⟨v, x, y⟩, m, e'⟩ := List.exists_of_findSome?_eq_some e
  dsimp only at e'
  split at e'
  · rename_i c
    obtain ⟨rfl, rfl⟩ := c
    cases e'
    exact h.pairs _ _ _ m
  · cases e'

def rootAt (D : Rel) (J : MemRel) (E : List Fresh) (w q : Nat) : Option (Option Nat × Nat) :=
  match E.find? (Fresh.is w q) with
  | some k => k.root
  | none => (D.partner w q).map (resolve J.facts w)

def bitsAt (D : Rel) (J : MemRel) (n : Nat) (E : List Fresh) (w q : Nat) : Option Weave :=
  match E.find? (Fresh.is w q) with
  | some k => k.bits
  | none => (D.partner w q).map (J.weave n w)

/-- `sn` is the state before the first new instruction, and `t` the state now. -/
structure Known (E : List Fresh) (so sn t : Regs) : Prop where
  keep : ∀ w q, E.find? (Fresh.is w q) = none → t w q = sn w q
  root : ∀ w q k, E.find? (Fresh.is w q) = some k → ∀ r, k.root = some r → ∀ v, rootValue so w r = .val v → t w q = .val v
  bits : ∀ w q k, E.find? (Fresh.is w q) = some k → ∀ f, k.bits = some f → f.Down so (t w q)

theorem Known.start (so sn : Regs) : Known [] so sn sn :=
  ⟨fun _ _ _ => rfl, fun _ _ _ e => (nomatch e), fun _ _ _ e => (nomatch e)⟩

theorem Known.push {E : List Fresh} {so sn t : Regs} (h : Known E so sn t) {w q : Nat} {x : Value w}
    {r : Option (Option Nat × Nat)} {f : Option Weave} (hr : ∀ a, r = some a → ∀ v, rootValue so w a = .val v → x = .val v)
    (hf : ∀ g, f = some g → g.Down so x) : Known (⟨w, q, r, f⟩ :: E) so sn (t.set w q x) := by
  have other : ∀ v p, Fresh.is v p ⟨w, q, r, f⟩ = false → (t.set w q x) v p = t v p := fun v p e => by
    refine Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ?_
    subst a b
    simp [Fresh.is] at e
  have same : ∀ v p, Fresh.is v p ⟨w, q, r, f⟩ = true → v = w ∧ p = q := fun v p e => by
    simp only [Fresh.is, Bool.and_eq_true, beq_iff_eq] at e
    exact ⟨e.1.symm, e.2.symm⟩
  refine ⟨fun v p e => ?_, fun v p k e => ?_, fun v p k e => ?_⟩
  all_goals rw [List.find?_cons] at e; split at e
  · cases e
  · rename_i c; rw [other v p c]; exact h.keep v p e
  · rename_i c
    cases e
    obtain ⟨rfl, rfl⟩ := same v p c
    intro a ea u hu
    rw [Regs.set_same]
    exact hr a ea u hu
  · rename_i c; rw [other v p c]; exact h.root v p k e
  · rename_i c
    cases e
    obtain ⟨rfl, rfl⟩ := same v p c
    intro g eg
    rw [Regs.set_same]
    exact hf g eg
  · rename_i c; rw [other v p c]; exact h.bits v p k e

theorem rootAt_sound {D : Rel} {J : MemRel} {E : List Fresh} {so sn t : Regs} (hd : D.Holds so sn)
    (hf : ∀ f ∈ J.facts, f.Holds so) (h : Known E so sn t) {w q : Nat} {r : Option Nat × Nat} (e : rootAt D J E w q = some r)
    {v : BitVec w} (hv : rootValue so w r = .val v) : t w q = .val v := by
  unfold rootAt at e
  split at e
  · rename_i k ek
    exact h.root w q k ek r e v hv
  · rename_i no
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [h.keep w q no]
    have p := D.partner_sound hd ea
    rw [resolve_spec hf w a, hv] at p
    exact p.eq_of_val

theorem bitsAt_sound {D : Rel} {J : MemRel} {E : List Fresh} {so sn t : Regs} (hd : D.Holds so sn)
    {mo mn : MemoryState} (hj : J.Holds so mo mn) (h : Known E so sn t) {n w q : Nat} {f : Weave}
    (e : bitsAt D J n E w q = some f) : f.Down so (t w q) := by
  unfold bitsAt at e
  split at e
  · rename_i k ek
    exact h.bits w q k ek f e
  · rename_i no
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [h.keep w q no]
    intro live
    obtain ⟨b, eb, hb'⟩ := MemRel.weave_of hj false n w a live
    have p := D.partner_sound hd ea
    rw [eb] at p
    exact ⟨b, p.eq_of_val, hb'⟩

/-- The root and the constant of an operation, as `Inst.root`. -/
def Expr.root (look : Nat → Nat → Option (Option Nat × Nat)) : {w : Nat} → Expr w → Option (Option Nat × Nat)
  | _, .lit x => some (none, x.toNat)
  | w, .input p => look w p
  | w, .bin .add (.input p) (.lit x) => (look w p).map fun r => (r.1, r.2 + x.toNat)
  | w, .bin .add (.input p) (.input c) =>
    match look w p, look w c with
    | some r, some (none, k) => some (r.1, r.2 + k)
    | _, _ => none
  | _, _ => none

theorem Expr.root_sound {look : Nat → Nat → Option (Option Nat × Nat)} {so t : Regs}
    (ok : ∀ w q r, look w q = some r → ∀ v, rootValue so w r = .val v → t w q = .val v) {w : Nat} {e : Expr w}
    {r : Option Nat × Nat} (h : e.root look = some r) {v : BitVec w} (hv : rootValue so w r = .val v) :
    e.eval t.env = .val v := by
  -- The value of a sum gives the value of its first operand.
  have step : ∀ (a : Option Nat × Nat) (k : Nat), rootValue so w (a.1, a.2 + k) = .val v →
      ∃ u, rootValue so w a = .val u ∧ plus (.val u) k = .val v := by
    intro a k e
    rw [← rootValue_plus so w a k] at e
    cases c : rootValue so w a with
    | poison => rw [c] at e; cases e
    | val u => rw [c] at e; exact ⟨u, rfl, e⟩
  unfold Expr.root at h
  split at h
  · cases h
    simp only [rootValue, constVal, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hv
    exact hv
  · exact ok _ _ _ h v hv
  · rename_i p x
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨u, hu, pl⟩ := step a x.toNat hv
    show Op.add.eval (t _ p) (.val x) = _
    have c : (Value.val x : Value _) = constVal _ x.toNat := by simp [constVal]
    rw [ok _ p a ea u hu, c, add_const, pl]
  · rename_i p c
    split at h
    · rename_i a k ea ec
      cases h
      obtain ⟨u, hu, pl⟩ := step a k hv
      show Op.add.eval (t _ p) (t _ c) = _
      rw [ok _ p a ea u hu, ok _ c (none, k) ec (BitVec.ofNat _ k) rfl]
      show Op.add.eval (.val u) (constVal _ k) = _
      rw [add_const, pl]
    · cases h
  · cases h

/-! ## Accesses of the new side -/

/-- The root of the address and the range, in the registers of the old side. As `MemoryEffect.locate`. -/
def MemoryEffect.spot (e : MemoryEffect) (look : Nat → Nat → Option (Option Nat × Nat)) : Option ((Option Nat × Nat) × Span) :=
  match look e.aw e.addr with
  | none => none
  | some r =>
    match e.place with
    | .space n => some (r, ⟨(Place.space n).store, r.1.map fun p => (e.aw, p),
        match r.1 with
        | none => r.2 % 2 ^ e.aw
        | some _ => r.2, e.size⟩)
    | .frame k b =>
      match look e.aw b with
      | none => none
      | some o => if r.1 = o.1 then some (r, ⟨16 + k, none, (r.2 + (2 ^ e.aw - o.2 % 2 ^ e.aw)) % 2 ^ e.aw, e.size⟩) else none

theorem MemoryEffect.spot_cell {e : MemoryEffect} {look : Nat → Nat → Option (Option Nat × Nat)} {so t : Regs}
    (ok : ∀ w q r, look w q = some r → ∀ v, rootValue so w r = .val v → t w q = .val v)
    {r : Option Nat × Nat} {l : Span} (h : e.spot look = some (r, l)) {v : BitVec e.aw} (hv : rootValue so e.aw r = .val v)
    (al : v.toNat % e.align = 0) (fit : v.toNat + e.size ≤ 2 ^ e.aw) :
    e.cell t = some (l.at so) ∧ l.store = e.place.store ∧ l.size = e.size ∧ l.Fits so := by
  unfold MemoryEffect.spot at h
  split at h
  · cases h
  · rename_i r' er
    have addr : r = r' → t e.aw e.addr = .val v := fun c => ok _ _ _ er v (by rw [← c]; exact hv)
    unfold MemoryEffect.cell
    split at h
    · rename_i n p
      cases h
      rw [addr rfl]
      simp only [al, fit, and_self, ite_true, p]
      obtain ⟨q, k⟩ := r
      cases q with
      | none =>
        simp only [rootValue, constVal, Value.val.injEq] at hv
        refine ⟨?_, trivial, trivial, fun w r c => by simp at c⟩
        simp only [Span.at, Option.map_none]
        rw [← hv, BitVec.toNat_ofNat]
      | some q =>
        have nv := plus_num (show plus (so e.aw q) k = .val v from hv)
        have at' : (Span.mk (Place.space n).store (some (e.aw, q)) k e.size).at so = v.toNat := nv.symm
        refine ⟨by simp only [Option.map_some]; rw [at'], trivial, trivial, fun w r c => ?_⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at c
        rw [← c.1]
        show (Span.mk (Place.space n).store (some (e.aw, q)) k e.size).at so + e.size ≤ _
        rw [at']
        exact fit
    · rename_i k b p
      split at h
      · cases h
      · rename_i o eo
        split at h
        · rename_i same
          cases h
          rw [addr rfl]
          have base : ∃ c, rootValue so e.aw o = .val c := by
            cases eo : rootValue so e.aw o with
            | val c => exact ⟨c, rfl⟩
            | poison =>
              have z : rootValue so e.aw (o.1, r.2) = .poison := rootValue_poison (j := o.2) (r := o.1) eo
              rw [← same] at z
              rw [z] at hv
              cases hv
          obtain ⟨c, hc⟩ := base
          simp only [al, fit, and_self, ite_true, p, ok _ _ _ eo c hc]
          refine ⟨?_, rfl, trivial, fun w r c => by cases c⟩
          show some (v - c).toNat = some _
          rw [sub_roots so r.1 r.2 o.2 hv (by rw [same]; exact hc)]
          rfl
        · cases h

/-- The distance from the constant `k` to the constant `j`. -/
def between (w k j : Nat) : Nat := (j + (2 ^ w - k % 2 ^ w)) % 2 ^ w

/-- An old access with the same root. -/
def MemRel.beside (J : MemRel) (e : MemoryEffect) (r : Option Nat × Nat) (p : MemoryEffect → Nat → Bool) : Bool :=
  J.done.any fun g => g.aw == e.aw && (resolve J.facts g.aw g.addr).1 == r.1 && p g (between e.aw (resolve J.facts g.aw g.addr).2 r.2)

/-- An old access shows that the address has the alignment, and an old access shows that the range does not wrap. -/
def MemRel.steady (J : MemRel) (e : MemoryEffect) (r : Option Nat × Nat) : Bool :=
  (J.beside e r fun g d => g.align % e.align == 0 && d % e.align == 0 && 2 ^ e.aw % e.align == 0) &&
  J.beside e r fun g d => decide (d + e.size ≤ g.size) ||
    2 ^ e.aw % g.align == 0 && decide (d % g.align + e.size ≤ g.align)

theorem MemRel.beside_sound {J : MemRel} {so : Regs} {mo : MemoryState} (hf : ∀ f ∈ J.facts, f.Holds so)
    (hg : ∀ g ∈ J.done, g.Runs so mo) {e : MemoryEffect} {r : Option Nat × Nat} {p : MemoryEffect → Nat → Bool}
    (ok : J.beside e r p = true) : ∃ g ∈ J.done, ∃ d, p g d = true ∧ ∃ u : Nat, ∃ v : BitVec e.aw,
      rootValue so e.aw r = .val v ∧ v.toNat = (u + d) % 2 ^ e.aw ∧ u % g.align = 0 ∧ u + g.size ≤ 2 ^ e.aw := by
  simp only [MemRel.beside, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨g, m, ⟨ea, er⟩, pr⟩ := ok
  obtain ⟨a, c, _⟩ := hg g m
  obtain ⟨x, ex, al, fit, _⟩ := g.cell_some c
  have rv := resolve_spec hf g.aw g.addr
  rw [ex] at rv
  refine ⟨g, m, _, pr, x.toNat, ?_⟩
  clear pr c
  generalize resolve J.facts g.aw g.addr = q at *
  obtain ⟨q, k⟩ := q
  obtain ⟨r, j⟩ := r
  dsimp only at er ⊢
  subst er
  generalize g.aw = w at *
  subst ea
  have some' : ∃ v, rootValue so e.aw (q, j) = .val v := by
    cases z : rootValue so e.aw (q, j) with
    | val v => exact ⟨v, rfl⟩
    | poison => rw [rootValue_poison (k := k) z] at rv; cases rv
  obtain ⟨v, hv⟩ := some'
  refine ⟨v, hv, ?_, al, fit⟩
  have d := sub_roots so q j k hv rv.symm
  unfold between
  rw [← d]
  have : v = x + (v - x) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  conv => lhs; rw [this]
  rw [BitVec.toNat_add]

theorem MemRel.steady_sound {J : MemRel} {so : Regs} {mo : MemoryState} (hf : ∀ f ∈ J.facts, f.Holds so)
    (hg : ∀ g ∈ J.done, g.Runs so mo) {e : MemoryEffect} {r : Option Nat × Nat} (ok : J.steady e r = true) :
    ∃ v : BitVec e.aw, rootValue so e.aw r = .val v ∧ v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw := by
  simp only [MemRel.steady, Bool.and_eq_true] at ok
  obtain ⟨g, _, d, p, u, v, hv, ev, al, _⟩ := J.beside_sound hf hg ok.1
  obtain ⟨g', _, d', p', u', v', hv', ev', al', fit'⟩ := J.beside_sound hf hg ok.2
  rw [hv] at hv'
  cases hv'
  refine ⟨v, hv, ?_, ?_⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at p
    obtain ⟨⟨p1, p2⟩, p3⟩ := p
    rw [ev]
    refine Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero p3)).2 (Nat.dvd_add ?_ (Nat.dvd_of_mod_eq_zero p2)))
    exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero p1) (Nat.dvd_of_mod_eq_zero al)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at p'
    rcases p' with p | ⟨whole, p⟩
    · have := Nat.mod_le (u' + d') (2 ^ e.aw)
      omega
    · -- The block with the alignment of the old access contains the range.
      have lt : v.toNat < 2 ^ e.aw := v.isLt
      by_cases z : g'.align = 0
      · rw [z, Nat.mod_zero] at whole
        have := Nat.two_pow_pos e.aw
        omega
      · have rest : v.toNat % g'.align = d' % g'.align := by
          rw [ev', Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero whole), Nat.add_mod, al', Nat.zero_add, Nat.mod_mod]
        obtain ⟨m, em⟩ := Nat.dvd_of_mod_eq_zero whole
        have dm := Nat.div_add_mod v.toNat g'.align
        have q : v.toNat / g'.align < m := by
          apply Nat.div_lt_of_lt_mul
          rw [← em]; exact lt
        have le : g'.align * (v.toNat / g'.align + 1) ≤ g'.align * m := Nat.mul_le_mul_left _ q
        rw [Nat.mul_add, Nat.mul_one, ← em] at le
        omega

/-- The range does not go around the end of the address space. A new store can make a range dirty that no old access has. -/
def MemRel.whole (J : MemRel) (d : Span) : Bool :=
  match d.root with
  | none => true
  | some (w, q) => J.steady { kind := .load, place := .space 0, aw := w, addr := 0, size := d.size, align := 1, w := 0, reg := 0 } (some q, d.off)

theorem MemRel.whole_sound {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {d : Span}
    (ok : J.whole d = true) : d.Fits so := by
  intro w q er
  rw [MemRel.whole, er] at ok
  obtain ⟨v, hv, _, fit⟩ := J.steady_sound h.facts h.done ok
  have at' : d.at so = v.toNat := by
    simp only [Span.at, er]
    exact (plus_num (show plus (so w q) d.off = .val v from hv)).symm
  rw [at']
  exact fit

/-- An old access gives the permission for the byte `i` of the range. With `clean`, the byte is also the same on both sides. -/
def MemRel.grants (J : MemRel) (e : MemoryEffect) (l : Span) (clean : Bool) (i : Nat) : Bool := J.done.any fun g =>
  g.place.view == e.place.view && decide (e.level ≤ g.level) && match g.locate J.facts with
    | none => false
    | some d => d.covers (l.byte i) && (!clean || (!decide (l.store ∈ J.lost) && J.dirty.all fun x =>
        x.store != l.store || J.far g d x || (l.byte i).apart x))

theorem MemRel.grants_sound {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {e : MemoryEffect} {l : Span}
    (fits : l.Fits so) {clean : Bool} {i : Nat} (hi : i < l.size) (ok : J.grants e l clean i = true) :
    e.level ≤ mo.access e.place.view (l.at so + i) ∧
      (clean = true → GMIR.Refines (mo.bytes l.store (l.at so + i)) (mn.bytes l.store (l.at so + i))) := by
  simp only [MemRel.grants, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨g, m, ⟨view, level⟩, ok⟩ := ok
  split at ok
  · cases ok
  · rename_i d ed
    obtain ⟨a, c, perm⟩ := h.done g m
    obtain ⟨s1, s2, s3, s4⟩ := MemoryEffect.locate_spec ed h.facts c
    simp only [Bool.and_eq_true] at ok
    obtain ⟨cov, ok⟩ := ok
    have here : (l.byte i).Has so l.store (l.at so + i) := Span.byte_has fun w r er => by have := fits w r er; omega
    have there := d.covers_sound cov so s4 here
    refine ⟨?_, fun k => ?_⟩
    · simp only [MemoryState.allows, List.all_eq_true, List.mem_range, decide_eq_true_eq] at perm
      have p := perm (l.at so + i - a) (by have := there.2.1; have := there.2.2; omega)
      rw [show a + (l.at so + i - a) = l.at so + i by have := there.2.1; omega, view] at p
      omega
    · subst k
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
        Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
      refine h.bytes _ _ ok.1 fun x mx has => ?_
      rcases ok.2 x mx with (o | o) | o
      · exact o has.1.symm
      · exact h.far c perm ed o there has
      · exact Span.apart_sound o so here has

/-- The store writes the bytes that the old memory has. `f` describes the stored value. Each root of `f` is also a root of the
    old value of each byte. So if the complete new value is poison, no byte of the old memory is defined. -/
def MemRel.repeats (J : MemRel) (n : Nat) (l : Span) (f : Weave) (big : Bool) : Bool := (List.range l.size).all fun i =>
  match J.partAt l i with
  | none => false
  | some (w, v, q) =>
    let g := J.weave n w v
    f.roots.all (fun r => decide (r ∈ g.roots)) && f.agree g (8 * slot big l.size i) (8 * q) 8

theorem MemRel.repeats_sound {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {l : Span} (fits : l.Fits so)
    {n : Nat} {f : Weave} {big : Bool} (ok : J.repeats n l f big = true) {w : Nat} (hw : w = 8 * l.size) {x : Value w} (hx : f.Down so x)
    {i : Nat} (hi : i < l.size) : GMIR.Refines (mo.bytes l.store (l.at so + i)) (byteOf x (slot big l.size i)) := by
  simp only [MemRel.repeats, List.all_eq_true, List.mem_range] at ok
  have ok := ok i hi
  split at ok
  · cases ok
  · rename_i v r q e
    simp only [Weave.agree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq, bne_iff_ne,
      ne_eq] at ok
    obtain ⟨roots, bits⟩ := ok
    obtain ⟨b, wide⟩ := partAt_sound h fits hi e
    rw [b]
    have bound := slot_lt (big := big) hi
    cases ea : so v r with
    | poison => trivial
    | val a =>
      obtain ⟨live, ha⟩ := MemRel.weave_of h true n v r a ea
      obtain ⟨c, rfl, hc⟩ := hx fun x m => live x (roots x m)
      have eq : BitVec.ofNat 8 (a.toNat / 256 ^ q) = BitVec.ofNat 8 (c.toNat / 256 ^ slot big l.size i) := by
        apply BitVec.eq_of_getLsbD_eq
        intro t ht
        rw [byteOf_bits a q t ht, byteOf_bits c (slot big l.size i) t ht]
        obtain ⟨eq, no⟩ := bits t ht
        have p := ha (8 * q + t) (by omega)
        rw [← eq] at p
        exact p.same (hc (8 * slot big l.size i + t) (by omega)) no
      show GMIR.Refines (Value.val _) (Value.val _)
      rw [eq]
      exact .refl _

/-- The dirty ranges after a store made the range `l` equal again. A range that contains `l` becomes its other bytes. So one
    step can fill a range with several stores, and a value between them needs no name on the old side. -/
def MemRel.trim (J : MemRel) (l : Span) : List Span := J.dirty.flatMap fun d =>
  if l.covers d then [] else
    if d.covers l && J.whole d then ((List.range d.size).map d.byte).filter fun x => !l.covers x else [d]

theorem MemRel.trim_sound {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {l d : Span} (fits : l.Fits so)
    (m : d ∈ J.dirty) {st b : Nat} (has : d.Has so st b) (out : ¬ l.Has so st b) : ∃ x ∈ J.trim l, x.Has so st b := by
  by_cases c : l.covers d = true
  · exact absurd (l.covers_sound c so fits has) out
  · by_cases k : (d.covers l && J.whole d) = true
    · have fd := J.whole_sound h (Bool.and_eq_true _ _ ▸ k).2
      obtain ⟨p, q, r⟩ := has
      have own := d.byte_has (s := so) (i := b - d.at so) fun w r' er => by have := fd w r' er; omega
      rw [show d.at so + (b - d.at so) = b by omega, ← p] at own
      refine ⟨d.byte (b - d.at so), List.mem_flatMap.2 ⟨d, m, ?_⟩, own⟩
      rw [ite_eq_right c, ite_eq_left k]
      refine List.mem_filter.2 ⟨List.mem_map.2 ⟨b - d.at so, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      cases y : l.covers (d.byte (b - d.at so)) with
      | false => rfl
      | true => exact absurd (l.covers_sound y so fits own) out
    · exact ⟨d, List.mem_flatMap.2 ⟨d, m, by rw [ite_eq_right c, ite_eq_right k]; exact List.mem_singleton.2 rfl⟩, has⟩

/-! ## The kept bits of an extension -/

/-- Only the preserved bits of an extension are determined. High bits may depend on
the execution, but all subsequent reads still refer to the same register. -/
def Weave.extend (f : Weave) (v w : Nat) : Weave :=
  .make f.roots w fun i => if i < v then f.bit i else .any

theorem Weave.extend_down {v w : Nat} {f : Weave} {s : Regs} {x : Value v}
    (h : f.Down s x) (c : BitVec w) : (f.extend v w).Down s (anyext x c) := by
  intro live
  obtain ⟨a, rfl, bits⟩ := h live
  refine ⟨_, rfl, ?_⟩
  intro i hi
  rw [extend, bit_make hi]
  split
  · rename_i low
    simpa [low, hi] using bits i low
  · trivial

/-! ## A sum with `nuw`

The legalizer writes the address of a part as `nuw G_PTR_ADD`. The sum is poison if it wraps. The old access has a range that
does not go around the end of the address space, so a sum inside of this range does not wrap. -/

/-- The registers of `nuw G_ADD`, as the renderer writes it. -/
def Expr.nuwSum : {w : Nat} → Expr w → Option (Nat × Nat)
  | w, .requireBit c (.bin .add (.input p) (.input q)) =>
    if c = Flags.fits (w := w) .uadd (.input p) (.input q) then some (p, q) else none
  | _, _ => none

theorem Expr.nuwSum_eq {w : Nat} {e : Expr w} {p q : Nat} (h : e.nuwSum = some (p, q)) :
    e = Flags.addNUW (.input p) (.input q) := by
  unfold Expr.nuwSum at h
  split at h
  · split at h
    · rename_i c
      cases h
      rw [c]
      rfl
    · cases h
  · cases h

/-- The sum is the sum without the flag, or it is poison. -/
theorem Expr.nuwSum_eval {w : Nat} {e : Expr w} {p q : Nat} (h : e.nuwSum = some (p, q)) {s : Regs} {x y : BitVec w}
    (hx : s w p = .val x) (hy : s w q = .val y) :
    (x.toNat + y.toNat < 2 ^ w → e.eval s.env = .val (x + y)) ∧ (¬ x.toNat + y.toNat < 2 ^ w → e.eval s.env = .poison) := by
  rw [Expr.nuwSum_eq h]
  have key := Flags.add_nuw_iff s.env (a := .input (n := w) p) (b := .input q) (x := x) (y := y) hx hy (.bin .add (.input (n := w) p) (.input q))
  refine ⟨fun f => (key.1 f).trans ?_, fun f => key.2 f⟩
  simp [Expr.eval, Regs.env, hx, hy, Op.eval, add, strict]

/-- An old access has the address of the root and the `k` bytes after it in its range. -/
def MemRel.room (J : MemRel) (w : Nat) (r : Option Nat × Nat) (k : Nat) : Bool :=
  J.beside { kind := .load, place := .space 0, aw := w, addr := 0, size := 0, align := 1, w := 0, reg := 0 } r
    fun g d => decide (d + k < g.size)

theorem MemRel.room_sound {J : MemRel} {so : Regs} {mo : MemoryState} (hf : ∀ f ∈ J.facts, f.Holds so)
    (hg : ∀ g ∈ J.done, g.Runs so mo) {w : Nat} {r : Option Nat × Nat} {k : Nat} (ok : J.room w r k = true) :
    ∃ v : BitVec w, rootValue so w r = .val v ∧ v.toNat + k < 2 ^ w := by
  obtain ⟨g, _, d, p, u, v, hv, ev, _, fit⟩ := J.beside_sound hf hg ok
  refine ⟨v, hv, ?_⟩
  have p := of_decide_eq_true p
  dsimp only at ev fit
  rw [Nat.mod_eq_of_lt (by omega)] at ev
  omega

/-- The root of a sum with `nuw`, if an old access shows that the sum does not wrap. -/
def nuwRoot (D : Rel) (J : MemRel) (E : List Fresh) (i : Inst) : Option (Option Nat × Nat) :=
  match i.e.nuwSum with
  | none => none
  | some (p, q) => match rootAt D J E i.w p, rootAt D J E i.w q with
    | some r, some (none, k) => if J.room i.w r (k % 2 ^ i.w) then some (r.1, r.2 + k) else none
    | _, _ => none

theorem nuwRoot_sound {D : Rel} {J : MemRel} {E : List Fresh} {i : Inst} {so sn t : Regs} {mo mn : MemoryState}
    (hd : D.Holds so sn) (hj : J.Holds so mo mn) (hk : Known E so sn t) {r : Option Nat × Nat}
    (e : nuwRoot D J E i = some r) {v : BitVec i.w} (hv : rootValue so i.w r = .val v) : i.e.eval t.env = .val v := by
  unfold nuwRoot at e
  split at e
  · cases e
  rename_i p q sum
  split at e
  · rename_i a k ea ek
    split at e
    · rename_i room
      cases e
      obtain ⟨x, hx, fit⟩ := J.room_sound hj.facts hj.done room
      have hp := rootAt_sound hd hj.facts hk ea hx
      have hq := rootAt_sound hd hj.facts hk ek (v := BitVec.ofNat _ k) rfl
      rw [(Expr.nuwSum_eval sum hp hq).1 (by simpa using fit), ← hv, ← rootValue_plus, hx]
      rfl
    · cases e
  · cases e

/-! ## One new instruction, with its accesses -/

/-- What is known after one new instruction. `none` has no rule. Only the dirty ranges of `J` change. -/
def fuseOne (D : Rel) (n : Nat) (E : List Fresh) (J : MemRel) : MemoryInst → Option (List Fresh × MemRel)
  | .pure (.det i) => if i.e.canTrap then none else
      some (⟨i.w, i.dst, (i.e.root (rootAt D J E)).or (nuwRoot D J E i), i.e.weave (bitsAt D J n E)⟩ :: E, J)
  | .pure (.anyext v w d a) =>
    some (⟨w, d, none, (bitsAt D J n E v a).map (·.extend v w)⟩ :: E, J)
  | .pure (.pick w d) => some (⟨w, d, none, some (.make [] w fun _ => .any)⟩ :: E, J)
  | .pure _ => none
  | .access e =>
    match e.spot (rootAt D J E) with
    | none => none
    | some (r, l) =>
      if J.steady e r && e.w == 8 * e.size then
        match e.kind with
        | .load => if (List.range e.size).all (J.grants e l true) then some (⟨e.w, e.reg, none, J.gather n l e.big⟩ :: E, J) else none
        | .store => if (List.range e.size).all (J.grants e l false) then
            match bitsAt D J n E e.w e.reg with
            | some f => if J.repeats n l f e.big then some (E, { J with dirty := J.trim l })
                else some (E, { J with dirty := l :: J.dirty })
            | none => some (E, { J with dirty := l :: J.dirty })
          else none
        | _ => none
      else none

theorem fuseOne_sound {D : Rel} {n : Nat} {E E' : List Fresh} {J J' : MemRel} {i : MemoryInst} {so sn t : Regs}
    {mo mn : MemoryState} (hd : D.Holds so sn) (hj : J.Holds so mo mn) (hk : Known E so sn t)
    (e : fuseOne D n E J i = some (E', J')) (c : Nat) :
    ∃ y, i.run ⟨t, mn⟩ c = some y ∧ Known E' so sn y.regs ∧ J'.Holds so mo y.mem := by
  have look := fun w q r (e : rootAt D J E w q = some r) (v : BitVec w) (hv : rootValue so w r = .val v) =>
    rootAt_sound hd hj.facts hk e hv
  have bits := fun w q f (e : bitsAt D J n E w q = some f) => bitsAt_sound hd hj hk e
  unfold fuseOne at e
  split at e
  · rename_i i
    split at e
    · cases e
    · rename_i safe
      cases e
      have run : i.exec t = some (t.set i.w i.dst (i.e.eval t.env)) := by
        simp only [Inst.exec, Expr.traps_of_not_canTrap i.e t.env (by simpa using safe), Bool.false_eq_true, ite_false]
      refine ⟨⟨t.set i.w i.dst (i.e.eval t.env), mn⟩, ?_, ?_, hj⟩
      · show (i.exec t).map _ = _
        rw [run]; rfl
      · refine hk.push (fun a ea v hv => ?_) fun g eg => Expr.weave_sound (up := false) bits i.e g eg
        rcases Option.or_eq_some_iff.1 ea with ea | ⟨_, ea⟩
        · exact Expr.root_sound look ea hv
        · exact nuwRoot_sound hd hj hk ea hv
  · rename_i v w d a
    cases e
    refine ⟨⟨t.set w d (anyext (t v a) (BitVec.ofNat w c)), mn⟩, rfl, ?_, hj⟩
    refine hk.push (by simp) fun g eg => ?_
    obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 eg
    exact Weave.extend_down (bits _ _ f ef) _
  · rename_i w d
    cases e
    refine ⟨⟨t.set w d (.val (BitVec.ofNat w c)), mn⟩, rfl, ?_, hj⟩
    refine hk.push (by simp) fun g eg => ?_
    cases eg
    exact fun _ => ⟨_, rfl, fun i hi => by rw [Weave.bit_make hi]; trivial⟩
  · cases e
  · rename_i a
    split at e
    · cases e
    · rename_i r l es
      split at e
      · rename_i good
        simp only [Bool.and_eq_true, beq_iff_eq] at good
        obtain ⟨steady, wide⟩ := good
        obtain ⟨v, hv, al, fit⟩ := J.steady_sound hj.facts hj.done steady
        obtain ⟨cell, st, sz, fits⟩ := MemoryEffect.spot_cell look es hv al fit
        have allow : ∀ {b}, (List.range a.size).all (J.grants a l b) = true → mn.allows a.level a.place.view (l.at so) a.size = true := by
          intro b g
          simp only [MemoryState.allows, List.all_eq_true, List.mem_range, decide_eq_true_eq] at g ⊢
          intro i hi
          rw [hj.access.1]
          exact (J.grants_sound hj fits (by omega) (g i hi)).1
        split at e
        · rename_i kind
          split at e
          · rename_i g
            cases e
            refine ⟨⟨t.set a.w a.reg (mn.load a.place.store (l.at so) a.size a.big a.w), mn⟩, ?_, ?_, hj⟩
            · simp only [MemoryInst.run, MemoryEffect.run, cell, allow g, kind, ite_true]
            · refine hk.push (fun _ e => nomatch e) fun f ef => ?_
              rw [← st, ← sz]
              refine gather_sound hj fits (by rw [sz]; exact wide) ef fun i hi => ?_
              simp only [List.all_eq_true, List.mem_range] at g
              exact (J.grants_sound hj fits hi (g i (by omega))).2 rfl
          · cases e
        · rename_i kind
          split at e
          · rename_i g
            have run : ∀ J'' : MemRel, J''.Holds so mo (mn.store a.place.store (l.at so) a.size a.big (t a.w a.reg)) →
                ∃ y, (MemoryInst.access a).run ⟨t, mn⟩ c = some y ∧ Known E so sn y.regs ∧ J''.Holds so mo y.mem := by
              intro J'' hj'
              refine ⟨⟨t, mn.store a.place.store (l.at so) a.size a.big (t a.w a.reg)⟩, ?_, hk, hj'⟩
              simp only [MemoryInst.run, MemoryEffect.run, cell, allow g, kind, ite_true]
            -- The range becomes dirty.
            have dirty : ({ J with dirty := l :: J.dirty } : MemRel).Holds so mo
                (mn.store a.place.store (l.at so) a.size a.big (t a.w a.reg)) := by
              refine ⟨hj.access, hj.facts, hj.held, fun st' b no clean => ?_, hj.done, hj.defs, hj.bits, hj.parts, hj.aparts⟩
              rw [mn.store_other]
              · exact hj.bytes st' b no fun d m => clean d (.tail _ m)
              · rintro ⟨p, q, r⟩
                exact clean l (.head _) ⟨p.trans st.symm, q, by omega⟩
            split at e
            · rename_i f ef
              split at e
              · rename_i rep
                cases e
                refine run _ ⟨hj.access, hj.facts, hj.held, fun st' b no clean => ?_, hj.done, hj.defs, hj.bits, hj.parts,
                  hj.aparts⟩
                by_cases inside : st' = a.place.store ∧ l.at so ≤ b ∧ b < l.at so + a.size
                · have cond := inside
                  obtain ⟨rfl, low, high⟩ := inside
                  have p := J.repeats_sound hj fits rep (by rw [sz]; exact wide) (bits _ _ f ef) (i := b - l.at so) (by omega)
                  rw [show l.at so + (b - l.at so) = b by omega, st] at p
                  simp only [MemoryState.store, cond, and_self, ite_true]
                  rw [sz] at p
                  exact p
                · rw [mn.store_other _ _ inside]
                  refine hj.bytes st' b no fun d m has => ?_
                  obtain ⟨x, mx, hx⟩ := MemRel.trim_sound hj fits m has fun q =>
                    inside ⟨q.1.trans st, q.2.1, by have := q.2.2; omega⟩
                  exact clean x mx hx
              · cases e
                exact run _ dirty
            · cases e
              exact run _ dirty
          · cases e
        · cases e
      · cases e

/-! ## Rules -/

def fuse (D : Rel) (n : Nat) : List MemoryInst → List Fresh → MemRel → Option (List Fresh × MemRel)
  | [], E, J => some (E, J)
  | i :: B, E, J => match fuseOne D n E J i with
    | none => none
    | some (E', J') => fuse D n B E' J'

theorem fuse_sound {D : Rel} {n : Nat} {so sn : Regs} {mo : MemoryState} (hd : D.Holds so sn) :
    ∀ {B : List MemoryInst} {E E' : List Fresh} {J J' : MemRel} {t : Regs} {mn : MemoryState} {r : Option World},
      J.Holds so mo mn → Known E so sn t → fuse D n B E J = some (E', J') → MemoryRuns B ⟨t, mn⟩ r →
      ∃ y, r = some y ∧ Known E' so sn y.regs ∧ J'.Holds so mo y.mem
  | [], _, _, _, _, _, _, _, hj, hk, e, run => by
    cases e
    cases run
    exact ⟨_, rfl, hk, hj⟩
  | i :: B, E, E', J, J', t, mn, r, hj, hk, e, run => by
    rw [fuse] at e
    split at e
    · cases e
    · rename_i E₁ J₁ e₁
      cases run with
      | @trap _ _ _ c x =>
        obtain ⟨y, ey, _⟩ := fuseOne_sound hd hj hk e₁ c
        rw [ey] at x
        cases x
      | @cons _ _ _ z c _ x rest =>
        obtain ⟨y, ey, k, j⟩ := fuseOne_sound hd hj hk e₁ c
        rw [ey] at x
        cases x
        exact fuse_sound hd j k e rest

/-- Both a load sequence and a sequence split by a store use this register check. -/
def weaveFrameOK (D D' : Rel) (J : MemRel) (n : Nat) (E : List Fresh) (outs : List (Nat × Nat × Nat)) : Bool :=
  outs.all (fun o => match bitsAt D J n E o.1 o.2.2 with
    | some f => (J.weave n o.1 o.2.1).same f o.1
    | none => false) && frameOK D [] (E.map fun k => (k.w, k.q)) outs [] [] D'

theorem weaveFrame_sound {D D' : Rel} {J : MemRel} {n : Nat} {E : List Fresh} {outs : List (Nat × Nat × Nat)}
    {so sn t : Regs} {mo mn : MemoryState} (hd : D.Holds so sn) (hj : J.Holds so mo mn) (hk : Known E so sn t)
    (ok : weaveFrameOK D D' J n E outs = true) : D'.Holds so t := by
  simp only [weaveFrameOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨sums, fo⟩ := ok
  refine hd.frame fo (fun _ _ _ => rfl) (fun w q no => hk.keep w q ?_) (fun w a b m => ?_) (by simp) (by simp)
  · refine List.find?_eq_none.2 fun k m is => no ?_
    simp only [Fresh.is, Bool.and_eq_true, beq_iff_eq] at is
    exact List.mem_map.2 ⟨k, m, by rw [is.1, is.2]⟩
  · have s := sums _ m
    dsimp only at s
    split at s
    · rename_i f ef
      exact Weave.same_refines s (MemRel.weave_of hj true n w a) (bitsAt_sound hd hj hk ef)
    · cases s

/-- **Only the new side runs**, and the old side has used all bytes already, perhaps with accesses of other sizes. The kernel
    computes the bits of each new value from the old registers. An output `(w, a, b)` says that the new register `b` has
    the bits of the old register `a`. -/
theorem MemorySim.weave {D D' : Rel} {J J' : MemRel} {B : List MemoryInst} (n : Nat) (outs : List (Nat × Nat × Nat))
    (ok : (match fuse D n B [] J with
      | none => false
      | some (E, J₁) => weaveFrameOK D D' J n E outs && J₁.implies J') = true) :
    MemorySim D J [] B D' J' := by
  split at ok
  · cases ok
  · rename_i E J₁ e
    simp only [Bool.and_eq_true] at ok
    obtain ⟨frame, im⟩ := ok
    intro so sn mo mn hd hj r run
    obtain ⟨y, rfl, hk, hj'⟩ := fuse_sound hd hj (.start so sn) e run
    refine .inr ⟨⟨so, mo⟩, y, .nil _, rfl, ?_, hj'.weaken im⟩
    exact weaveFrame_sound hd hj hk frame

/-- **No instruction runs.** A dirty range becomes its bytes, so that several stores together can cover it. -/
theorem MemorySim.split {D : Rel} {J J' : MemRel} (d : Span)
    (ok : (J.whole d && ({ J with dirty := (List.range d.size).map d.byte ++ J.dirty.filter fun x => x != d }).implies J') = true) :
    MemorySim D J [] [] D J' := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨rd, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, hd, MemRel.Holds.weaken ?_ im⟩
  refine ⟨hj.access, hj.facts, hj.held, fun st a no clean => hj.bytes st a no fun x m has => ?_, hj.done, hj.defs, hj.bits,
    hj.parts, hj.aparts⟩
  by_cases e : x = d
  · subst e
    have fits := J.whole_sound hj rd
    obtain ⟨p, q, r⟩ := has
    have b := x.byte_has (s := so) (i := a - x.at so) fun w r' er => by have := fits w r' er; omega
    rw [show x.at so + (a - x.at so) = a by omega, ← p] at b
    exact clean _ (List.mem_append_left _ (List.mem_map.2 ⟨a - x.at so, List.mem_range.2 (by omega), rfl⟩)) b
  · exact clean x (List.mem_append_right _ (List.mem_filter.2 ⟨m, by simpa using e⟩)) has

/-- A single old extension takes the high bits of a result assembled from
several new loads. The target's extension choices are universally quantified. -/
theorem MemorySim.weaveChoose {D D' : Rel} {J J' : MemRel} {B : List MemoryInst}
    {v w d a : Nat} (n b : Nat)
    (ok : (match fuse D n B [] J with
      | none => false
      | some (E, J₁) => match bitsAt D J n E w b with
        | none => false
        | some f => (J.weave n v a).same f v && decide (v ≤ w) &&
            frameOK D [(w, d)] (E.map fun k => (k.w, k.q)) [(w, d, b)] [] [] D' &&
            J₁.free (w, d) && (J₁.forget (w, d)).implies J') = true) :
    MemorySim D J [.pure (.anyext v w d a)] B D' J' := by
  split at ok
  · cases ok
  rename_i E J₁ e
  split at ok
  · cases ok
  rename_i f ef
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨same, wide⟩, fo⟩, free⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨y, rfl, hk, hj'⟩ := fuse_sound hd hj (.start so sn) e run
  have up : (J.weave n v a).Up so (so v a) := MemRel.weave_of hj true n v a
  have down := bitsAt_sound hd hj hk ef
  have pick : ∃ c, GMIR.Refines (anyext (so v a) (BitVec.ofNat w c)) (y.regs w b) := by
    simp only [Weave.same, Weave.agree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, beq_iff_eq, bne_iff_ne, ne_eq, Nat.zero_add] at same
    cases x : so v a with
    | poison => exact ⟨0, trivial⟩
    | val u =>
      obtain ⟨live, ha⟩ := up u x
      obtain ⟨z, hz, hb⟩ := down fun r m => live r (same.1 r m)
      refine ⟨z.toNat, ?_⟩
      rw [hz, BitVec.ofNat_toNat, BitVec.setWidth_eq, anyext_choice]
      · exact .refl _
      · intro i hi low
        obtain ⟨eq, no⟩ := same.2 i low
        exact ((ha i low).same (by rw [eq]; exact hb i hi) no).symm
  obtain ⟨c, good⟩ := pick
  let val := anyext (so v a) (BitVec.ofNat w c)
  have keep := Regs.keep_one so w d val
  refine .inr ⟨⟨so.set w d val, mo⟩, y, MemoryRuns.one (n := c) rfl, rfl, ?_,
    (hj'.forget (fun u q h => keep u q (by simpa using h)) free).weaken im⟩
  refine hd.frame fo keep (fun w q no => hk.keep w q ?_) (fun w' p q m => ?_) (by simp) (by simp)
  · refine List.find?_eq_none.2 fun k m is => no ?_
    simp only [Fresh.is, Bool.and_eq_true, beq_iff_eq] at is
    exact List.mem_map.2 ⟨k, m, by rw [is.1, is.2]⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    change Refines (so.set _ _ val w' p) _
    rw [Regs.set_same]
    exact good

/-- Every live object containing a non-wrapping source access also contains
its subaccess. The address computation cannot wrap even for the last byte.
The interval quantifies over all placements, without assuming extra padding. -/
def MemoryEffect.Subaccess (e : MemoryEffect) (offset size : Nat) : Prop :=
  ∀ s a, e.cell s = some a → ∀ lo hi, lo ≤ a → a + e.size ≤ hi →
    lo ≤ a + offset ∧ a + offset + size ≤ hi ∧ a + offset < 2 ^ e.aw ∧
    (BitVec.ofNat e.aw a + BitVec.ofNat e.aw offset).toNat = a + offset

theorem MemoryEffect.subaccess (e : MemoryEffect) (offset size : Nat)
    (h : 0 < size ∧ offset + size ≤ e.size ∧ offset < 2 ^ (e.aw - 1))
    (space : ∃ k, e.place = .space k) : e.Subaccess offset size := by
  intro s a cell lo hi left right
  obtain ⟨k, hk⟩ := space
  unfold MemoryEffect.cell at cell
  rw [hk] at cell
  split at cell
  · cases cell
  split at cell
  · rename_i ok
    cases cell
    have bound : _ + offset < 2 ^ e.aw := Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (show offset < e.size by omega) _) ok.2
    exact ⟨by omega, by omega, bound, by simp [BitVec.toNat_add, Nat.mod_eq_of_lt bound]⟩
  · cases cell

/-- Extending an access requires permission for exactly the additional suffix.
Alignment and the contents of those bytes are separate obligations. -/
theorem MemoryState.allows_suffix (m : MemoryState) (level view a n extra : Nat)
    (first : m.allows level view a n = true) :
    m.allows level view a (n + extra) = true ↔ m.allows level view (a + n) extra = true := by
  simp only [allows, List.all_eq_true, List.mem_range, decide_eq_true_eq] at *
  constructor
  · intro h i hi
    rw [Nat.add_assoc]
    exact h _ (by omega)
  · intro h i hi
    by_cases lt : i < n
    · exact first i lt
    · have tail := h (i - n) (by omega)
      rwa [show a + n + (i - n) = a + i by omega] at tail

end GMIR
