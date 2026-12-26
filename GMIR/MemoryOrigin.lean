import GMIR.MemoryWeave

/-!
Where the bytes of the old memory come from (Phase 2.8, C3).

`MemRel.weave` gives the bits of an old register, through the old instructions that still stand. `MemRel.partAt` and
`MemRel.heldAt` give the old register whose byte is at an address: a stored value, or a value that a load gave.
`MemRel.gather` joins them to the bits of a load of any range. A load of the new side can use it, if the bytes are the same
on both sides (`gather_sound`).

A register is only the source of a byte as long as no later store of the old side wrote this byte (`Part.cut`,
`MemRel.stored`). So one address can give different values at different positions of the program.
-/

namespace GMIR
open RegionCore

/-! ## Values of the old side -/

/-- A register as its own root. -/
def Weave.self (w q : Nat) : Weave := .make [(w, q)] w (.bit w q)

theorem Weave.self_of (up : Bool) (s : Regs) (w q : Nat) : (Weave.self w q).Of up s (s w q) := by
  have bits : ∀ b, s w q = .val b → (Weave.self w q).Bits s b := fun b e i hi => by
    unfold Weave.self
    rw [Weave.bit_make hi]
    exact ⟨b, e, rfl⟩
  cases up with
  | true =>
    intro b e
    refine ⟨fun r m => ?_, bits b e⟩
    simp only [Weave.self, Weave.make, List.mem_singleton] at m
    subst m
    show s w q ≠ .poison
    rw [e]
    simp
  | false =>
    intro live
    have := live (w, q) (by simp [Weave.self, Weave.make])
    cases e : s w q with
    | poison => exact absurd e this
    | val b => exact ⟨b, rfl, bits b e⟩

/-- A fact about a value, with the weave `g` of its root. -/
def Fact.weave (f : Fact) (g : Weave) (w : Nat) : Weave :=
  match f.root with
  | none => .make [] w fun i => match f.bit i with
    | .zero => .zero
    | .one => .one
    | _ => .any
  | some (v, _) => .make g.roots w fun i => match f.bit i with
    | .zero => .zero
    | .one => .one
    | .src j => if j < v then g.bit j else .any
    | .any => .any

theorem Fact.weave_of {up : Bool} {f : Fact} {g : Weave} {s : Regs} {w : Nat} {x : Value w} (h : f.Of s x)
    (root : ∀ v q, f.root = some (v, q) → g.Of up s (s v q)) : (f.weave g w).Of up s x := by
  unfold Fact.weave
  unfold Fact.Of at h
  cases r : f.root with
  | none =>
    have src : f.source s = some fun _ => false := by simp only [Fact.source, r]
    rw [src] at h
    obtain ⟨b, rfl, hb⟩ := h
    have bits : (Weave.make [] w fun i => match f.bit i with
        | .zero => .zero
        | .one => .one
        | _ => .any).Bits s b := fun i hi => by
      rw [Weave.bit_make hi]
      have := hb i hi
      cases c : f.bit i <;> rw [c] at this <;> first | exact this | trivial
    cases up with
    | true => intro c e; cases e; exact ⟨fun r m => (nomatch m), bits⟩
    | false => exact fun _ => ⟨b, rfl, bits⟩
  | some p =>
    obtain ⟨v, q⟩ := p
    have hg := root v q r
    dsimp only
    have bits : ∀ (a : BitVec v) (b : BitVec w), g.Bits s a → f.Bits a.getLsbD b →
        (Weave.make g.roots w fun i => match f.bit i with
          | .zero => .zero
          | .one => .one
          | .src j => if j < v then g.bit j else .any
          | .any => .any).Bits s b := fun a b ga fb i hi => by
      rw [Weave.bit_make hi]
      have := fb i hi
      cases c : f.bit i with
      | zero | one => rw [c] at this; exact this
      | any => trivial
      | src j =>
        rw [c] at this
        dsimp only
        split
        · rename_i lt
          have e : b.getLsbD i = a.getLsbD j := this
          rw [e]
          exact ga j lt
        · trivial
    cases e : s v q with
    | poison =>
      have src : f.source s = none := by simp only [Fact.source, r, e]
      rw [src] at h
      subst h
      cases up with
      | true => intro b e'; cases e'
      | false =>
        intro live
        obtain ⟨a, ea, _⟩ := hg live
        rw [e] at ea
        cases ea
    | val a =>
      have src : f.source s = some a.getLsbD := by simp only [Fact.source, r, e]
      rw [src] at h
      obtain ⟨b, rfl, hb⟩ := h
      cases up with
      | true =>
        intro c e'
        cases e'
        obtain ⟨live, ga⟩ := hg a e
        exact ⟨live, bits a b ga hb⟩
      | false =>
        intro live
        obtain ⟨a', ea, ga⟩ := hg live
        rw [e] at ea
        cases ea
        exact ⟨b, rfl, bits a b ga hb⟩

/-- The byte `j` of the range is the byte of significance `q` of the old register `(w, v)`, poison included. -/
def MemRel.partAt (J : MemRel) (l : Span) (j : Nat) : Option (Nat × Nat × Nat) := J.parts.findSome? fun p =>
  let k := l.index p.span j
  if p.span.store = l.store ∧ p.span.root = l.root ∧ (l.root = none → p.span.off ≤ l.off + j) ∧ k ∈ p.keep ∧ k < p.span.size ∧
      8 * slot p.big p.span.size k + 8 ≤ p.w then
    some (p.w, p.v, slot p.big p.span.size k) else none

/-- The address of the byte `j`, from the other range. -/
theorem Span.index_at {l d : Span} {s : Regs} {j : Nat} (fl : l.Fits s) (fd : d.Fits s) (r : d.root = l.root)
    (low : l.root = none → d.off ≤ l.off + j) (hj : j < l.size) (lt : l.index d j < d.size) :
    d.at s + l.index d j = l.at s + j := by
  unfold Span.Fits at fl fd
  unfold Span.at at *
  unfold Span.index at lt ⊢
  rw [r] at fd ⊢
  cases e : l.root with
  | none =>
    simp only [e] at low lt ⊢
    have := low trivial
    omega
  | some w' =>
    obtain ⟨w, r'⟩ := w'
    have f1 := fd w r' e
    have f2 := fl w r' e
    simp only [e] at f1 f2 lt ⊢
    have g := gap_at (num (s w r')) d.off (l.off + j) (2 ^ w) (Nat.two_pow_pos w)
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)] at g
    rw [g]
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem partAt_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {l : Span} (fits : l.Fits s)
    {j : Nat} (hj : j < l.size) {w v q : Nat} (e : J.partAt l j = some (w, v, q)) :
    mo.bytes l.store (l.at s + j) = byteOf (s w v) q ∧ 8 * q + 8 ≤ w := by
  obtain ⟨p, m, e⟩ := List.exists_of_findSome?_eq_some e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨es, er, low, kk, lt, wd⟩ := c
    cases e
    obtain ⟨pf, pb⟩ := h.parts p m
    refine ⟨?_, wd⟩
    rw [← pb _ kk lt, es, Span.index_at fits pf er low hj lt]
  · cases e

/-- One byte of a load that is not poison. -/
theorem MemoryState.load_byte_order {big : Bool} {m : MemoryState} {st a n w : Nat} {x : BitVec w} (h : m.load st a n big w = .val x)
    (hw : w = 8 * n) {k : Nat} (hk : k < n) :
    ∃ y : BitVec 8, m.bytes st (a + k) = .val y ∧ ∀ t, t < 8 → y.getLsbD t = x.getLsbD (8 * slot big n k + t) := by
  unfold MemoryState.load at h
  split at h
  · cases h
  · rename_i N e
    cases h
    have at' : ((List.range n).map fun i => m.bytes st (a + slot big n i))[slot big n k]? = some (m.bytes st (a + k)) := by
      simp [slot_lt (big := big) hk, slot_slot hk]
    have no := joinBytes_some e _ (List.mem_of_getElem? at')
    cases b : m.bytes st (a + k) with
    | poison => exact absurd b no
    | val y =>
      rw [b] at at'
      refine ⟨y, rfl, fun t ht => ?_⟩
      rw [← joinBytes_bits e at' t ht, BitVec.getLsbD_ofNat]
      have bound := slot_lt (big := big) hk
      simp [show 8 * slot big n k + t < w by omega]

theorem MemoryState.load_byte {m : MemoryState} {st a n w : Nat} {x : BitVec w} (h : m.load st a n false w = .val x)
    (hw : w = 8 * n) {k : Nat} (hk : k < n) :
    ∃ y : BitVec 8, m.bytes st (a + k) = .val y ∧ ∀ t, t < 8 → y.getLsbD t = x.getLsbD (8 * k + t) := by
  exact MemoryState.load_byte_order h hw hk

def allOf {α : Type} (f : Nat → Option α) : List Nat → Option (List α)
  | [] => some []
  | i :: l => match f i, allOf f l with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem allOf_get {α : Type} {f : Nat → Option α} : ∀ {l : List Nat} {xs : List α}, allOf f l = some xs →
    xs.length = l.length ∧ ∀ (k i : Nat), l[k]? = some i → ∃ x, xs[k]? = some x ∧ f i = some x
  | [], xs, h => by cases h; exact ⟨rfl, fun k i e => by simp at e⟩
  | a :: l, xs, h => by
    rw [allOf] at h
    split at h
    · rename_i x ys ex ey
      cases h
      obtain ⟨n, g⟩ := allOf_get ey
      refine ⟨by simp [n], fun k i e => ?_⟩
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨x, rfl, ex⟩
      | succ k => simp only [List.getElem?_cons_succ] at e ⊢; exact g k i e
    · cases h

/-- The registers and the bytes that the old value of a load has, if stores wrote all bytes of its range. -/
def MemRel.inside (J : MemRel) (w q : Nat) : Option (List (Nat × Nat × Nat)) :=
  (J.held.find? fun h => h.w == w && h.v == q && h.w == 8 * h.span.size && J.ready h.span 1).bind fun h =>
    (allOf (fun i => J.partAt h.span (slot h.big h.span.size i)) (List.range h.span.size)).bind fun xs =>
      if xs.any (fun o => o.1 == w && o.2.1 == q) then none else some xs

/-- The bits of a range whose byte `i` is the byte `ys[i].2` of a value with the weave `ys[i].1`. -/
def Weave.join (ys : List (Weave × Nat)) (w : Nat) : Weave :=
  .make (ys.flatMap fun y => y.1.roots) w fun b => match ys[b / 8]? with
    | some (f, q) => f.bit (8 * q + b % 8)
    | none => .any

theorem Weave.join_of {up big : Bool} {s : Regs} {m : MemoryState} {st a n w : Nat} (hw : w = 8 * n) {ys : List (Weave × Nat)}
    (len : ys.length = n) (byte : ∀ i g q, ys[i]? = some (g, q) → ∃ (v : Nat) (x : Value v), m.bytes st (a + slot big n i) = byteOf x q ∧
      8 * q + 8 ≤ v ∧ g.Of up s x) : (Weave.join ys w).Of up s (m.load st a n big w) := by
  have here : ∀ i, i < n → ∃ g q, ys[i]? = some (g, q) := fun i hi =>
    ⟨(ys[i]'(by omega)).1, (ys[i]'(by omega)).2, by rw [List.getElem?_eq_getElem (by omega)]⟩
  -- The bits, if the load gives a value and each byte has its bits.
  have bits : ∀ b : BitVec w, m.load st a n big w = .val b →
      (∀ i g q, ys[i]? = some (g, q) → ∀ y : BitVec 8, m.bytes st (a + slot big n i) = .val y →
        ∀ t, t < 8 → (g.bit (8 * q + t)).Is (y.getLsbD t) s) → (Weave.join ys w).Bits s b := by
    intro b e ok i hi
    unfold Weave.join
    rw [Weave.bit_make hi]
    obtain ⟨g, q, e1⟩ := here (i / 8) (by omega)
    obtain ⟨y, ey, by'⟩ := MemoryState.load_byte_order e hw (k := slot big n (i / 8)) (slot_lt (by omega))
    have t := by' (i % 8) (Nat.mod_lt _ (by omega))
    rw [slot_slot (by omega), show 8 * (i / 8) + i % 8 = i by omega] at t
    simp only [e1]
    rw [← t]
    exact ok _ g q e1 y ey _ (Nat.mod_lt _ (by omega))
  cases up with
  | true =>
    intro b e
    have each : ∀ i g q, ys[i]? = some (g, q) → ∀ y : BitVec 8, m.bytes st (a + slot big n i) = .val y →
        g.Live s ∧ ∀ t, t < 8 → (g.bit (8 * q + t)).Is (y.getLsbD t) s := by
      intro i g q ei y ey
      obtain ⟨v, x, bx, wide, up⟩ := byte i g q ei
      rw [ey] at bx
      cases x with
      | poison => cases bx
      | val c =>
        obtain ⟨live, hc⟩ := up c rfl
        cases bx
        exact ⟨live, fun t ht => by rw [byteOf_bits c q t ht]; exact hc _ (by omega)⟩
    refine ⟨fun r m' => ?_, bits b e fun i g q ei y ey => (each i g q ei y ey).2⟩
    obtain ⟨y', my, mr⟩ := List.mem_flatMap.1 m'
    obtain ⟨i, hi, gi⟩ := List.getElem_of_mem my
    obtain ⟨y, ey, _⟩ := MemoryState.load_byte_order e hw (k := slot big n i) (slot_lt (by omega))
    exact (each i y'.1 y'.2 (by rw [List.getElem?_eq_getElem hi, gi]) y ey).1 r mr
  | false =>
    intro live
    have each : ∀ i g q, ys[i]? = some (g, q) → ∃ y : BitVec 8, m.bytes st (a + slot big n i) = .val y ∧
        ∀ t, t < 8 → (g.bit (8 * q + t)).Is (y.getLsbD t) s := by
      intro i g q ei
      obtain ⟨v, x, bx, wide, down⟩ := byte i g q ei
      obtain ⟨c, rfl, hc⟩ := down fun r mr => live r (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? ei, mr⟩)
      exact ⟨_, bx, fun t ht => by rw [byteOf_bits c q t ht]; exact hc _ (by omega)⟩
    have some' : ∃ b, m.load st a n big w = .val b := by
      unfold MemoryState.load
      obtain ⟨N, eN⟩ : ∃ N, joinBytes ((List.range n).map fun i => m.bytes st (a + slot big n i)) = some N := by
        apply joinBytes_defined
        intro b mb
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mb
        obtain ⟨g, q, e1⟩ := here i (List.mem_range.1 hi)
        obtain ⟨y, ey, _⟩ := each i g q e1
        show m.bytes st (a + slot big n i) ≠ .poison
        rw [ey]
        exact fun z => by cases z
      rw [eN]
      exact ⟨_, rfl⟩
    obtain ⟨b, e⟩ := some'
    refine ⟨b, e, bits b e fun i g q ei y ey => ?_⟩
    obtain ⟨y', ey', h⟩ := each i g q ei
    rw [ey] at ey'
    cases ey'
    exact h

/-- The bits of an old register, through at most `n` old instructions that still stand, old stores and the
    known facts. -/
def MemRel.weave (J : MemRel) : Nat → Nat → Nat → Weave
  | 0, w, q => .self w q
  | n+1, w, q =>
    let f := rowFact J.bits w q
    let known := match f.root with
      | none => f.weave (.self w q) w
      | some (v, x) => if v = w ∧ x = q then
          match J.inside w q with
          | some xs => .join (xs.map fun (o : Nat × Nat × Nat) => (J.weave n o.1 o.2.1, o.2.2)) w
          | none => f.weave (.self v x) w
        else f.weave (J.weave n v x) w
    match (J.defs.find? fun i => i.w == w && i.dst == q).bind fun i => i.e.weave fun v r => some (J.weave n v r) with
    | some g => if g.known w then g else known
    | none => known

theorem MemRel.weave_of {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) (up : Bool) : ∀ n w q, (J.weave n w q).Of up s (s w q)
  | 0, w, q => Weave.self_of up s w q
  | n+1, w, q => by
    have ih := MemRel.weave_of h up n
    have known : (match (rowFact J.bits w q).root with
        | none => (rowFact J.bits w q).weave (.self w q) w
        | some (v, x) => if v = w ∧ x = q then
            match J.inside w q with
            | some xs => .join (xs.map fun (o : Nat × Nat × Nat) => (J.weave n o.1 o.2.1, o.2.2)) w
            | none => (rowFact J.bits w q).weave (.self v x) w
          else (rowFact J.bits w q).weave (J.weave n v x) w).Of up s (s w q) := by
      have f := rowFact_spec h.bits w q
      split
      · rename_i r
        exact Fact.weave_of f fun v x e => by rw [r] at e; cases e
      · rename_i v x r
        split
        · split
          · rename_i xs ex
            unfold MemRel.inside at ex
            obtain ⟨l, el, ex⟩ := Option.bind_eq_some_iff.1 ex
            obtain ⟨zs, ez, ex⟩ := Option.bind_eq_some_iff.1 ex
            split at ex
            · cases ex
            · cases ex
              have c := List.find?_some el
              simp only [Bool.and_eq_true, beq_iff_eq] at c
              obtain ⟨⟨⟨rfl, rfl⟩, wd⟩, rd⟩ := c
              have g := (h.held l (List.mem_of_find?_eq_some el)).1
              rw [← g]
              obtain ⟨len, get⟩ := allOf_get ez
              simp only [List.length_range] at len
              refine Weave.join_of wd (by simp [len]) fun i g' q' ei => ?_
              simp only [List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at ei
              obtain ⟨⟨v', r', p'⟩, ei, rfl, rfl⟩ := ei
              have hi : i < l.span.size := by
                have := (List.getElem?_eq_some_iff.1 ei).1
                omega
              obtain ⟨o, eo, ep⟩ := get i i (by simp [hi])
              rw [ei] at eo
              cases eo
              obtain ⟨b, wide⟩ := partAt_sound h (h.ready rd).1 (slot_lt hi) ep
              exact ⟨v', s v' r', b, wide, ih v' r'⟩
          · exact Fact.weave_of f fun v' x' e => by rw [r] at e; cases e; exact Weave.self_of up s _ _
        · exact Fact.weave_of f fun v' x' e => by rw [r] at e; cases e; exact ih _ _
    rw [MemRel.weave]
    dsimp only
    split
    · rename_i g eg
      split
      · obtain ⟨i, ei, e⟩ := Option.bind_eq_some_iff.1 eg
        have c := List.find?_some ei
        simp only [Bool.and_eq_true, beq_iff_eq] at c
        obtain ⟨rfl, rfl⟩ := c
        rw [show s i.w i.dst = i.e.eval s.env from h.defs i (List.mem_of_find?_eq_some ei)]
        exact Expr.weave_sound (fun v r f h => by cases h; exact ih v r) i.e g e
      · exact known
    · exact known

/-! ## The bytes of the old memory -/

/-- The same for a value that a load gave. Here a poison register says nothing about one byte. -/
def MemRel.heldAt (J : MemRel) (l : Span) (j : Nat) : Option (Nat × Nat × Nat) := J.held.findSome? fun h =>
  let k := l.index h.span j
  if h.span.store = l.store ∧ h.span.root = l.root ∧ (l.root = none → h.span.off ≤ l.off + j) ∧ k < h.span.size ∧
      h.w = 8 * h.span.size ∧ J.ready h.span 1 = true then
    some (h.w, h.v, slot h.big h.span.size k) else none

theorem heldAt_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {l : Span} (fits : l.Fits s)
    {j : Nat} (hj : j < l.size) {w v q : Nat} (e : J.heldAt l j = some (w, v, q)) {x : BitVec w} (val : s w v = .val x) :
    ∃ y : BitVec 8, mo.bytes l.store (l.at s + j) = .val y ∧ ∀ t, t < 8 → y.getLsbD t = x.getLsbD (8 * q + t) := by
  obtain ⟨⟨hs, hb, hw, hv, hx⟩, m, e⟩ := List.exists_of_findSome?_eq_some e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨es, er, low, lt, wd, rd⟩ := c
    cases e
    have g := (h.held _ m).1
    dsimp only at g
    rw [val] at g
    obtain ⟨y, ey, bits⟩ := MemoryState.load_byte_order g wd lt
    refine ⟨y, ?_, bits⟩
    rw [← ey, es, Span.index_at fits (h.ready rd).1 er low hj lt]
  · cases e

/-- The bits of a load of the range, if each byte comes from an old register. -/
def MemRel.gather (J : MemRel) (n : Nat) (l : Span) (big : Bool) : Option Weave :=
  (allOf (fun i => (J.partAt l (slot big l.size i)).or (J.heldAt l (slot big l.size i))) (List.range l.size)).map fun xs =>
    let ys := xs.map fun o => (J.weave n o.1 o.2.1, o.2.2)
    .make (ys.flatMap fun y => y.1.roots) (8 * l.size) fun b => match ys[b / 8]? with
      | some (f, q) => f.bit (8 * q + b % 8)
      | none => .any

theorem gather_sound {J : MemRel} {s : Regs} {mo mn : MemoryState} (h : J.Holds s mo mn) {l : Span} (fits : l.Fits s)
    {n w : Nat} {big : Bool} (hw : w = 8 * l.size) {f : Weave} (e : J.gather n l big = some f)
    (clean : ∀ i, i < l.size → GMIR.Refines (mo.bytes l.store (l.at s + i)) (mn.bytes l.store (l.at s + i))) :
    f.Down s (mn.load l.store (l.at s) l.size big w) := by
  simp only [MemRel.gather, Option.map_eq_some_iff] at e
  obtain ⟨xs, ex, rfl⟩ := e
  obtain ⟨len, get⟩ := allOf_get ex
  simp only [List.length_range] at len
  intro live
  -- Each byte is defined and has its bits.
  have byte : ∀ i, i < l.size → ∃ g q, (xs.map fun o => (J.weave n o.1 o.2.1, o.2.2))[i]? = some (g, q) ∧ ∃ y : BitVec 8,
      mn.bytes l.store (l.at s + slot big l.size i) = .val y ∧ ∀ t, t < 8 → (g.bit (8 * q + t)).Is (y.getLsbD t) s := by
    intro i hi
    have hs := slot_lt (big := big) hi
    obtain ⟨⟨v, r, q⟩, eo, eb⟩ := get i i (by simp [hi])
    have el : (xs.map fun o => (J.weave n o.1 o.2.1, o.2.2))[i]? = some (J.weave n v r, q) := by simp [eo]
    refine ⟨_, q, el, ?_⟩
    have good : (J.weave n v r).Live s := fun x m => live x (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? el, m⟩)
    obtain ⟨a, ea, ha⟩ := MemRel.weave_of h false n v r good
    have old : ∃ y : BitVec 8, mo.bytes l.store (l.at s + slot big l.size i) = .val y ∧ 8 * q + 8 ≤ v ∧
        ∀ t, t < 8 → y.getLsbD t = a.getLsbD (8 * q + t) := by
      cases p : J.partAt l (slot big l.size i) with
      | some o =>
        rw [p] at eb
        cases eb
        obtain ⟨b, wide⟩ := partAt_sound h fits hs p
        rw [ea] at b
        exact ⟨_, b, wide, fun t ht => byteOf_bits a q t ht⟩
      | none =>
        rw [p] at eb
        have eb : J.heldAt l (slot big l.size i) = some (v, r, q) := by simpa using eb
        obtain ⟨y, ey, bits⟩ := heldAt_sound h fits hs eb ea
        refine ⟨y, ey, ?_, bits⟩
        obtain ⟨k, _, c⟩ := List.exists_of_findSome?_eq_some eb
        dsimp only at c
        split at c
        · rename_i c'
          obtain ⟨_, _, _, lt, wd, _⟩ := c'
          have := slot_lt (big := k.big) lt
          cases c
          omega
        · cases c
    obtain ⟨y, ey, wide, bits⟩ := old
    have r := clean _ hs
    rw [ey] at r
    exact ⟨y, r.eq_of_val, fun t ht => by rw [bits t ht]; exact ha _ (by omega)⟩
  unfold MemoryState.load
  generalize eb : ((List.range l.size).map fun i => mn.bytes l.store (l.at s + slot big l.size i)) = bs
  have bget : ∀ i, i < l.size → bs[i]? = some (mn.bytes l.store (l.at s + slot big l.size i)) := by
    intro i hi; rw [← eb]; simp [hi]
  have len' : bs.length = l.size := by rw [← eb]; simp
  obtain ⟨N, eN⟩ : ∃ N, joinBytes bs = some N := by
    apply joinBytes_defined
    intro b m
    obtain ⟨i, hi, gi⟩ := List.getElem_of_mem m
    obtain ⟨_, _, _, y, ey, _⟩ := byte i (by omega)
    have := bget i (by omega)
    rw [List.getElem?_eq_getElem hi, gi, ey] at this
    cases this
    exact fun z => by cases z
  rw [eN]
  refine ⟨_, rfl, fun i hi => ?_⟩
  rw [Weave.bit_make (by omega), BitVec.getLsbD_ofNat]
  obtain ⟨g, q, e1, y, ey, hy⟩ := byte (i / 8) (by omega)
  have b1 := bget (i / 8) (by omega)
  rw [ey] at b1
  have t := joinBytes_bits eN b1 (i % 8) (Nat.mod_lt _ (by omega))
  rw [show 8 * (i / 8) + i % 8 = i by omega] at t
  simp only [hi, decide_true, Bool.true_and, e1, t]
  exact hy _ (Nat.mod_lt _ (by omega))

end GMIR
