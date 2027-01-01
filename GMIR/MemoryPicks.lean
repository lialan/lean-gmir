import GMIR.MemoryResize
import GMIR.MemoryRefute

/-!
Arbitrary values (G_IMPLICIT_DEF) in two programs with different accesses.

The old side runs first in GMIR/MemorySplit.lean, but its choices can depend on the choices of the new side. So the proof takes
one execution of the new side, reads its choice numbers, and then makes the choices of the old side from them.

A `Tie` gives some bits of an old choice: they are constants, or they are bits of the choice number of a new instruction. Each bit
of an old choice has one source, the first tie that contains it. So an old choice that the program reads two times stays one value:
it cannot be equal to two independent choices of the new side.

`findTies` only proposes the ties. `tiedOK` checks the result for all choices of the new side.
-/

namespace GMIR
open RegionCore

/-! ## Sources of an old choice -/

/-- Bits from a number, or from the choice number of the new instruction `i`, from its bit `k`. -/
inductive BitSource where
  | lit (n : Nat)
  | site (i k : Nat)
  deriving DecidableEq, Repr

/-- The `len` bits from `lo` of the old choice in the register `(w, d)`. -/
structure Tie where
  w : Nat
  d : Nat
  lo : Nat
  len : Nat
  src : BitSource
  deriving DecidableEq, Repr

/-- The bit `o` after the start of the source. `ns` has the choice numbers of the new side. -/
def BitSource.bit (ns : List Nat) (o : Nat) : BitSource → Bool
  | .lit n => n.testBit o
  | .site i k => (ns.getD i 0).testBit (k + o)

/-- The source of one bit of an old choice. -/
def tieAt (T : List Tie) (w d j : Nat) : Option (BitSource × Nat) :=
  (T.find? fun t => t.w == w && t.d == d && decide (t.lo ≤ j) && decide (j < t.lo + t.len)).map fun t => (t.src, j - t.lo)

/-- The value of an old choice. A bit without a source is 0. -/
def tied (T : List Tie) (ns : List Nat) (w d : Nat) : Nat :=
  (BitVec.ofBoolListLE ((List.range w).map fun j => match tieAt T w d j with
    | some (c, o) => c.bit ns o
    | none => false)).toNat

theorem tied_bit {T : List Tie} {ns : List Nat} {w d j : Nat} {c : BitSource} {o : Nat} (hj : j < w)
    (e : tieAt T w d j = some (c, o)) : (BitVec.ofNat w (tied T ns w d)).getLsbD j = c.bit ns o := by
  rw [BitVec.getLsbD_ofNat, tied, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  simp [hj, List.getD, e]

/-- The old registers in `P` have the values that the ties give. -/
def Chosen (P : List (Nat × Nat)) (T : List Tie) (ns : List Nat) (so : Regs) : Prop :=
  ∀ p ∈ P, so p.1 p.2 = .val (BitVec.ofNat p.1 (tied T ns p.1 p.2))

/-- The bit `k` of the choice number of the new instruction `i`, as a bit of an old choice. -/
def siteStrand (P : List (Nat × Nat)) (T : List Tie) (i k : Nat) : Strand :=
  match T.find? fun t => match t.src with
    | .site i' k' => i' == i && decide (k' ≤ k) && decide (k < k' + t.len)
    | .lit _ => false with
  | some ⟨w, d, lo, _, .site _ k'⟩ =>
    if lo + (k - k') < w ∧ (w, d) ∈ P ∧ k' ≤ k ∧ tieAt T w d (lo + (k - k')) = some (.site i k', k - k') then
      .bit w d (lo + (k - k')) else .any
  | _ => .any

theorem siteStrand_is {P : List (Nat × Nat)} {T : List Tie} {ns : List Nat} {so : Regs} (h : Chosen P T ns so) (i k : Nat) :
    (siteStrand P T i k).Is ((ns.getD i 0).testBit k) so := by
  unfold siteStrand
  split
  · split
    · rename_i w d lo len i' k' _ c
      obtain ⟨small, mem, low, e⟩ := c
      refine ⟨_, h _ mem, ?_⟩
      rw [tied_bit small e, BitSource.bit, show k' + (k - k') = k by omega]
    · trivial
  · trivial

/-- What is known about an old choice: its constant bits. -/
def tieRow (T : List Tie) (p : Nat × Nat) : Row :=
  ⟨p.1, p.2, .make (some p) p.1 fun j => match tieAt T p.1 p.2 j with
    | some (.lit n, o) => if n.testBit o then .one else .zero
    | _ => .src j⟩

theorem tieRow_holds {P : List (Nat × Nat)} {T : List Tie} {ns : List Nat} {so : Regs} (h : Chosen P T ns so) {p : Nat × Nat}
    (m : p ∈ P) : (tieRow T p).Holds so := by
  have v := h p m
  unfold Row.Holds Fact.Of Fact.source tieRow
  simp only [Fact.make, v]
  refine ⟨_, rfl, fun j hj => ?_⟩
  have b := Fact.bit_make (root := some p) (w := p.1) (i := j) (g := fun j => match tieAt T p.1 p.2 j with
    | some (.lit n, o) => if n.testBit o then .one else .zero
    | _ => .src j) hj
  unfold Fact.make at b
  rw [b]
  split
  · rename_i n o e
    rw [tied_bit hj e, BitSource.bit]
    cases n.testBit o <;> simp [Bit.Is]
  · rfl

def MemRel.tie (J : MemRel) (P : List (Nat × Nat)) (T : List Tie) : MemRel := { J with bits := P.map (tieRow T) ++ J.bits }

theorem MemRel.Holds.tie {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {P : List (Nat × Nat)} {T : List Tie}
    {ns : List Nat} (c : Chosen P T ns so) : (J.tie P T).Holds so mo mn := by
  refine ⟨h.access, h.facts, h.held, h.bytes, h.done, h.defs, fun r m => ?_, h.parts, h.aparts⟩
  rcases List.mem_append.1 m with m | m
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
    exact tieRow_holds c mp
  · exact h.bits r m

/-! ## The new side -/

/-- One new instruction at the position `i`. A choice has the bits of the old choices that are tied to it. -/
def tiedOne (D : Rel) (n : Nat) (P : List (Nat × Nat)) (T : List Tie) (i : Nat) (E : List Fresh) (J : MemRel) (x : MemoryInst) :
    Option (List Fresh × MemRel) :=
  match x with
  | .pure (.pick w d) => some (⟨w, d, none, some (.make [] w (siteStrand P T i))⟩ :: E, J)
  | .pure (.anyext v w d a) => some (⟨w, d, none, (bitsAt D J n E v a).map fun f =>
      .make f.roots w fun k => if k < v then f.bit k else siteStrand P T i k⟩ :: E, J)
  | x => fuseOne D n E J x

theorem tiedOne_sound {D : Rel} {n : Nat} {P : List (Nat × Nat)} {T : List Tie} {ns : List Nat} {i : Nat} {E E' : List Fresh}
    {J J' : MemRel} {x : MemoryInst} {so sn t : Regs} {mo mn : MemoryState} (hc : Chosen P T ns so) (hd : D.Holds so sn)
    (hj : J.Holds so mo mn) (hk : Known E so sn t) (e : tiedOne D n P T i E J x = some (E', J')) :
    ∃ y, x.run ⟨t, mn⟩ (ns.getD i 0) = some y ∧ Known E' so sn y.regs ∧ J'.Holds so mo y.mem := by
  unfold tiedOne at e
  split at e
  · rename_i w d
    cases e
    refine ⟨⟨t.set w d (.val (BitVec.ofNat w (ns.getD i 0))), mn⟩, rfl, hk.push (by simp) fun g eg => ?_, hj⟩
    cases eg
    refine fun _ => ⟨_, rfl, fun k hk => ?_⟩
    rw [Weave.bit_make hk, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and]
    exact siteStrand_is hc i k
  · rename_i v w d a
    cases e
    refine ⟨⟨t.set w d (anyext (t v a) (BitVec.ofNat w (ns.getD i 0))), mn⟩, rfl, hk.push (by simp) fun g eg => ?_, hj⟩
    obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 eg
    intro live
    obtain ⟨b, eb, hb⟩ := bitsAt_sound hd hj hk ef live
    rw [eb]
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [Weave.bit_make hk]
    split
    · rename_i low
      simpa [hk, low] using hb k low
    · rename_i high
      have none' : b.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have bit : (BitVec.ofNat w (ns.getD i 0)).getLsbD k = (ns.getD i 0).testBit k := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and]
      have known := siteStrand_is hc i k
      rw [← bit] at known
      simpa [hk, high, none'] using known
  · exact fuseOne_sound hd hj hk e _

def tiedAll (D : Rel) (n : Nat) (P : List (Nat × Nat)) (T : List Tie) : Nat → List MemoryInst → List Fresh → MemRel →
    Option (List Fresh × MemRel)
  | _, [], E, J => some (E, J)
  | i, x :: B, E, J => match tiedOne D n P T i E J x with
    | none => none
    | some (E', J') => tiedAll D n P T (i + 1) B E' J'

theorem tiedAll_sound {D : Rel} {n : Nat} {P : List (Nat × Nat)} {T : List Tie} {ns : List Nat} {so sn : Regs} {mo : MemoryState}
    (hc : Chosen P T ns so) (hd : D.Holds so sn) : ∀ {B : List MemoryInst} {i : Nat} {E E' : List Fresh} {J J' : MemRel} {t : Regs}
      {mn : MemoryState}, J.Holds so mo mn → Known E so sn t → tiedAll D n P T i B E J = some (E', J') →
      ∃ y, memoryRun B (ns.drop i) ⟨t, mn⟩ = some y ∧ Known E' so sn y.regs ∧ J'.Holds so mo y.mem
  | [], _, _, _, _, _, _, _, hj, hk, e => by
    cases e
    exact ⟨_, rfl, hk, hj⟩
  | x :: B, i, E, E', J, J', t, mn, hj, hk, e => by
    rw [tiedAll] at e
    split at e
    · cases e
    · rename_i E₁ J₁ e₁
      obtain ⟨y, ey, k, j⟩ := tiedOne_sound hc hd hj hk e₁
      obtain ⟨z, ez, r⟩ := tiedAll_sound hc hd j k e
      refine ⟨z, ?_, r⟩
      have first : (ns.drop i).headD 0 = ns.getD i 0 := by
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
      rw [memoryRun, first, ey, List.tail_drop]
      exact ez

/-- Each execution takes its choices from some list. -/
theorem MemoryRuns.numbers {B : List MemoryInst} {x : World} {r : Option World} (h : MemoryRuns B x r) :
    ∃ ns, memoryRun B ns x = r := by
  induction h with
  | nil x => exact ⟨[], rfl⟩
  | @trap i rest x n e => exact ⟨[n], by simp only [memoryRun, List.headD_cons, e]⟩
  | @cons i rest x y n r e _ ih =>
    obtain ⟨ns, ih⟩ := ih
    exact ⟨n :: ns, by simp only [memoryRun, List.headD_cons, List.tail_cons, e, ih]⟩

/-! ## Search for the ties

No theorem is about this part. -/

/-- The bit `j` of the old choice `(w, d)` is the new bit `g`. The register width 0 marks a bit of a new choice. -/
def addTie (T : List Tie) (w d j : Nat) (g : Strand) : List Tie :=
  if (tieAt T w d j).isSome then T else
  match g with
  | .zero | .one =>
    let b := g == .one
    match T with
    | t :: R => match t.src with
      | .lit n => if t.w == w && t.d == d && t.lo + t.len == j then
          ⟨w, d, t.lo, t.len + 1, .lit (if b then n + 2 ^ t.len else n)⟩ :: R else ⟨w, d, j, 1, .lit b.toNat⟩ :: T
      | _ => ⟨w, d, j, 1, .lit b.toNat⟩ :: T
    | _ => ⟨w, d, j, 1, .lit b.toNat⟩ :: T
  | .bit 0 i k =>
    match T with
    | t :: R => if t.w == w && t.d == d && t.lo + t.len == j && t.src == .site i (k - t.len) && decide (t.len ≤ k) then
        ⟨w, d, t.lo, t.len + 1, t.src⟩ :: R else ⟨w, d, j, 1, .site i k⟩ :: T
    | _ => ⟨w, d, j, 1, .site i k⟩ :: T
  | _ => T

def addTies (P : List (Nat × Nat)) (T : List Tie) (old new : Nat → Strand) (n : Nat) : List Tie :=
  (List.range n).foldl (fun T i => match old i with
    | .bit w d j => if (w, d) ∈ P then addTie T w d j (new i) else T
    | _ => T) T

/-- The ties that the stores of the new side need, and the new registers. -/
def storeTies (D : Rel) (n : Nat) (P : List (Nat × Nat)) (J : MemRel) : Nat → List MemoryInst → List Fresh → List Tie →
    List Tie × List Fresh
  | _, [], E, T => (T, E)
  | i, x :: B, E, T =>
    match x with
    | .pure (.pick w d) => storeTies D n P J (i + 1) B (⟨w, d, none, some (.make [] w (.bit 0 i))⟩ :: E) T
    | .pure (.anyext v w d a) => storeTies D n P J (i + 1) B (⟨w, d, none, (bitsAt D J n E v a).map fun f =>
        .make f.roots w fun k => if k < v then f.bit k else .bit 0 i k⟩ :: E) T
    | .access e =>
      let T := if e.kind != .store then T else match e.spot (rootAt D J E), bitsAt D J n E e.w e.reg with
        | some (_, l), some f => (List.range l.size).foldl (fun T i => match J.partAt l i with
          | some (w, v, q) => addTies P T (fun t => (J.weave n w v).bit (8 * q + t)) (fun t => f.bit (8 * slot e.big l.size i + t)) 8
          | none => T) T
        | _, _ => T
      -- A vector access is also one access to its complete range. It can need the ties, so the search continues after it.
      match fuseOne D n E J x with
      | some (E', _) => storeTies D n P J (i + 1) B E' T
      | none => storeTies D n P J (i + 1) B (if e.kind == .store then E else ⟨e.w, e.reg, none, none⟩ :: E) T
    | x => match fuseOne D n E J x with
      | some (E', _) => storeTies D n P J (i + 1) B E' T
      | none => (T, E)

def findTies (D : Rel) (n : Nat) (P : List (Nat × Nat)) (J : MemRel) (outs : List (Nat × Nat × Nat)) (B : List MemoryInst) :
    List Tie :=
  let (T, E) := storeTies D n P J 0 B [] []
  outs.foldl (fun T o => match bitsAt D J n E o.1 o.2.2 with
    | some f => addTies P T (J.weave n o.1 o.2.1).bit f.bit o.1
    | none => T) T

end GMIR
