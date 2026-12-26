import GMIR.MemoryAlias
import GMIR.Fields

/-!
Accesses with other sizes on the new side (Phase 2.8, C3): merged and divided loads and stores, and forwarding of a
part of a stored value.

**Values.** A `Weave` says for each bit of a value where it comes from: it is 0, it is 1, or it is a bit of an old
register. Different bits can come from different registers, because a merged load has the bytes of several old loads.
A `Fact` of `LoadFacts.lean` has one root only. A weave has one of two meanings:

* `Weave.Up`, for the old side: if the value is defined, all roots are defined and the bits are right.
* `Weave.Down`, for the new side: if all roots are defined, the value is defined and the bits are right.

So an old value with the same bits and at least the roots of a new value is refined by it (`Weave.same_refines`).
A merged store of two different values fails here: one poison value makes the complete new value poison, and the old
side has written the bytes of the other value.

**Accesses.** The rule `MemorySim.weave` runs a list of new instructions and no old one. Each new access needs

* a permission of an old access that ran for each of its bytes. So no byte is read or written that the old side has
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

/-! ## Bits of several registers -/

inductive Strand where
  | zero
  | one
  | bit (w q j : Nat)
  | any
  deriving DecidableEq, Repr

def Strand.Is (b : Strand) (x : Bool) (s : Regs) : Prop :=
  match b with
  | .zero => x = false
  | .one => x = true
  | .bit w q j => ∃ v, s w q = .val v ∧ x = v.getLsbD j
  | .any => True

structure Weave where
  roots : List (Nat × Nat)
  bits : List Strand
  deriving DecidableEq, Repr

namespace Weave

def bit (f : Weave) (i : Nat) : Strand := bitAt f.bits i .any

def make (roots : List (Nat × Nat)) (w : Nat) (g : Nat → Strand) : Weave := ⟨roots, (List.range w).map g⟩

theorem bit_make {roots : List (Nat × Nat)} {w : Nat} {g : Nat → Strand} {i : Nat} (h : i < w) :
    (make roots w g).bit i = g i := by
  simp [bit, make, bitAt_eq_getD, List.getD, h]

def Live (f : Weave) (s : Regs) : Prop := ∀ r ∈ f.roots, s r.1 r.2 ≠ .poison

def Bits (f : Weave) (s : Regs) {w : Nat} (b : BitVec w) : Prop := ∀ i, i < w → (f.bit i).Is (b.getLsbD i) s

/-- What a weave says about a value of the old side. -/
def Up (f : Weave) (s : Regs) {w : Nat} (y : Value w) : Prop := ∀ b, y = .val b → f.Live s ∧ f.Bits s b

/-- What a weave says about a value of the new side. The roots are registers of the old side. -/
def Down (f : Weave) (s : Regs) {w : Nat} (y : Value w) : Prop := f.Live s → ∃ b, y = .val b ∧ f.Bits s b

/-- One of the two meanings, for theorems about both. -/
def Of (up : Bool) (f : Weave) (s : Regs) {w : Nat} (y : Value w) : Prop := if up then f.Up s y else f.Down s y

end Weave

def Strand.and : Strand → Strand → Strand
  | .zero, _ | _, .zero => .zero
  | .one, b | b, .one => b
  | a, b => if a = b then a else .any

def Strand.or : Strand → Strand → Strand
  | .one, _ | _, .one => .one
  | .zero, b | b, .zero => b
  | a, b => if a = b then a else .any

def Strand.xor : Strand → Strand → Strand
  | .zero, b | b, .zero => b
  | .one, .one => .zero
  | _, _ => .any

theorem Strand.Is.same {b : Strand} {x y : Bool} {s : Regs} (h : b.Is x s) (g : b.Is y s) (k : b ≠ .any) : x = y := by
  cases b with
  | any => exact absurd rfl k
  | zero | one => exact Eq.trans h (Eq.symm g)
  | bit w q j =>
    obtain ⟨v, e, rfl⟩ := h
    obtain ⟨v', e', rfl⟩ := g
    rw [e] at e'
    cases e'
    rfl

theorem Strand.and_is {a b : Strand} {x y : Bool} {s : Regs} (h : a.Is x s) (g : b.Is y s) : (a.and b).Is (x && y) s := by
  cases a <;> cases b <;> try (simp_all [Strand.and, Strand.Is]; done)
  rename_i w q j w' q' j'
  unfold Strand.and
  split
  · rename_i e
    rw [← e] at g
    rw [← h.same g (by simp), Bool.and_self]
    exact h
  · trivial

theorem Strand.or_is {a b : Strand} {x y : Bool} {s : Regs} (h : a.Is x s) (g : b.Is y s) : (a.or b).Is (x || y) s := by
  cases a <;> cases b <;> try (simp_all [Strand.or, Strand.Is]; done)
  rename_i w q j w' q' j'
  unfold Strand.or
  split
  · rename_i e
    rw [← e] at g
    rw [← h.same g (by simp), Bool.or_self]
    exact h
  · trivial

theorem Strand.xor_is {a b : Strand} {x y : Bool} {s : Regs} (h : a.Is x s) (g : b.Is y s) : (a.xor b).Is (x ^^ y) s := by
  cases a <;> cases b <;> simp_all [Strand.xor, Strand.Is]

def Op.strand : Op → Option (Strand → Strand → Strand)
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | _ => none

theorem Op.strand_sound {op : Op} {k : Strand → Strand → Strand} (e : op.strand = some k) {w : Nat} (x y : Value w) :
    ∃ f : BitVec w → BitVec w → BitVec w, op.eval x y = strict2 f x y ∧
      ∀ (a b : BitVec w) (i : Nat) (p q : Strand) (s : Regs), p.Is (a.getLsbD i) s → q.Is (b.getLsbD i) s →
        (k p q).Is ((f a b).getLsbD i) s := by
  cases op <;> simp only [Op.strand, Option.some.injEq, reduceCtorEq] at e
  · subst e
    refine ⟨(· &&& ·), by cases x <;> cases y <;> rfl, fun a b i p q s h g => ?_⟩
    rw [BitVec.getLsbD_and]; exact Strand.and_is h g
  · subst e
    refine ⟨(· ||| ·), by cases x <;> cases y <;> rfl, fun a b i p q s h g => ?_⟩
    rw [BitVec.getLsbD_or]; exact Strand.or_is h g
  · subst e
    refine ⟨(· ^^^ ·), by cases x <;> cases y <;> rfl, fun a b i p q s h g => ?_⟩
    rw [BitVec.getLsbD_xor]; exact Strand.xor_is h g

namespace Weave

theorem Of.map {up : Bool} {f : Weave} {s : Regs} {v w : Nat} {x : Value v} {g : Nat → Strand} {op : BitVec v → BitVec w}
    (h : f.Of up s x) (bits : ∀ a : BitVec v, f.Bits s a → ∀ i, i < w → (g i).Is ((op a).getLsbD i) s) :
    (make f.roots w g).Of up s (match x with | .poison => .poison | .val a => .val (op a)) := by
  cases up with
  | true =>
    intro b e
    cases x with
    | poison => cases e
    | val a =>
      cases e
      obtain ⟨live, ha⟩ := h a rfl
      exact ⟨live, fun i hi => by rw [bit_make hi]; exact bits a ha i hi⟩
  | false =>
    intro live
    obtain ⟨a, rfl, ha⟩ := h live
    exact ⟨op a, rfl, fun i hi => by rw [bit_make hi]; exact bits a ha i hi⟩

theorem Of.zip {up : Bool} {f g : Weave} {s : Regs} {w u : Nat} {x y : Value w} {k : Nat → Strand}
    {op : BitVec w → BitVec w → BitVec u} (h : f.Of up s x) (h' : g.Of up s y)
    (bits : ∀ a b : BitVec w, f.Bits s a → g.Bits s b → ∀ i, i < u → (k i).Is ((op a b).getLsbD i) s) :
    (make (f.roots ++ g.roots) u k).Of up s (strict2 op x y) := by
  cases up with
  | true =>
    intro c e
    cases x with
    | poison => cases e
    | val a =>
      cases y with
      | poison => cases e
      | val b =>
        cases e
        obtain ⟨l1, ha⟩ := h a rfl
        obtain ⟨l2, hb⟩ := h' b rfl
        refine ⟨fun r m => (List.mem_append.1 m).elim (l1 r) (l2 r), fun i hi => ?_⟩
        rw [bit_make hi]
        exact bits a b ha hb i hi
  | false =>
    intro live
    obtain ⟨a, rfl, ha⟩ := h fun r m => live r (List.mem_append_left _ m)
    obtain ⟨b, rfl, hb⟩ := h' fun r m => live r (List.mem_append_right _ m)
    exact ⟨op a b, rfl, fun i hi => by rw [bit_make hi]; exact bits a b ha hb i hi⟩

/-- The number of a value whose bits are all constants. -/
def number (f : Weave) (w : Nat) : Option Nat :=
  if f.roots = [] ∧ ((List.range w).all fun i => f.bit i == .zero || f.bit i == .one) = true then
    some (total (fun i => f.bit i == .one) w) else none

theorem Bits.number {f : Weave} {s : Regs} {w n : Nat} {b : BitVec w} (h : f.Bits s b) (e : f.number w = some n) :
    b.toNat = n := by
  unfold Weave.number at e
  split at e
  · rename_i c
    cases e
    have known := c.2
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at known
    have eq : b.toNat % 2 ^ w = b.toNat := Nat.mod_eq_of_lt b.isLt
    apply Nat.le_antisymm
    · rw [← eq]
      refine le_total w fun i hi p => ?_
      have := h i hi
      rcases known i hi with k | k
      · rw [k] at this
        have t : b.toNat.testBit i = false := this
        rw [t] at p; cases p
      · simp [k]
    · rw [← eq]
      refine total_le w fun i hi p => ?_
      have := h i hi
      rw [beq_iff_eq.1 p] at this
      exact this
  · cases e

/-- The value of a shift, if the amount is a known number below the width. -/
theorem Of.shift {up : Bool} {f g : Weave} {s : Regs} {v w k : Nat} {x : Value w} {y : Value v} {h : Nat → Strand}
    {op : BitVec w → Nat → BitVec w} (hx : f.Of up s x) (hy : g.Of up s y) (e : g.number v = some k) (small : k < w)
    (bits : ∀ a : BitVec w, f.Bits s a → ∀ i, i < w → (h i).Is ((op a k).getLsbD i) s) :
    (make f.roots w h).Of up s (GMIR.shift op x y) := by
  have none' : g.roots = [] := by
    unfold Weave.number at e
    split at e
    · rename_i c; exact c.1
    · cases e
  cases up with
  | true =>
    intro c e'
    cases x with
    | poison => cases e'
    | val a =>
      cases y with
      | poison => cases e'
      | val b =>
        obtain ⟨live, ha⟩ := hx a rfl
        obtain ⟨_, hb⟩ := hy b rfl
        simp only [GMIR.shift, hb.number e, small, ite_true, Value.val.injEq] at e'
        subst e'
        refine ⟨live, fun i hi => ?_⟩
        rw [bit_make hi]
        exact bits a ha i hi
  | false =>
    intro live
    obtain ⟨a, rfl, ha⟩ := hx live
    obtain ⟨b, rfl, hb⟩ := hy fun r m => by rw [none'] at m; cases m
    refine ⟨op a k, by simp only [GMIR.shift, hb.number e, small, ite_true], fun i hi => ?_⟩
    rw [bit_make hi]
    exact bits a ha i hi

/-- No bit is unknown. -/
def known (f : Weave) (w : Nat) : Bool := (List.range w).all fun i => f.bit i != .any

/-- The first `n` bits from `i` of `f` are the known bits from `j` of `g`. -/
def agree (f g : Weave) (i j n : Nat) : Bool := (List.range n).all fun t => f.bit (i + t) == g.bit (j + t) && f.bit (i + t) != .any

/-- `f` of an old value and `g` of a new value of the width `w`. -/
def same (f g : Weave) (w : Nat) : Bool := g.roots.all (fun r => decide (r ∈ f.roots)) && f.agree g 0 0 w

theorem same_refines {f g : Weave} {s : Regs} {w : Nat} {x y : Value w} (e : f.same g w = true) (h : f.Up s x)
    (k : g.Down s y) : GMIR.Refines x y := by
  simp only [same, agree, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq, bne_iff_ne,
    ne_eq, Nat.zero_add] at e
  obtain ⟨roots, bits⟩ := e
  cases x with
  | poison => trivial
  | val a =>
    obtain ⟨live, ha⟩ := h a rfl
    obtain ⟨b, rfl, hb⟩ := k fun r m => live r (roots r m)
    have : a = b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      obtain ⟨eq, no⟩ := bits i hi
      exact (ha i hi).same (by rw [eq]; exact hb i hi) no
    rw [this]
    exact .refl _

/-- The number with the byte 1 in each of `m` bytes. -/
def ones : Nat → Nat
  | 0 => 0
  | m + 1 => 2 ^ 8 * ones m + 1

/-- A number of one byte times `ones` has this byte in each byte. -/
theorem testBit_ones {a : Nat} (small : a < 2 ^ 8) : ∀ m i, (a * ones m).testBit i = (decide (i < 8 * m) && a.testBit (i % 8))
  | 0, i => by simp [ones]
  | m + 1, i => by
    rw [show a * ones (m + 1) = 2 ^ 8 * (a * ones m) + a by simp only [ones]; rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_one]]
    rw [Nat.testBit_two_pow_mul_add _ small, testBit_ones small m]
    by_cases c : i < 8
    · rw [ite_eq_left c, Nat.mod_eq_of_lt c, show decide (i < 8 * (m + 1)) = true from decide_eq_true (by omega), Bool.true_and]
    · rw [ite_eq_right c, show (i - 8) % 8 = i % 8 by omega]
      congr 1
      exact decide_eq_decide.2 (by omega)

/-- `f` is a value of one byte, and `g` has the byte 1 in each byte. LLVM repeats the byte of a fill with this product
    (LegalizerHelper.cpp:11139, getMemsetValue). -/
def splats (f g : Weave) (w : Nat) : Bool :=
  w % 8 == 0 && (List.range w).all fun i => (i < 8 || f.bit i == .zero) && g.bit i == if i % 8 = 0 then .one else .zero

theorem splats_mul {f g : Weave} {s : Regs} {w : Nat} (e : f.splats g w = true) {a b : BitVec w} (ha : f.Bits s a) (hb : g.Bits s b)
    (i : Nat) (hi : i < w) : (f.bit (i % 8)).Is ((a * b).getLsbD i) s := by
  simp only [splats, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at e
  obtain ⟨whole, bits⟩ := e
  have small : a.toNat < 2 ^ 8 := by
    refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
    by_cases c : j < w
    · rcases (bits j c).1 with k | k
      · omega
      · have := ha j c
        rw [k] at this
        exact this
    · exact BitVec.getLsbD_of_ge a j (by omega)
  have value : b.toNat = ones (w / 8) := by
    apply Nat.eq_of_testBit_eq
    intro j
    have o := testBit_ones (a := 1) (by decide) (w / 8) j
    rw [Nat.one_mul] at o
    rw [o]
    by_cases c : j < w
    · have := hb j c
      rw [(bits j c).2] at this
      rw [show decide (j < 8 * (w / 8)) = true from decide_eq_true (by omega), Bool.true_and]
      show b.getLsbD j = _
      split at this
      · rename_i z; rw [z]; exact this
      · rename_i z
        have no : ∀ k, k < 8 → k ≠ 0 → Nat.testBit 1 k = false := by decide
        rw [show b.getLsbD j = false from this, no _ (by omega) z]
    · rw [show decide (j < 8 * (w / 8)) = false from decide_eq_false (by omega), Bool.false_and]
      exact BitVec.getLsbD_of_ge b j (by omega)
  have low := ha (i % 8) (by omega)
  have eq : (a * b).getLsbD i = a.getLsbD (i % 8) := by
    show (a * b).toNat.testBit i = _
    rw [BitVec.toNat_mul, Nat.testBit_mod_two_pow, value, testBit_ones small]
    simp only [hi, show i < 8 * (w / 8) by omega, decide_true, Bool.true_and]
    rfl
  rw [eq]
  exact low

/-- Both immediate extraction and unmerge preserve the dependencies of the whole value. -/
def slice (v w k : Nat) (f : Weave) : Weave :=
  make f.roots w fun i => if k + i < v then f.bit (k + i) else .zero

theorem Of.slice {up : Bool} {f : Weave} {s : Regs} {v : Nat} {x : Value v}
    (h : f.Of up s x) (w k : Nat) : (f.slice v w k).Of up s (extractBits (v := w) k x) := by
  have r := h.map (w := w) (op := fun a => (a >>> k).setWidth w)
    (g := fun i => if k + i < v then f.bit (k + i) else .zero) (by
      intro a ha i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      split
      · exact ha _ (by assumption)
      · exact BitVec.getLsbD_of_ge _ _ (by omega))
  cases x <;> exact r

/-- The low operand and the remaining operands of a strict merge.
Even a bit taken solely from the low operand depends on the definedness of the rest. -/
def prepend (v w : Nat) (f g : Weave) : Weave :=
  make (f.roots ++ g.roots) w fun i => if i < v then f.bit i else g.bit (i - v)

theorem Of.prepend {up : Bool} {f g : Weave} {s : Regs} {v w : Nat} {x : Value v} {y : Value w}
    (h : f.Of up s x) (k : g.Of up s y) : (f.prepend v w g).Of up s (mergeStep v x y) := by
  have bits (a : BitVec v) (b : BitVec w) (ha : f.Bits s a) (hb : g.Bits s b) :
      (f.prepend v w g).Bits s (a.setWidth w ||| (b <<< v)) := by
    intro i hi
    unfold Weave.prepend
    rw [bit_make hi, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
    by_cases low : i < v
    · simpa [hi, low] using ha i low
    · rw [BitVec.getLsbD_of_ge a i (by omega)]
      simpa [hi, low] using hb (i - v) (by omega)
  cases up with
  | true =>
    intro c e
    cases x with
    | poison => cases e
    | val a =>
      cases y with
      | poison => cases e
      | val b =>
        cases e
        obtain ⟨l, ha⟩ := h a rfl
        obtain ⟨r, hb⟩ := k b rfl
        exact ⟨fun z m => (List.mem_append.1 m).elim (l z) (r z), bits a b ha hb⟩
  | false =>
    intro live
    obtain ⟨a, rfl, ha⟩ := h fun z m => live z (List.mem_append_left _ m)
    obtain ⟨b, rfl, hb⟩ := k fun z m => live z (List.mem_append_right _ m)
    exact ⟨_, rfl, bits a b ha hb⟩

end Weave

mutual
/-- The weave of an operation. `none` has no rule. -/
def Expr.weave (look : Nat → Nat → Option Weave) : {w : Nat} → Expr w → Option Weave
  | w, .input r => look w r
  | w, .lit c => some (.make [] w fun i => if c.getLsbD i then .one else .zero)
  | w, .resize (m := v) signed a => (a.weave look).bind fun f =>
    if signed ∧ v = 0 then none else
      some (.make f.roots w fun i => if i < v then f.bit i else if signed then f.bit (v - 1) else .zero)
  | w, .sextInReg k a => (a.weave look).bind fun f =>
    if 0 < k ∧ k ≤ w then some (.make f.roots w fun i => if i < k then f.bit i else f.bit (k - 1)) else none
  | w, .bin op a b => (a.weave look).bind fun f => (b.weave look).bind fun g => match op.strand with
    | some k => some (.make (f.roots ++ g.roots) w fun i => k (f.bit i) (g.bit i))
    | none => if op = .mul ∧ f.splats g w = true then some (.make (f.roots ++ g.roots) w fun i => f.bit (i % 8)) else none
  | w, .shl (m := v) a b => (a.weave look).bind fun f => (b.weave look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.roots w fun i => if i < k then .zero else f.bit (i - k)) else none
  | w, .lshr (m := v) a b => (a.weave look).bind fun f => (b.weave look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.roots w fun i => if i + k < w then f.bit (i + k) else .zero) else none
  | w, .ashr (m := v) a b => (a.weave look).bind fun f => (b.weave look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.roots w fun i => if i + k < w then f.bit (i + k) else f.bit (w - 1)) else none
  | w, .merge xs => xs.weave look w
  | w, .extract (m := v) k a => (a.weave look).map (Weave.slice v w k)
  | w, .part (m := v) a k => (a.weave look).map (Weave.slice v w (k * w))
  | _, _ => none

def Pieces.weave (look : Nat → Nat → Option Weave) (w : Nat) : {v : Nat} → Pieces v → Option Weave
  | v, .last a => (a.weave look).map fun f => f.prepend v w (.make [] w fun _ => .zero)
  | v, .more a rest => (a.weave look).bind fun f => (rest.weave look w).map (f.prepend v w)
end

mutual
/-- **Soundness of `Expr.weave`**, for both meanings. -/
theorem Expr.weave_sound {up : Bool} {look : Nat → Nat → Option Weave} {s t : Regs}
    (ok : ∀ w r f, look w r = some f → f.Of up s (t w r)) :
    {w : Nat} → (e : Expr w) → (f : Weave) → e.weave look = some f → f.Of up s (e.eval t.env)
  | w, .input r, f, h => ok w r f h
  | w, .lit c, f, h => by
    simp only [Expr.weave, Option.some.injEq] at h
    subst h
    have bits : (Weave.make [] w fun i => if c.getLsbD i then .one else .zero).Bits s c := fun i hi => by
      rw [Weave.bit_make hi]
      cases e : c.getLsbD i <;> simp [Strand.Is]
    cases up with
    | true => intro b e; cases e; exact ⟨fun r m => (nomatch m), bits⟩
    | false => exact fun _ => ⟨c, rfl, bits⟩
  | w, .resize (m := v) signed a, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, h⟩ := h
    split at h
    · cases h
    · rename_i pos
      cases h
      have r := (Expr.weave_sound ok a g eg).map (w := w) (op := fun x => if signed then x.signExtend w else x.setWidth w)
        (g := fun i => if i < v then g.bit i else if signed then g.bit (v - 1) else .zero) (by
          intro x hx i hi
          cases signed with
          | false =>
            simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
            split
            · exact hx i (by assumption)
            · exact BitVec.getLsbD_of_ge _ _ (by omega)
          | true =>
            simp only [ite_true, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
            split
            · exact hx i (by assumption)
            · have p : 0 < v := by
                simp only [true_and] at pos
                omega
              rw [BitVec.msb_eq_getLsbD_last]
              exact hx (v - 1) (by omega))
      simp only [Expr.eval]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val b => rw [x] at r; exact r
  | w, .sextInReg k a, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, h⟩ := h
    split at h
    · rename_i pos
      cases h
      have r := (Expr.weave_sound ok a g eg).map (w := w) (op := fun x => (x.setWidth k).signExtend w)
        (g := fun i => if i < k then g.bit i else g.bit (k - 1)) (by
          intro x hx i hi
          simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
          split
          · rename_i low
            simp only [BitVec.getLsbD_setWidth, low, decide_true, Bool.true_and]
            exact hx i hi
          · rw [BitVec.msb_eq_getLsbD_last]
            simp only [BitVec.getLsbD_setWidth, show k - 1 < k by omega, decide_true, Bool.true_and]
            exact hx (k - 1) (by omega))
      simp only [Expr.eval]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val b => rw [x] at r; exact r
    · cases h
  | w, .bin op a b, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨fa, ea, fb, eb, h⟩ := h
    split at h
    · rename_i k ek
      cases h
      obtain ⟨g, eq, bits⟩ := Op.strand_sound ek (a.eval t.env) (b.eval t.env)
      simp only [Expr.eval]
      rw [eq]
      exact (Expr.weave_sound ok a fa ea).zip (Expr.weave_sound ok b fb eb) fun x y hx hy i hi =>
        bits x y i _ _ s (hx i hi) (hy i hi)
    · split at h
      · rename_i c
        obtain ⟨rfl, c⟩ := c
        cases h
        simp only [Expr.eval]
        rw [show Op.mul.eval (a.eval t.env) (b.eval t.env) = strict2 (· * ·) (a.eval t.env) (b.eval t.env) by
          cases a.eval t.env <;> cases b.eval t.env <;> rfl]
        exact (Expr.weave_sound ok a fa ea).zip (Expr.weave_sound ok b fb eb) fun x y hx hy i hi =>
          Weave.splats_mul c hx hy i hi
      · cases h
  | w, .shl (m := v) a b, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      refine Weave.Of.shift (Expr.weave_sound ok a g eg) (Expr.weave_sound ok b fb eb) ek small fun x hx i hi => ?_
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      split
      · rename_i c; simp [Strand.Is, c]
      · rename_i c; simp only [c, decide_false, Bool.not_false, Bool.true_and]; exact hx _ (by omega)
    · cases h
  | w, .lshr (m := v) a b, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      refine Weave.Of.shift (Expr.weave_sound ok a g eg) (Expr.weave_sound ok b fb eb) ek small fun x hx i hi => ?_
      simp only [BitVec.getLsbD_ushiftRight]
      split
      · rename_i c; rw [Nat.add_comm k i]; exact hx _ c
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · cases h
  | w, .ashr (m := v) a b, f, h => by
    simp only [Expr.weave, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      refine Weave.Of.shift (Expr.weave_sound ok a g eg) (Expr.weave_sound ok b fb eb) ek small fun x hx i hi => ?_
      simp only [BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
      rw [Nat.add_comm k i]
      split
      · rename_i c; exact hx _ c
      · rw [BitVec.msb_eq_getLsbD_last]; exact hx (w - 1) (by omega)
    · cases h
  | w, .merge xs, f, h => by
    simp only [Expr.weave] at h
    simp only [Expr.eval]
    exact Pieces.weave_sound ok xs f h
  | w, .extract k a, f, h => by
    simp only [Expr.weave, Option.map_eq_some_iff] at h
    obtain ⟨g, eg, rfl⟩ := h
    rw [Expr.eval]
    exact (Expr.weave_sound ok a g eg).slice w k
  | w, .part a k, f, h => by
    simp only [Expr.weave, Option.map_eq_some_iff] at h
    obtain ⟨g, eg, rfl⟩ := h
    rw [Expr.eval]
    exact (Expr.weave_sound ok a g eg).slice w (k * w)
  | _, .requireBit .., _, h | _, .within .., _, h | _, .mulLow .., _, h | _, .maskedField .., _, h
  | _, .classMask .., _, h | _, .fraction .., _, h | _, .exponent .., _, h | _, .scaledNibble .., _, h
  | _, .orc .., _, h | _, .division .., _, h | _, .rotateBy .., _, h | _, .shlSat .., _, h | _, .cmp3 .., _, h
  | _, .fpSign .., _, h | _, .copySign .., _, h | _, .fpClass .., _, h | _, .truth .., _, h | _, .fcmp .., _, h | _, .fpResize .., _, h
  | _, .fromFPSat .., _, h | _, .fromFP .., _, h | _, .toFP .., _, h | _, .abs .., _, h | _, .select .., _, h
  | _, .truncSat .., _, h | _, .insert .., _, h | _, .bfx .., _, h
  | _, .count .., _, h | _, .reverse .., _, h | _, .funnelShift .., _, h | _, .carryLow .., _, h
  | _, .carryOut .., _, h | _, .wrapped .., _, h | _, .overflow .., _, h | _, .cmp .., _, h => by simp [Expr.weave] at h

theorem Pieces.weave_sound {up : Bool} {look : Nat → Nat → Option Weave} {s t : Regs}
    (ok : ∀ w r f, look w r = some f → f.Of up s (t w r)) :
    {v w : Nat} → (xs : Pieces v) → (f : Weave) → xs.weave look w = some f → f.Of up s (xs.eval (w := w) t.env)
  | v, w, .last a, f, h => by
    simp only [Pieces.weave, Option.map_eq_some_iff] at h
    obtain ⟨g, eg, rfl⟩ := h
    have zero : (Weave.make [] w fun _ => .zero).Of up s (.val (0 : BitVec w)) := by
      have bits : (Weave.make [] w fun _ => .zero).Bits s (0 : BitVec w) := by
        intro i hi
        rw [Weave.bit_make hi]
        simp [Strand.Is]
      cases up with
      | false => exact fun _ => ⟨_, rfl, bits⟩
      | true => intro b e; cases e; exact ⟨(fun _ m => nomatch m), bits⟩
    rw [Pieces.eval_last, show resizeVal (w := w) false (a.eval t.env) =
        mergeStep v (a.eval t.env) (.val (0 : BitVec w)) by cases a.eval t.env <;> simp [resizeVal, mergeStep]]
    exact (Expr.weave_sound ok a g eg).prepend zero
  | v, w, .more a rest, f, h => by
    simp only [Pieces.weave, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, eg, k, ek, rfl⟩ := h
    rw [Pieces.eval_more]
    exact (Expr.weave_sound ok a g eg).prepend (Pieces.weave_sound ok rest k ek)
end

end GMIR
