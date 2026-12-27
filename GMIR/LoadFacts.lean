import GMIR.MemoryEffect
import GMIR.Mono

/-!
Bit facts of values that come from one register (Phase 2.8, B2): known bits, ranges, sign bits and bits
that no rule fixes.

A `Fact` says for each bit of a value where it comes from: it is 0, it is 1, it is a bit of the root
register, or nothing is known (`any`). The root is normally the register that a load wrote, so the fact is about
the value of that execution of the load. No fact comes from the text of a memory operand.

* An extension with zeros gives a range and known bits. An extension of the sign gives repeated sign bits.
* The high bits of an extension without a rule are `any`. They are never 0.
* A value with a root is poison exactly if the root is poison. A value without a root is not poison.

`Expr.fact` computes the fact of an operation and `Expr.fact_sound` proves it, so the kernel can decide a
statement about bits with one evaluation.
-/

namespace GMIR

inductive Bit where
  | zero
  | one
  | src (j : Nat)
  | any
  deriving DecidableEq, Repr

/-- The bit has the value `x`, if the root has the bits `src`. -/
def Bit.Is (b : Bit) (x : Bool) (src : Nat → Bool) : Prop :=
  match b with
  | .zero => x = false
  | .one => x = true
  | .src j => x = src j
  | .any => True

structure Fact where
  root : Option (Nat × Nat)
  bits : List Bit
  deriving DecidableEq, Repr

/-- Computing suffix i+1 from suffix i lets kernel reduction share the traversal
    when checking every bit of a wide load. -/
def bitAt {α : Type} (xs : List α) (i : Nat) (fallback : α) : α :=
  (Nat.repeat List.tail i xs).headD fallback

theorem bitAt_eq_getD {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    bitAt xs i fallback = xs.getD i fallback := by
  have suffix : Nat.repeat List.tail i xs = xs.drop i := by
    induction i with
    | zero => simp [Nat.repeat]
    | succ i ih => rw [Nat.repeat, ih, List.tail_drop]
  simp [bitAt, suffix, List.getD]

/-- Single-root facts and multi-root weaves use the same bit positions for casts. -/
def resizeBit {α : Type} (bit : Nat → α) (zero : α) (v : Nat) (signed : Bool) (i : Nat) : α :=
  if i < v then bit i else if signed then bit (v - 1) else zero

theorem resizeBit_sound {α : Type} (bit : Nat → α) (isBit : α → Bool → Prop)
    {zero : α} (hz : isBit zero false) {v w : Nat} {signed : Bool} (pos : ¬ (signed ∧ v = 0))
    (x : BitVec v) (hx : ∀ i, i < v → isBit (bit i) (x.getLsbD i)) (i : Nat) (hi : i < w) :
    isBit (resizeBit bit zero v signed i) ((if signed then x.signExtend w else x.setWidth w).getLsbD i) := by
  unfold resizeBit
  cases signed with
  | false =>
    simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    split
    · exact hx i (by assumption)
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      exact hz
  | true =>
    simp only [ite_true, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
    split
    · exact hx i (by assumption)
    · simp only [true_and] at pos
      rw [BitVec.msb_eq_getLsbD_last]
      exact hx (v - 1) (by omega)

def sextBit {α : Type} (bit : Nat → α) (k i : Nat) : α :=
  if i < k then bit i else bit (k - 1)

theorem sextBit_sound {α : Type} (bit : Nat → α) (isBit : α → Bool → Prop)
    {k w : Nat} (pos : 0 < k ∧ k ≤ w) (x : BitVec w)
    (hx : ∀ i, i < w → isBit (bit i) (x.getLsbD i)) (i : Nat) (hi : i < w) :
    isBit (sextBit bit k i) (((x.setWidth k).signExtend w).getLsbD i) := by
  simp only [sextBit, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  split
  · rename_i low
    simp only [BitVec.getLsbD_setWidth, low, decide_true, Bool.true_and]
    exact hx i hi
  · rw [BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_setWidth, show k - 1 < k by omega, decide_true, Bool.true_and]
    exact hx (k - 1) (by omega)

def Fact.bit (f : Fact) (i : Nat) : Bit := bitAt f.bits i .any

def Fact.make (root : Option (Nat × Nat)) (w : Nat) (g : Nat → Bit) : Fact := ⟨root, (List.range w).map g⟩

theorem Fact.bit_make {root : Option (Nat × Nat)} {w : Nat} {g : Nat → Bit} {i : Nat} (h : i < w) :
    (Fact.make root w g).bit i = g i := by
  simp [Fact.bit, Fact.make, bitAt_eq_getD, List.getD, h]

/-- The bits of the root. `none` if the root is poison. -/
def Fact.source (f : Fact) (s : Regs) : Option (Nat → Bool) :=
  match f.root with
  | none => some fun _ => false
  | some (v, x) =>
    match s v x with
    | .poison => none
    | .val a => some a.getLsbD

def Fact.Bits (f : Fact) (src : Nat → Bool) {w : Nat} (b : BitVec w) : Prop :=
  ∀ i, i < w → (f.bit i).Is (b.getLsbD i) src

/-- The fact holds for the value `y`. The root is a register of `s`. -/
def Fact.Of (f : Fact) (s : Regs) {w : Nat} (y : Value w) : Prop :=
  match f.source s with
  | none => y = .poison
  | some src => ∃ b, y = .val b ∧ f.Bits src b

/-- A fact without a root names no bit of a root. -/
def Fact.fits (f : Fact) (w : Nat) : Bool :=
  f.root.isSome || (List.range w).all fun i => match f.bit i with
    | .src _ => false
    | _ => true

theorem Fact.Bits.free {f : Fact} {w : Nat} (k : f.fits w = true) (r : f.root = none) {src src' : Nat → Bool}
    {b : BitVec w} (h : f.Bits src b) : f.Bits src' b := by
  intro i hi
  simp only [Fact.fits, r, Option.isSome_none, Bool.false_or, List.all_eq_true, List.mem_range] at k
  have p := h i hi
  have q := k i hi
  cases c : f.bit i with
  | src j => simp [c] at q
  | zero | one | any => rw [c] at p; exact p

/-- No bit is unknown. -/
def Fact.known (f : Fact) (w : Nat) : Bool := (List.range w).all fun i => f.bit i != .any

/-- Two values with one complete fact are equal. -/
theorem Fact.Of.unique {f : Fact} {s : Regs} {w : Nat} {x y : Value w} (h : f.Of s x) (g : f.Of s y)
    (k : f.known w = true) : x = y := by
  unfold Fact.Of at h g
  cases e : f.source s with
  | none => rw [e] at h g; exact h.trans g.symm
  | some src =>
    rw [e] at h g
    obtain ⟨a, rfl, ha⟩ := h
    obtain ⟨b, rfl, hb⟩ := g
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have p := ha i hi
    have q := hb i hi
    have n := List.all_eq_true.1 k i (List.mem_range.2 hi)
    cases c : f.bit i with
    | any => simp [c] at n
    | zero | one | src => rw [c] at p q; exact p.trans q.symm

/-! ## Ranges -/

theorem mod_step (y n : Nat) : y % 2 ^ (n + 1) = y % 2 ^ n + if y.testBit n then 2 ^ n else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ n) with e | e <;> simp [e]

def total (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => total p n + if p n then 2 ^ n else 0

theorem le_total {y : Nat} {p : Nat → Bool} : ∀ n, (∀ i, i < n → y.testBit i = true → p i = true) → y % 2 ^ n ≤ total p n
  | 0, _ => by simp [Nat.mod_one]
  | n+1, h => by
    have ih := le_total n fun i hi => h i (by omega)
    rw [mod_step, total]
    cases c : y.testBit n with
    | false => simp only [Bool.false_eq_true, ite_false]; omega
    | true => simp only [h n (by omega) c, ite_true]; omega

theorem total_le {y : Nat} {p : Nat → Bool} : ∀ n, (∀ i, i < n → p i = true → y.testBit i = true) → total p n ≤ y % 2 ^ n
  | 0, _ => by simp [total]
  | n+1, h => by
    have ih := total_le n fun i hi => h i (by omega)
    rw [mod_step, total]
    cases c : p n with
    | false => simp only [Bool.false_eq_true, ite_false]; omega
    | true => simp only [h n (by omega) c, ite_true]; omega

/-- The smallest and the largest number with these bits. -/
def Fact.low (f : Fact) (w : Nat) : Nat := total (fun i => f.bit i == .one) w
def Fact.high (f : Fact) (w : Nat) : Nat := total (fun i => f.bit i != .zero) w

/-- **Range.** The known bits bound the number. -/
theorem Fact.Bits.range {f : Fact} {src : Nat → Bool} {w : Nat} {b : BitVec w} (h : f.Bits src b) :
    f.low w ≤ b.toNat ∧ b.toNat ≤ f.high w := by
  have e : b.toNat % 2 ^ w = b.toNat := Nat.mod_eq_of_lt b.isLt
  constructor
  · rw [← e]
    refine total_le w fun i hi p => ?_
    have := h i hi
    rw [beq_iff_eq.1 p] at this
    exact this
  · rw [← e]
    refine le_total w fun i hi p => ?_
    have := h i hi
    cases c : f.bit i with
    | zero =>
      rw [c] at this
      have t : b.toNat.testBit i = false := this
      rw [t] at p; cases p
    | one | src | any => rfl

/-! ## Operations -/

/-- The root of an operation on two values. A second root has no rule. -/
def joinRoot (a b : Option (Nat × Nat)) : Option (Option (Nat × Nat)) :=
  match a, b with
  | none, r => some r
  | r, none => some r
  | some x, some y => if x = y then some (some x) else none

def Bit.and : Bit → Bit → Bit
  | .zero, _ | _, .zero => .zero
  | .one, b | b, .one => b
  | .src i, .src j => if i = j then .src i else .any
  | _, _ => .any

def Bit.or : Bit → Bit → Bit
  | .one, _ | _, .one => .one
  | .zero, b | b, .zero => b
  | .src i, .src j => if i = j then .src i else .any
  | _, _ => .any

def Bit.xor : Bit → Bit → Bit
  | .zero, b | b, .zero => b
  | .one, .one => .zero
  | .src i, .src j => if i = j then .zero else .any
  | _, _ => .any

theorem Bit.and_is {a b : Bit} {x y : Bool} {src : Nat → Bool} (h : a.Is x src) (g : b.Is y src) :
    (a.and b).Is (x && y) src := by
  cases a <;> cases b <;> try (simp_all [Bit.and, Bit.Is]; done)
  rename_i i j
  by_cases e : i = j <;> simp_all [Bit.and, Bit.Is]

theorem Bit.or_is {a b : Bit} {x y : Bool} {src : Nat → Bool} (h : a.Is x src) (g : b.Is y src) :
    (a.or b).Is (x || y) src := by
  cases a <;> cases b <;> try (simp_all [Bit.or, Bit.Is]; done)
  rename_i i j
  by_cases e : i = j <;> simp_all [Bit.or, Bit.Is]

theorem Bit.xor_is {a b : Bit} {x y : Bool} {src : Nat → Bool} (h : a.Is x src) (g : b.Is y src) :
    (a.xor b).Is (x ^^ y) src := by
  cases a <;> cases b <;> try (simp_all [Bit.xor, Bit.Is]; done)
  rename_i i j
  by_cases e : i = j <;> simp_all [Bit.xor, Bit.Is]

/-- The result of an operation on one value, bit by bit. -/
theorem Fact.Of.map {f : Fact} {s : Regs} {v w : Nat} {x : Value v} {g : Nat → Bit} {op : BitVec v → BitVec w}
    (h : f.Of s x) (bits : ∀ src (a : BitVec v), f.Bits src a → ∀ i, i < w → (g i).Is ((op a).getLsbD i) src) :
    (Fact.make f.root w g).Of s (match x with | .poison => .poison | .val a => .val (op a)) := by
  unfold Fact.Of at h ⊢
  have e : (Fact.make f.root w g).source s = f.source s := rfl
  rw [e]
  cases c : f.source s with
  | none => rw [c] at h; subst h; rfl
  | some src =>
    rw [c] at h
    obtain ⟨a, rfl, ha⟩ := h
    exact ⟨op a, rfl, fun i hi => by rw [Fact.bit_make hi]; exact bits src a ha i hi⟩

def strict2 {w u : Nat} (op : BitVec w → BitVec w → BitVec u) : Value w → Value w → Value u
  | .val a, .val b => .val (op a b)
  | _, _ => .poison

/-- The result of a strict operation on two values with one root. -/
theorem Fact.Of.zip {f g : Fact} {s : Regs} {w u : Nat} {x y : Value w} {r : Option (Nat × Nat)} {k : Nat → Bit}
    {op : BitVec w → BitVec w → BitVec u} (h : f.Of s x) (h' : g.Of s y) (j : joinRoot f.root g.root = some r)
    (cf : f.fits w = true) (cg : g.fits w = true)
    (bits : ∀ src (a b : BitVec w), f.Bits src a → g.Bits src b → ∀ i, i < u → (k i).Is ((op a b).getLsbD i) src) :
    (Fact.make r u k).Of s (strict2 op x y) := by
  have key : ∀ src (a b : BitVec w), f.Bits src a → g.Bits src b → (Fact.make r u k).Bits src (op a b) :=
    fun src a b ha hb i hi => by rw [Fact.bit_make hi]; exact bits src a b ha hb i hi
  unfold Fact.Of at h h' ⊢
  cases rf : f.root with
  | none =>
    have sf : f.source s = some fun _ => false := by simp only [Fact.source, rf]
    rw [sf] at h
    obtain ⟨a, rfl, ha⟩ := h
    have e : r = g.root := by rw [rf] at j; exact (Option.some.inj j).symm
    have es : (Fact.make r u k).source s = g.source s := by simp only [Fact.source, Fact.make, e]
    rw [es]
    cases c : g.source s with
    | none => rw [c] at h'; subst h'; rfl
    | some src =>
      rw [c] at h'
      obtain ⟨b, rfl, hb⟩ := h'
      exact ⟨op a b, rfl, key src a b (ha.free cf rf) hb⟩
  | some p =>
    cases rg : g.root with
    | none =>
      have sg : g.source s = some fun _ => false := by simp only [Fact.source, rg]
      rw [sg] at h'
      obtain ⟨b, rfl, hb⟩ := h'
      have e : r = f.root := by rw [rf, rg] at j; rw [rf]; exact (Option.some.inj j).symm
      have es : (Fact.make r u k).source s = f.source s := by simp only [Fact.source, Fact.make, e]
      rw [es]
      cases c : f.source s with
      | none => rw [c] at h; subst h; rfl
      | some src =>
        rw [c] at h
        obtain ⟨a, rfl, ha⟩ := h
        exact ⟨op a b, rfl, key src a b ha (hb.free cg rg)⟩
    | some q =>
      rw [rf, rg] at j
      simp only [joinRoot] at j
      split at j
      · rename_i same
        subst same
        have e : r = f.root := by rw [rf]; exact (Option.some.inj j).symm
        have es : (Fact.make r u k).source s = f.source s := by simp only [Fact.source, Fact.make, e]
        have eg : g.source s = f.source s := by simp only [Fact.source, rf, rg]
        rw [eg] at h'
        rw [es]
        cases c : f.source s with
        | none => rw [c] at h; subst h; rfl
        | some src =>
          rw [c] at h h'
          obtain ⟨a, rfl, ha⟩ := h
          obtain ⟨b, rfl, hb⟩ := h'
          exact ⟨op a b, rfl, key src a b ha hb⟩
      · cases j

/-- The number of a value whose bits are all constants. -/
def Fact.number (f : Fact) (w : Nat) : Option Nat :=
  if f.root = none ∧ f.low w = f.high w then some (f.low w) else none

theorem Fact.Of.number {f : Fact} {s : Regs} {w n : Nat} {x : Value w} (h : f.Of s x) (e : f.number w = some n) :
    ∃ b, x = .val b ∧ b.toNat = n := by
  unfold Fact.number at e
  split at e
  · rename_i c
    cases e
    have sf : f.source s = some fun _ => false := by simp only [Fact.source, c.1]
    unfold Fact.Of at h
    rw [sf] at h
    obtain ⟨b, rfl, hb⟩ := h
    have r := hb.range
    exact ⟨b, rfl, by omega⟩
  · cases e

def Op.bit : Op → Option (Bit → Bit → Bit)
  | .and => some Bit.and
  | .or => some Bit.or
  | .xor => some Bit.xor
  | _ => none

/-- The answer of an unsigned comparison that the ranges of both sides fix. -/
def rangeAnswer (p : Pred) (la ha lb hb : Nat) : Option Bool :=
  match p with
  | .ult => if ha < lb then some true else if hb ≤ la then some false else none
  | .ugt => if hb < la then some true else if ha ≤ lb then some false else none
  | .ule => if ha ≤ lb then some true else if hb < la then some false else none
  | .uge => if hb ≤ la then some true else if ha < lb then some false else none
  | .eq => if ha < lb ∨ hb < la then some false else none
  | .ne => if ha < lb ∨ hb < la then some true else none
  | _ => none

theorem rangeAnswer_sound {w : Nat} {p : Pred} {a b : BitVec w} {la ha lb hb : Nat} {r : Bool} (h : la ≤ a.toNat ∧ a.toNat ≤ ha)
    (g : lb ≤ b.toNat ∧ b.toNat ≤ hb) (e : rangeAnswer p la ha lb hb = some r) :
    compareVal p (.val a) (.val b) = .val (BitVec.ofBool r) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  have ne : (ha < lb ∨ hb < la) → (a == b) = false := by
    intro c
    rw [beq_eq_false_iff_ne]
    intro s
    subst s
    omega
  cases p <;> simp only [rangeAnswer] at e <;> first
    | (split at e
       · cases e; simp only [compareVal, bne, ne (by assumption), Bool.not_false]
       · cases e)
    | (split at e
       · cases e; simp only [compareVal, BitVec.ult, BitVec.ule]; congr 2; exact decide_eq_true (by omega)
       · split at e
         · cases e; simp only [compareVal, BitVec.ult, BitVec.ule]; congr 2; exact decide_eq_false (by omega)
         · cases e)
    | cases e

/-- `umin` and `umax` give one operand if the ranges fix it: `true` for the first one. -/
def rangePick (op : Op) (la ha lb hb : Nat) : Option Bool :=
  match op with
  | .umin => if ha ≤ lb then some true else if hb ≤ la then some false else none
  | .umax => if hb ≤ la then some true else if ha ≤ lb then some false else none
  | _ => none

theorem rangePick_sound {w : Nat} {op : Op} {a b : BitVec w} {la ha lb hb : Nat} {r : Bool} (h : la ≤ a.toNat ∧ a.toNat ≤ ha)
    (g : lb ≤ b.toNat ∧ b.toNat ≤ hb) (e : rangePick op la ha lb hb = some r) :
    op.eval (.val a) (.val b) = .val (if r then a else b) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  cases op <;> simp only [rangePick] at e <;> first
    | (split at e
       · cases e
         simp only [Op.eval, strict, BitVec.ult, ite_true]
         congr 1
         split
         · rename_i c
           have c := of_decide_eq_true c
           first | rfl | exact BitVec.eq_of_toNat_eq (by omega)
         · rename_i c
           have c := of_decide_eq_false (Bool.eq_false_iff.2 c)
           first | rfl | exact BitVec.eq_of_toNat_eq (by omega)
       · split at e
         · cases e
           simp only [Op.eval, strict, BitVec.ult, Bool.false_eq_true, ite_false]
           congr 1
           split
           · rename_i c
             have c := of_decide_eq_true c
             first | rfl | exact BitVec.eq_of_toNat_eq (by omega)
           · rename_i c
             have c := of_decide_eq_false (Bool.eq_false_iff.2 c)
             first | rfl | exact BitVec.eq_of_toNat_eq (by omega)
         · cases e)
    | cases e

/-- The fact of an operation. `look` gives the facts of the registers. `none` says that no rule applies. -/
def Expr.fact (look : Nat → Nat → Option Fact) : {w : Nat} → Expr w → Option Fact
  | w, .input r => (look w r).bind fun f => if f.fits w then some f else none
  | w, .lit c => some (.make none w fun i => if c.getLsbD i then .one else .zero)
  | w, .resize (m := v) signed a => (a.fact look).bind fun f =>
    if signed ∧ v = 0 then none else
      some (.make f.root w (resizeBit f.bit .zero v signed))
  | w, .sextInReg k a => (a.fact look).bind fun f =>
    if 0 < k ∧ k ≤ w then some (.make f.root w (sextBit f.bit k)) else none
  | w, .bin op a b => (a.fact look).bind fun f => (b.fact look).bind fun g =>
    (joinRoot f.root g.root).bind fun r =>
      if f.fits w ∧ g.fits w then
        match op.bit with
        | some k => some (.make r w fun i => k (f.bit i) (g.bit i))
        | none => (rangePick op (f.low w) (f.high w) (g.low w) (g.high w)).map fun one =>
          .make r w fun i => if one then f.bit i else g.bit i
      else none
  | _, .cmp (n := v) p a b => (a.fact look).bind fun f => (b.fact look).bind fun g =>
    (joinRoot f.root g.root).bind fun r =>
      if f.fits v ∧ g.fits v then
        (rangeAnswer p (f.low v) (f.high v) (g.low v) (g.high v)).map fun x => .make r 1 fun _ => if x then .one else .zero
      else none
  | w, .shl (m := v) a b => (a.fact look).bind fun f => (b.fact look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.root w fun i => if i < k then .zero else f.bit (i - k)) else none
  | w, .lshr (m := v) a b => (a.fact look).bind fun f => (b.fact look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.root w fun i => if i + k < w then f.bit (i + k) else .zero) else none
  | w, .ashr (m := v) a b => (a.fact look).bind fun f => (b.fact look).bind fun g => (g.number v).bind fun k =>
    if k < w then some (.make f.root w fun i => if i + k < w then f.bit (i + k) else f.bit (w - 1)) else none
  | _, _ => none

theorem Op.bit_sound {op : Op} {k : Bit → Bit → Bit} (e : op.bit = some k) {w : Nat} (x y : Value w) :
    ∃ f : BitVec w → BitVec w → BitVec w, op.eval x y = strict2 f x y ∧
      ∀ (a b : BitVec w) (i : Nat) (p q : Bit) (src : Nat → Bool), p.Is (a.getLsbD i) src → q.Is (b.getLsbD i) src →
        (k p q).Is ((f a b).getLsbD i) src := by
  cases op <;> simp only [Op.bit, Option.some.injEq, reduceCtorEq] at e
  · subst e
    refine ⟨(· &&& ·), by cases x <;> cases y <;> rfl, fun a b i p q src h g => ?_⟩
    rw [BitVec.getLsbD_and]; exact Bit.and_is h g
  · subst e
    refine ⟨(· ||| ·), by cases x <;> cases y <;> rfl, fun a b i p q src h g => ?_⟩
    rw [BitVec.getLsbD_or]; exact Bit.or_is h g
  · subst e
    refine ⟨(· ^^^ ·), by cases x <;> cases y <;> rfl, fun a b i p q src h g => ?_⟩
    rw [BitVec.getLsbD_xor]; exact Bit.xor_is h g

/-- **Soundness.** Each value has its fact, if each register that `look` knows has its fact. -/
theorem Expr.fact_sound {look : Nat → Nat → Option Fact} {s t : Regs}
    (ok : ∀ w r f, look w r = some f → f.Of s (t w r)) :
    {w : Nat} → (e : Expr w) → (f : Fact) → e.fact look = some f → f.Of s (e.eval t.env)
  | w, .input r, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, h⟩ := h
    split at h
    · cases h; exact ok w r _ eg
    · cases h
  | w, .lit c, f, h => by
    simp only [Expr.fact, Option.some.injEq] at h
    subst h
    refine ⟨c, rfl, fun i hi => ?_⟩
    rw [Fact.bit_make hi]
    cases e : c.getLsbD i <;> simp [Bit.Is]
  | w, .resize (m := v) signed a, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, h⟩ := h
    split at h
    · cases h
    · rename_i pos
      cases h
      have ih := Expr.fact_sound ok a g eg
      have r := ih.map (w := w) (op := fun x => if signed then x.signExtend w else x.setWidth w)
        (g := resizeBit g.bit .zero v signed) (fun src => resizeBit_sound g.bit (fun b x => b.Is x src) (zero := .zero) rfl pos)
      simp only [Expr.eval]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val b => rw [x] at r; exact r
  | w, .sextInReg k a, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, h⟩ := h
    split at h
    · rename_i pos
      cases h
      have ih := Expr.fact_sound ok a g eg
      have r := ih.map (w := w) (op := fun x => (x.setWidth k).signExtend w)
        (g := sextBit g.bit k) (fun src => sextBit_sound g.bit (fun b x => b.Is x src) pos)
      simp only [Expr.eval]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val b => rw [x] at r; exact r
    · cases h
  | w, .bin op a b, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨fa, ea, fb, eb, r, j, h⟩ := h
    split at h
    · rename_i fits
      have ha := Expr.fact_sound ok a fa ea
      have hb := Expr.fact_sound ok b fb eb
      simp only [Expr.eval]
      split at h
      · rename_i k ek
        cases h
        obtain ⟨g, eq, bits⟩ := Op.bit_sound ek (a.eval t.env) (b.eval t.env)
        rw [eq]
        exact ha.zip hb j fits.1 fits.2 fun src x y hx hy i hi => bits x y i _ _ src (hx i hi) (hy i hi)
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨one, pick, rfl⟩ := h
        have z := ha.zip (op := fun x y => if one then x else y) (u := w)
          (k := fun i => if one then fa.bit i else fb.bit i) hb j fits.1 fits.2 (by
            intro src x y hx hy i hi
            cases one with
            | true => exact hx i hi
            | false => exact hy i hi)
        -- The ranges hold for the values of this execution, or one value is poison.
        have low : ∀ {q : Fact} {x : BitVec w}, q.Of s (.val x) → q.low w ≤ x.toNat ∧ x.toNat ≤ q.high w := by
          intro q x hq
          unfold Fact.Of at hq
          cases c : q.source s with
          | none => rw [c] at hq; cases hq
          | some src =>
            rw [c] at hq
            obtain ⟨y, e, hy⟩ := hq
            cases e
            exact hy.range
        cases xa : a.eval t.env with
        | poison => rw [xa] at z; cases op <;> exact z
        | val x =>
          cases xb : b.eval t.env with
          | poison => rw [xa, xb] at z; cases op <;> exact z
          | val y =>
            rw [xa] at ha z
            rw [xb] at hb z
            rw [rangePick_sound (low ha) (low hb) pick]
            exact z
    · cases h
  | _, .cmp (n := v) p a b, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨fa, ea, fb, eb, r, j, h⟩ := h
    split at h
    · rename_i fits
      have ha := Expr.fact_sound ok a fa ea
      have hb := Expr.fact_sound ok b fb eb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ans, eq, rfl⟩ := h
      have z := ha.zip (op := fun _ _ => BitVec.ofBool ans) (u := 1) (k := fun _ => if ans then .one else .zero) hb j
        fits.1 fits.2 (by
          intro src x y _ _ i hi
          have : i = 0 := by omega
          subst this
          cases ans <;> simp [Bit.Is])
      have low : ∀ {q : Fact} {x : BitVec v}, q.Of s (.val x) → q.low v ≤ x.toNat ∧ x.toNat ≤ q.high v := by
        intro q x hq
        unfold Fact.Of at hq
        cases c : q.source s with
        | none => rw [c] at hq; cases hq
        | some src =>
          rw [c] at hq
          obtain ⟨y, e, hy⟩ := hq
          cases e
          exact hy.range
      simp only [Expr.eval]
      cases xa : a.eval t.env with
      | poison => rw [xa] at z; exact z
      | val x =>
        cases xb : b.eval t.env with
        | poison => rw [xa, xb] at z; exact z
        | val y =>
          rw [xa] at ha z
          rw [xb] at hb z
          rw [rangeAnswer_sound (low ha) (low hb) eq]
          exact z
    · cases h
  | w, .shl (m := v) a b, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      obtain ⟨n, en, rfl⟩ := (Expr.fact_sound ok b fb eb).number ek
      have r := (Expr.fact_sound ok a g eg).map (w := w) (op := fun x => x <<< n.toNat)
        (g := fun i => if i < n.toNat then .zero else g.bit (i - n.toNat)) (by
          intro src x hx i hi
          simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
          split
          · rename_i c; simp [Bit.Is, c]
          · rename_i c; simp only [c, decide_false, Bool.not_false, Bool.true_and]; exact hx _ (by omega))
      simp only [Expr.eval, en]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val c => rw [x] at r; simp only [shift, small, ite_true]; exact r
    · cases h
  | w, .lshr (m := v) a b, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      obtain ⟨n, en, rfl⟩ := (Expr.fact_sound ok b fb eb).number ek
      have r := (Expr.fact_sound ok a g eg).map (w := w) (op := fun x => x >>> n.toNat)
        (g := fun i => if i + n.toNat < w then g.bit (i + n.toNat) else .zero) (by
          intro src x hx i hi
          simp only [BitVec.getLsbD_ushiftRight]
          split
          · rename_i c; rw [Nat.add_comm n.toNat i]; exact hx _ c
          · exact BitVec.getLsbD_of_ge _ _ (by omega))
      simp only [Expr.eval, en]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val c => rw [x] at r; simp only [shift, small, ite_true]; exact r
    · cases h
  | w, .ashr (m := v) a b, f, h => by
    simp only [Expr.fact, Option.bind_eq_some_iff] at h
    obtain ⟨g, eg, fb, eb, k, ek, h⟩ := h
    split at h
    · rename_i small
      cases h
      obtain ⟨n, en, rfl⟩ := (Expr.fact_sound ok b fb eb).number ek
      have r := (Expr.fact_sound ok a g eg).map (w := w) (op := fun x => x.sshiftRight n.toNat)
        (g := fun i => if i + n.toNat < w then g.bit (i + n.toNat) else g.bit (w - 1)) (by
          intro src x hx i hi
          simp only [BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
          rw [Nat.add_comm n.toNat i]
          split
          · rename_i c; exact hx _ c
          · rw [BitVec.msb_eq_getLsbD_last]; exact hx (w - 1) (by omega))
      simp only [Expr.eval, en]
      cases x : a.eval t.env with
      | poison => rw [x] at r; exact r
      | val c => rw [x] at r; simp only [shift, small, ite_true]; exact r
    · cases h
  | _, .requireBit .., _, h | _, .within .., _, h | _, .mulLow .., _, h | _, .maskedField .., _, h
  | _, .classMask .., _, h | _, .fraction .., _, h | _, .exponent .., _, h | _, .scaledNibble .., _, h
  | _, .orc .., _, h | _, .division .., _, h | _, .rotateBy .., _, h | _, .shlSat .., _, h | _, .cmp3 .., _, h
  | _, .fpSign .., _, h | _, .copySign .., _, h | _, .fpClass .., _, h | _, .truth .., _, h | _, .fcmp .., _, h | _, .fpResize .., _, h
  | _, .fromFPSat .., _, h | _, .fromFP .., _, h | _, .toFP .., _, h | _, .abs .., _, h | _, .select .., _, h
  | _, .truncSat .., _, h | _, .extract .., _, h | _, .insert .., _, h | _, .bfx .., _, h | _, .merge .., _, h
  | _, .part .., _, h | _, .count .., _, h | _, .reverse .., _, h | _, .funnelShift .., _, h | _, .carryLow .., _, h
  | _, .carryOut .., _, h | _, .wrapped .., _, h | _, .overflow .., _, h => by simp [Expr.fact] at h

/-- The value of a register as its own root. -/
def Fact.self (w r : Nat) : Fact := .make (some (w, r)) w .src

theorem Fact.self_of (s : Regs) (w r : Nat) : (Fact.self w r).Of s (s w r) := by
  unfold Fact.Of Fact.self Fact.source Fact.make
  dsimp only
  cases s w r with
  | poison => rfl
  | val a =>
    refine ⟨a, rfl, fun i hi => ?_⟩
    have e := Fact.bit_make (root := some (w, r)) (g := .src) hi
    unfold Fact.make at e
    rw [e]
    rfl

/-- **Unspecified bits.** An extension without a rule keeps the low bits, and nothing is known about the others. -/
def Fact.widen (f : Fact) (v w : Nat) : Fact := .make f.root w fun i => if i < v then f.bit i else .any

theorem Fact.Of.widen {f : Fact} {s : Regs} {v w : Nat} {x : Value v} (h : f.Of s x) (c : BitVec w) :
    (f.widen v w).Of s (anyext x c) := by
  have r := h.map (w := w) (op := fun a => a.setWidth w ||| (c &&& ~~~((BitVec.allOnes v).setWidth w)))
    (g := fun i => if i < v then f.bit i else .any) (by
      intro src a ha i hi
      split
      · rename_i low
        have := ha i low
        simpa [hi, low] using this
      · trivial)
  cases x with
  | poison => exact r
  | val a => exact r

/-- The choice that gives the value `b`, if the low bits of `b` are those of `a`. -/
theorem anyext_choice {v w : Nat} {a : BitVec v} {b : BitVec w} (h : ∀ i, i < w → i < v → b.getLsbD i = a.getLsbD i) :
    anyext (.val a) b = .val b := by
  unfold anyext
  refine congrArg Value.val ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i < v
  · simpa [hi, low] using (h i hi low).symm
  · have : a.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, low, this]

/-! ## Facts of registers -/

/-- The register `q` of width `w` has the fact `f`. -/
structure Row where
  w : Nat
  q : Nat
  f : Fact
  deriving DecidableEq, Repr

def Row.Holds (r : Row) (s : Regs) : Prop := r.f.Of s (s r.w r.q)

def Row.uses (r : Row) (x : Nat × Nat) : Bool := x == (r.w, r.q) || r.f.root == some x

theorem Fact.source_keep {f : Fact} {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : f.root ≠ some x) : f.source t = f.source s := by
  unfold Fact.source
  cases e : f.root with
  | none => rfl
  | some p =>
    obtain ⟨v, y⟩ := p
    simp only [keep v y fun c => h (by rw [e, c])]

theorem Fact.Of.keep {f : Fact} {s t : Regs} {x : Nat × Nat} {w : Nat} {y : Value w}
    (keep : ∀ w r, (w, r) ≠ x → t w r = s w r) (h : f.root ≠ some x) (g : f.Of s y) : f.Of t y := by
  unfold Fact.Of at g ⊢
  rw [Fact.source_keep keep h]
  exact g

theorem Row.keep {r : Row} {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : r.uses x = false) (g : r.Holds s) : r.Holds t := by
  simp only [Row.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold Row.Holds
  rw [keep _ _ fun c => h.1 c.symm]
  exact Fact.Of.keep keep h.2 g

/-- The fact of a register. A register without a row is its own root. -/
def rowFact (rows : List Row) (w q : Nat) : Fact :=
  match rows.find? fun r => r.w == w && r.q == q with
  | some r => r.f
  | none => .self w q

theorem rowFact_spec {rows : List Row} {s : Regs} (h : ∀ r ∈ rows, r.Holds s) (w q : Nat) :
    (rowFact rows w q).Of s (s w q) := by
  unfold rowFact
  cases e : rows.find? fun r => r.w == w && r.q == q with
  | none => exact Fact.self_of s w q
  | some r =>
    have m := h r (List.mem_of_find?_eq_some e)
    have c := List.find?_some e
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    exact m

/-- The fact of the register that an instruction writes. -/
def ChoiceInst.fact (look : Nat → Nat → Option Fact) : ChoiceInst → Option Fact
  | .det i => i.e.fact look
  | .anyext v w _ a => (look v a).map fun f => f.widen v w
  | _ => none

theorem ChoiceInst.fact_sound {i : ChoiceInst} {look : Nat → Nat → Option Fact} {s t u : Regs} {n : Nat} {f : Fact}
    (ok : ∀ w r f, look w r = some f → f.Of s (t w r)) (e : i.fact look = some f) (run : i.run t n = some u) :
    f.Of s (u i.def.1 i.def.2) := by
  cases i with
  | det i =>
    simp only [ChoiceInst.run, Inst.exec] at run
    split at run
    · cases run
    · cases run
      simp only [ChoiceInst.def, Regs.set_same]
      exact Expr.fact_sound ok i.e f e
  | anyext v w d a =>
    simp only [ChoiceInst.run, Option.some.injEq] at run
    subst run
    simp only [ChoiceInst.fact, Option.map_eq_some_iff] at e
    obtain ⟨g, eg, rfl⟩ := e
    simp only [ChoiceInst.def, Regs.set_same]
    exact (ok v a g eg).widen _
  | pick | freeze | use | call | call₂ | call₃ => cases e

/-- The facts after a list of instructions. A register that has no rule has no fact. -/
def factsAfter : List ChoiceInst → (Nat → Nat → Option Fact) → Nat → Nat → Option Fact
  | [], look => look
  | i :: B, look => factsAfter B fun w q => if w = i.def.1 ∧ q = i.def.2 then i.fact look else look w q

theorem factsAfter_sound {s u : Regs} : ∀ {B : List ChoiceInst} {look : Nat → Nat → Option Fact} {t : Regs},
    (∀ w r f, look w r = some f → f.Of s (t w r)) → GMIR.Runs B t (some u) →
      ∀ w q f, factsAfter B look w q = some f → f.Of s (u w q)
  | [], _, _, ok, run => by cases run; exact ok
  | i :: B, look, t, ok, run => by
    cases run with
    | cons e rest =>
      refine factsAfter_sound (B := B) (fun w q f h => ?_) rest
      split at h
      · rename_i c
        obtain ⟨rfl, rfl⟩ := c
        exact i.fact_sound ok h e
      · rename_i c
        rw [ChoiceInst.run_keep e fun x => c (Prod.mk.inj x)]
        exact ok w q f h

/-- No instruction of the list can trap. -/
def totalList (B : List ChoiceInst) : Bool := B.all fun i => match i with
  | .det i => !i.e.canTrap
  | _ => true

theorem totalList_runs {B : List ChoiceInst} (h : totalList B = true) : ∀ {s : Regs} {r : Option Regs}, GMIR.Runs B s r →
    ∃ t, r = some t := by
  induction B with
  | nil => intro s r run; cases run; exact ⟨_, rfl⟩
  | cons i B ih =>
    intro s r run
    simp only [totalList, List.all_cons, Bool.and_eq_true] at h
    cases run with
    | trap e =>
      cases i with
      | det i =>
        have safe := Expr.traps_of_not_canTrap i.e s.env (by simpa using h.1)
        simp [ChoiceInst.run, Inst.exec, safe] at e
      | pick | freeze | anyext | use | call | call₂ | call₃ => cases e
    | cons _ rest => exact ih h.2 rest

/-- The low `n` bits of both facts are the same known bits, and `g` holds whenever `f` has a root that is not poison. -/
def Fact.same (f g : Fact) (n : Nat) : Bool :=
  (g.root == none || g.root == f.root) && (List.range n).all fun i => f.bit i == g.bit i && match f.bit i with
    | .any => false
    | .src _ => g.root == f.root
    | _ => true

theorem Fact.same_spec {f g : Fact} {s : Regs} {n v w : Nat} {x : Value v} {y : Value w} (e : f.same g n = true)
    (hv : n ≤ v) (hw : n ≤ w) (h : f.Of s x) (k : g.Of s y) :
    x = .poison ∨ ∃ a b, x = .val a ∧ y = .val b ∧ ∀ i, i < n → b.getLsbD i = a.getLsbD i := by
  simp only [Fact.same, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at e
  obtain ⟨root, bits⟩ := e
  unfold Fact.Of at h k
  cases c : f.source s with
  | none => rw [c] at h; exact .inl h
  | some src =>
    rw [c] at h
    obtain ⟨a, rfl, ha⟩ := h
    have same : g.root = f.root → g.source s = some src := fun r => by rw [← c]; simp only [Fact.source, r]
    have some' : ∃ src', g.source s = some src' := by
      rcases root with r | r
      · exact ⟨fun _ => false, by simp only [Fact.source, r]⟩
      · exact ⟨src, same r⟩
    obtain ⟨src', c'⟩ := some'
    rw [c'] at k
    obtain ⟨b, rfl, hb⟩ := k
    refine .inr ⟨a, b, rfl, rfl, fun i hi => ?_⟩
    have p := ha i (by omega)
    have q := hb i (by omega)
    obtain ⟨eq, kind⟩ := bits i hi
    rw [← eq] at q
    cases t : f.bit i with
    | any => rw [t] at kind; cases kind
    | zero | one => rw [t] at p q; exact q.trans p.symm
    | src j =>
      rw [t] at p q kind
      have r := same (beq_iff_eq.1 kind)
      rw [c'] at r
      cases r
      exact q.trans p.symm

theorem Fact.same_refines {f g : Fact} {s : Regs} {w : Nat} {x y : Value w} (e : f.same g w = true) (h : f.Of s x)
    (k : g.Of s y) : GMIR.Refines x y := by
  rcases Fact.same_spec e (Nat.le_refl w) (Nat.le_refl w) h k with rfl | ⟨a, b, rfl, rfl, eq⟩
  · exact True.intro
  · rw [BitVec.eq_of_getLsbD_eq eq]; exact .refl _

end GMIR
