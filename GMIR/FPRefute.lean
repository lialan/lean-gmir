import GMIR.FPArithRules
import GMIR.FPModeTrip
import GMIR.FPSquare

/-!
Counterexamples for programs with floating-point conversions and arithmetic (Phase 2.9, A2, A3, B2 and C1).

A NaN result has a free sign and, for some targets, a free payload. So a list of all
source executions, as in GMIR/Choice.lean, is too long, and it depends on the target.
This file runs both programs on one entry state with SYMBOLIC bits. A bit is a literal:
variable `k` is `2*k`, and its complement is `2*k+1`. Variable 0 is false, so 0 and 1
are the constants.

* The new side takes the choice numbers of the evidence. A bit that depends on the
  target is a new variable.
* The old side takes ALL its choices. A NaN result has two cases: it is quiet, with a
  free sign and a free payload, or it is the unchanged signaling NaN with a free sign.
* The two results clash if no value of the variables makes them equal. For example, two
  reads of one free sign cannot be 0 and 1.

`FPProgram.refuted_of_refutes`: the test excludes each source choice, for each `FPEnv`.
A symbolic value that is not known is no evidence, and then the test is false.
-/

namespace GMIR
open RegionCore

/-! ## Values -/

inductive SVal where
  | poison
  | known (n : Nat)
  /-- The literals of a defined value, the lowest bit first. -/
  | bits (ls : List Nat)
  /-- Any value, or poison. -/
  | unknown

/-- The value of a literal. `ρ` has the values of the variables. -/
def litVal (ρ : List Bool) (l : Nat) : Option Bool := (ρ[l / 2]?).map (· ^^ (l % 2 == 1))

def BitsOK (ρ : List Bool) {w : Nat} (ls : List Nat) (b : BitVec w) : Prop :=
  ∀ i, i < w → ∃ l, ls[i]? = some l ∧ litVal ρ l = some (b.getLsbD i)

def SVal.Holds (ρ : List Bool) {w : Nat} (x : Value w) : SVal → Prop
  | .poison => x = .poison
  | .known n => x = .val (BitVec.ofNat w n)
  | .bits ls => ∃ b, x = .val b ∧ BitsOK ρ ls b
  | .unknown => True

def Grows (ρ ρ' : List Bool) : Prop := ∃ τ, ρ' = ρ ++ τ

theorem Grows.refl (ρ : List Bool) : Grows ρ ρ := ⟨[], (List.append_nil ρ).symm⟩
theorem Grows.trans {a b c : List Bool} (h : Grows a b) (g : Grows b c) : Grows a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x ++ y, List.append_assoc ..⟩

theorem Grows.get {ρ ρ' : List Bool} (h : Grows ρ ρ') {k : Nat} {b : Bool} (e : ρ[k]? = some b) : ρ'[k]? = some b := by
  obtain ⟨τ, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
  exact e

theorem Grows.lit {ρ ρ' : List Bool} (h : Grows ρ ρ') {l : Nat} {b : Bool} (e : litVal ρ l = some b) :
    litVal ρ' l = some b := by
  simp only [litVal, Option.map_eq_some_iff] at e ⊢
  obtain ⟨a, e, r⟩ := e
  exact ⟨a, h.get e, r⟩

theorem BitsOK.grow {ρ ρ' : List Bool} (h : Grows ρ ρ') {w : Nat} {ls : List Nat} {b : BitVec w}
    (g : BitsOK ρ ls b) : BitsOK ρ' ls b := fun i hi => by
  obtain ⟨l, a, e⟩ := g i hi
  exact ⟨l, a, h.lit e⟩

theorem SVal.Holds.grow {ρ ρ' : List Bool} (h : Grows ρ ρ') {w : Nat} {x : Value w} {v : SVal}
    (g : v.Holds ρ x) : v.Holds ρ' x := by
  cases v with
  | bits ls => obtain ⟨b, e, g⟩ := g; exact ⟨b, e, g.grow h⟩
  | _ => exact g

def constLit (b : Bool) : Nat := if b then 1 else 0

theorem litVal_const {ρ : List Bool} (z : ρ[0]? = some false) (b : Bool) : litVal ρ (constLit b) = some b := by
  cases b <;> simp [litVal, constLit, z]

def constBits (w n : Nat) : List Nat := (List.range w).map fun i => constLit (n.testBit i)

theorem constBits_ok {ρ : List Bool} (z : ρ[0]? = some false) (w n : Nat) :
    BitsOK ρ (constBits w n) (BitVec.ofNat w n) := fun i hi =>
  ⟨constLit (n.testBit i), by simp [constBits, List.getElem?_range hi], by
    rw [litVal_const z, BitVec.getLsbD_ofNat]; simp [hi]⟩

/-- The literals of a value that is defined. -/
def SVal.lits (w : Nat) : SVal → Option (List Nat)
  | .known n => some (constBits w n)
  | .bits ls => some ls
  | _ => none

theorem SVal.lits_ok {ρ : List Bool} (z : ρ[0]? = some false) {w : Nat} {x : Value w} {v : SVal} {ls : List Nat}
    (h : v.Holds ρ x) (e : v.lits w = some ls) : ∃ b, x = .val b ∧ BitsOK ρ ls b := by
  cases v <;> simp only [SVal.lits, Option.some.injEq, reduceCtorEq] at e
  · subst e; exact ⟨_, h, constBits_ok z w _⟩
  · subst e; exact h

/-! ## Registers -/

abbrev SRegs := Nat → Nat → SVal

def SRegs.set (σ : SRegs) (w d : Nat) (v : SVal) : SRegs := fun w' i => if w' = w ∧ i = d then v else σ w' i

/-- The value of a register whose value is known. -/
def SVal.value (w : Nat) : SVal → Value w
  | .known n => .val (BitVec.ofNat w n)
  | _ => .poison

def SVal.concrete : SVal → Bool
  | .poison => true
  | .known _ => true
  | _ => false

def SRegs.regs (σ : SRegs) : Regs := fun w i => (σ w i).value w

/-- `σ` describes the registers `s`, and `ρ` has the values of the `next` variables. -/
structure St (ρ : List Bool) (next : Nat) (σ : SRegs) (s : Regs) : Prop where
  size : ρ.length = next
  zero : ρ[0]? = some false
  holds : ∀ w i, (σ w i).Holds ρ (s w i)

theorem St.set {ρ ρ' : List Bool} {next next' : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) (g : Grows ρ ρ')
    (size : ρ'.length = next') {w d : Nat} {v : SVal} {x : Value w} (hv : v.Holds ρ' x) :
    St ρ' next' (σ.set w d v) (s.set w d x) := by
  refine ⟨size, g.get h.zero, fun w' i => ?_⟩
  unfold SRegs.set
  by_cases e : w' = w ∧ i = d
  · obtain ⟨rfl, rfl⟩ := e
    simpa using hv
  · rw [Regs.set_other _ _ _ _ _ _ e, ite_eq_right e]
    exact (h.holds w' i).grow g

/-! ## Expressions -/

def known (σ : SRegs) : Nat → Nat → Bool := fun w i => (σ w i).concrete

theorem St.env {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) :
    EnvRefines (known σ) s.env σ.regs.env ∧ EnvRefines (known σ) σ.regs.env s.env := by
  have same : ∀ w i, known σ w i = true → s w i = σ.regs w i := by
    intro w i k
    have g := h.holds w i
    unfold known at k
    unfold SRegs.regs
    cases e : σ w i <;> rw [e] at k g <;> simp only [SVal.concrete, Bool.false_eq_true] at k <;> exact g
  constructor <;> intro w i k
  · show Refines (s w i) (σ.regs w i)
    rw [same w i k]; exact .refl _
  · show Refines (σ.regs w i) (s w i)
    rw [same w i k]; exact .refl _

/-- `x xor y`, if one of them is a constant or they have one variable. -/
def litXor (x y : Nat) : Option Nat :=
  if x < 2 then some (if x = 1 then (if y % 2 = 1 then y - 1 else y + 1) else y)
  else if y < 2 then some (if y = 1 then (if x % 2 = 1 then x - 1 else x + 1) else x)
  else if x = y then some 0 else none

def litAnd (x y : Nat) : Option Nat :=
  if x = 0 ∨ y = 0 then some 0 else if x = 1 then some y else if y = 1 then some x
  else if x = y then some x else none

def litOr (x y : Nat) : Option Nat :=
  if x = 1 ∨ y = 1 then some 1 else if x = 0 then some y else if y = 0 then some x
  else if x = y then some x else none

theorem litVal_flip {ρ : List Bool} {y : Nat} {b : Bool} (h : litVal ρ y = some b) :
    litVal ρ (if y % 2 = 1 then y - 1 else y + 1) = some (!b) := by
  simp only [litVal, Option.map_eq_some_iff] at h ⊢
  obtain ⟨a, e, rfl⟩ := h
  refine ⟨a, ?_, ?_⟩
  · split
    · rw [show (y - 1) / 2 = y / 2 by omega]; exact e
    · rw [show (y + 1) / 2 = y / 2 by omega]; exact e
  · split
    · next o => simp [show (y - 1) % 2 = 0 by omega, o]
    · next o => simp [show (y + 1) % 2 = 1 by omega, show y % 2 = 0 by omega]

theorem litVal_01 {ρ : List Bool} (z : ρ[0]? = some false) {x : Nat} {a : Bool} (h : litVal ρ x = some a) (lt : x < 2) :
    a = (x == 1) := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> simp [litVal, z] at h <;> simp [h]

theorem litXor_ok {ρ : List Bool} (z : ρ[0]? = some false) {x y l : Nat} {a b : Bool} (hx : litVal ρ x = some a)
    (hy : litVal ρ y = some b) (e : litXor x y = some l) : litVal ρ l = some (a ^^ b) := by
  unfold litXor at e
  split at e
  · next lt =>
    have q := litVal_01 z hx lt
    cases e
    split
    · next o => subst o; rw [litVal_flip hy]; simp [q]
    · next o => rw [hy, q, beq_eq_false_iff_ne.2 o, Bool.false_xor]
  · split at e
    · next lt =>
      have q := litVal_01 z hy lt
      cases e
      split
      · next o => subst o; rw [litVal_flip hx]; simp [q]
      · next o => rw [hx, q, beq_eq_false_iff_ne.2 o, Bool.xor_false]
    · split at e
      · next eq =>
        cases e; subst eq; rw [hx] at hy; cases hy
        rw [Bool.xor_self]
        exact litVal_const z false
      · cases e

theorem litAnd_ok {ρ : List Bool} (z : ρ[0]? = some false) {x y l : Nat} {a b : Bool} (hx : litVal ρ x = some a)
    (hy : litVal ρ y = some b) (e : litAnd x y = some l) : litVal ρ l = some (a && b) := by
  have zero : litVal ρ 0 = some false := by simp [litVal, z]
  unfold litAnd at e
  split at e
  · next o =>
    cases e
    rcases o with rfl | rfl
    · rw [zero] at hx ⊢; cases hx; simp
    · rw [zero] at hy ⊢; cases hy; simp
  · split at e
    · next o => subst o; cases e; rw [hy, litVal_01 z hx (by decide)]; simp
    · split at e
      · next o => subst o; cases e; rw [hx, litVal_01 z hy (by decide)]; simp
      · split at e
        · next o => cases e; subst o; rw [hx] at hy ⊢; cases hy; simp
        · cases e

theorem litOr_ok {ρ : List Bool} (z : ρ[0]? = some false) {x y l : Nat} {a b : Bool} (hx : litVal ρ x = some a)
    (hy : litVal ρ y = some b) (e : litOr x y = some l) : litVal ρ l = some (a || b) := by
  have one : litVal ρ 1 = some true := by simp [litVal, z]
  unfold litOr at e
  split at e
  · next o =>
    cases e
    rcases o with rfl | rfl
    · rw [one] at hx ⊢; cases hx; simp
    · rw [one] at hy ⊢; cases hy; simp
  · split at e
    · next o => subst o; cases e; rw [hy, litVal_01 z hx (by decide)]; simp
    · split at e
      · next o => subst o; cases e; rw [hx, litVal_01 z hy (by decide)]; simp
      · split at e
        · next o => cases e; subst o; rw [hx] at hy ⊢; cases hy; simp
        · cases e

/-- The literals of both operands, bit by bit. -/
def zipLits (f : Nat → Nat → Option Nat) : List Nat → List Nat → Option (List Nat)
  | x :: xs, y :: ys => do return (← f x y) :: (← zipLits f xs ys)
  | _, _ => some []

theorem zipLits_get {f : Nat → Nat → Option Nat} : ∀ {xs ys ls : List Nat}, zipLits f xs ys = some ls → ∀ {i x y : Nat},
    xs[i]? = some x → ys[i]? = some y → ∃ l, ls[i]? = some l ∧ f x y = some l
  | [], _, _, _, _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, _, _, _, _, hy => by simp at hy
  | a :: xs, b :: ys, ls, e, i, x, y, hx, hy => by
    simp only [zipLits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, el, rest, er, rfl⟩ := e
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy ⊢
      subst hx; subst hy
      exact ⟨l, rfl, el⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx hy ⊢
      exact zipLits_get er hx hy

/-- A shift amount that is known. -/
def symAmount (σ : SRegs) {v : Nat} : Expr v → Option Nat
  | .lit x => some x.toNat
  | .input i => match σ v i with
    | .known n => some (n % 2 ^ v)
    | _ => none
  | _ => none

/-- The literals of the bit operations. `none` is no evidence. -/
def symBits (σ : SRegs) : {w : Nat} → Expr w → Option (List Nat)
  | w, .input i => (σ w i).lits w
  | w, .lit x => some (constBits w x.toNat)
  | _, .bin .xor a b => do zipLits litXor (← symBits σ a) (← symBits σ b)
  | _, .bin .and a b => do zipLits litAnd (← symBits σ a) (← symBits σ b)
  | _, .bin .or a b => do zipLits litOr (← symBits σ a) (← symBits σ b)
  | w, @Expr.resize v _ false a => do return (← symBits σ a).take v ++ List.replicate (w - v) 0
  | w, .lshr a k => do
    let n ← symAmount σ k
    if n < w then return ((← symBits σ a).take w).drop n ++ List.replicate n 0 else none
  | w, .shl a k => do
    let n ← symAmount σ k
    if n < w then return List.replicate n 0 ++ (← symBits σ a) else none
  | _, _ => none

theorem symAmount_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {v n : Nat} {x : Expr v}
    (e : symAmount σ x = some n) : ∃ b : BitVec v, x.eval s.env = .val b ∧ b.toNat = n := by
  cases x <;> simp only [symAmount, reduceCtorEq, Option.some.injEq] at e
  · rename_i i
    have g := h.holds v i
    split at e
    · next q => rw [q] at g; cases e; exact ⟨_, g, BitVec.toNat_ofNat ..⟩
    · cases e
  · exact ⟨_, rfl, e⟩

theorem symBits_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) : ∀ {w : Nat} (x : Expr w)
    {ls : List Nat}, symBits σ x = some ls → ∃ b, x.eval s.env = .val b ∧ BitsOK ρ ls b := by
  have z := h.zero
  have zero : litVal ρ 0 = some false := by simp [litVal, z]
  intro w x
  fun_induction symBits σ x with
  | case1 w i => intro ls e; exact SVal.lits_ok z (h.holds w i) e
  | case2 w x =>
    intro ls e; cases e
    refine ⟨x, rfl, ?_⟩
    have := constBits_ok z w x.toNat
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  | case3 w a b ha hb =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨xs, ea, ys, eb, e⟩ := e
    obtain ⟨p, ep, op⟩ := ha ea
    obtain ⟨q, eq, oq⟩ := hb eb
    refine ⟨p ^^^ q, by simp only [Expr.eval, ep, eq]; rfl, fun i hi => ?_⟩
    obtain ⟨l1, g1, v1⟩ := op i hi
    obtain ⟨l2, g2, v2⟩ := oq i hi
    obtain ⟨l, g, f⟩ := zipLits_get e g1 g2
    exact ⟨l, g, by rw [litXor_ok z v1 v2 f, BitVec.getLsbD_xor]⟩
  | case4 w a b ha hb =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨xs, ea, ys, eb, e⟩ := e
    obtain ⟨p, ep, op⟩ := ha ea
    obtain ⟨q, eq, oq⟩ := hb eb
    refine ⟨p &&& q, by simp only [Expr.eval, ep, eq]; rfl, fun i hi => ?_⟩
    obtain ⟨l1, g1, v1⟩ := op i hi
    obtain ⟨l2, g2, v2⟩ := oq i hi
    obtain ⟨l, g, f⟩ := zipLits_get e g1 g2
    exact ⟨l, g, by rw [litAnd_ok z v1 v2 f, BitVec.getLsbD_and]⟩
  | case5 w a b ha hb =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨xs, ea, ys, eb, e⟩ := e
    obtain ⟨p, ep, op⟩ := ha ea
    obtain ⟨q, eq, oq⟩ := hb eb
    refine ⟨p ||| q, by simp only [Expr.eval, ep, eq]; rfl, fun i hi => ?_⟩
    obtain ⟨l1, g1, v1⟩ := op i hi
    obtain ⟨l2, g2, v2⟩ := oq i hi
    obtain ⟨l, g, f⟩ := zipLits_get e g1 g2
    exact ⟨l, g, by rw [litOr_ok z v1 v2 f, BitVec.getLsbD_or]⟩
  | case6 w v a ha =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨xs, ea, rfl⟩ := e
    obtain ⟨p, ep, op⟩ := ha ea
    refine ⟨p.setWidth w, by simp only [Expr.eval, ep, resizeVal, Bool.false_eq_true, ite_false], fun i hi => ?_⟩
    have len : v ≤ xs.length := by
      by_cases v0 : v = 0
      · omega
      · obtain ⟨l, g, _⟩ := op (v - 1) (by omega)
        have := (List.getElem?_eq_some_iff.1 g).1
        omega
    have tl : (xs.take v).length = v := by simp [len]
    rw [BitVec.getLsbD_setWidth]
    by_cases c : i < v
    · obtain ⟨l, g, r⟩ := op i c
      refine ⟨l, ?_, by simp [hi, r]⟩
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt c]
      exact g
    · refine ⟨0, ?_, by simp [zero, BitVec.getLsbD_of_ge p i (by omega)]⟩
      rw [List.getElem?_append_right (by omega), tl, List.getElem?_replicate_of_lt (by omega)]
  | case7 w v a k ha =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨n, en, e⟩ := e
    split at e
    · next lt =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨xs, ea, rfl⟩ := e
      obtain ⟨p, ep, op⟩ := ha ea
      obtain ⟨q, eq, tq⟩ := symAmount_ok h en
      refine ⟨p >>> n, by simp only [Expr.eval, ep, eq, shift, tq, lt, ite_true], fun i hi => ?_⟩
      have len : w ≤ xs.length := by
        obtain ⟨l, g, _⟩ := op (w - 1) (by omega)
        have := (List.getElem?_eq_some_iff.1 g).1
        omega
      have tl : ((xs.take w).drop n).length = w - n := by simp [len]
      rw [BitVec.getLsbD_ushiftRight]
      by_cases c : n + i < w
      · obtain ⟨l, g, r⟩ := op (n + i) c
        refine ⟨l, ?_, r⟩
        rw [List.getElem?_append_left (by omega), List.getElem?_drop, List.getElem?_take_of_lt c]
        exact g
      · refine ⟨0, ?_, by simp [zero, BitVec.getLsbD_of_ge p (n + i) (by omega)]⟩
        rw [List.getElem?_append_right (by omega), tl, List.getElem?_replicate_of_lt (by omega)]
    · cases e
  | case8 w v a k ha =>
    intro ls e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨n, en, e⟩ := e
    split at e
    · next lt =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨xs, ea, rfl⟩ := e
      obtain ⟨p, ep, op⟩ := ha ea
      obtain ⟨q, eq, tq⟩ := symAmount_ok h en
      refine ⟨p <<< n, by simp only [Expr.eval, ep, eq, shift, tq, lt, ite_true], fun i hi => ?_⟩
      rw [BitVec.getLsbD_shiftLeft]
      by_cases c : i < n
      · exact ⟨0, by rw [List.getElem?_append_left (by simpa using c), List.getElem?_replicate_of_lt c],
          by simp [zero, c]⟩
      · obtain ⟨l, g, r⟩ := op (i - n) (by omega)
        refine ⟨l, ?_, by simp [hi, c, r]⟩
        rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt c), List.length_replicate]
        exact g
    · cases e
  | case9 => intro ls e; cases e

def SVal.ofValue {w : Nat} : Value w → SVal
  | .poison => .poison
  | .val b => .known b.toNat

theorem SVal.ofValue_holds (ρ : List Bool) {w : Nat} (x : Value w) : (SVal.ofValue x).Holds ρ x := by
  cases x with
  | poison => rfl
  | val b => simp [SVal.ofValue, SVal.Holds]

/-- A G_SELECT with a known condition gives one operand. Nothing about the other one is necessary. -/
def symArm (σ : SRegs) : {w : Nat} → Expr w → Option SVal
  | w, .select (.input c) (.input a) (.input b) => match σ 1 c with
    | .known n => some (σ w (if n % 2 = 1 then a else b))
    | _ => none
  | _, _ => none

theorem symArm_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {w : Nat} {x : Expr w} {v : SVal}
    (e : symArm σ x = some v) : v.Holds ρ (x.eval s.env) := by
  unfold symArm at e
  split at e
  · next c a b =>
    split at e
    · next n k =>
      cases e
      have g := h.holds 1 c
      rw [k] at g
      have g : s 1 c = .val (BitVec.ofNat 1 n) := g
      show (σ _ (if n % 2 = 1 then a else b)).Holds ρ (choose (s 1 c) (s _ a) (s _ b))
      rw [g]
      by_cases o : n % 2 = 1
      · have one : BitVec.ofNat 1 n = 1#1 := by apply BitVec.eq_of_toNat_eq; simp [o]
        simp only [choose, one, o, ite_true]; exact h.holds _ a
      · have zero : BitVec.ofNat 1 n = 0#1 := by apply BitVec.eq_of_toNat_eq; simp; omega
        simp only [choose, zero, o, ite_false]; exact h.holds _ b
    · cases e
  · cases e

def symEval (σ : SRegs) {w : Nat} (x : Expr w) : SVal :=
  if x.monoOn (known σ) then .ofValue (x.eval σ.regs.env) else
  match symArm σ x with
  | some v => v
  | none => match symBits σ x with
    | some ls => .bits ls
    | none => .unknown

theorem symEval_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {w : Nat} (x : Expr w) :
    (symEval σ x).Holds ρ (x.eval s.env) := by
  unfold symEval
  split
  · next m =>
    rw [(Expr.eval_mono h.env.1 x m).antisymm (Expr.eval_mono h.env.2 x m)]
    exact SVal.ofValue_holds ρ _
  · split
    · next e => exact symArm_ok h e
    · split
      · next e => exact symBits_ok h x e
      · trivial

/-- `none` is no evidence. -/
def symTraps (σ : SRegs) {w : Nat} (x : Expr w) : Option Bool :=
  if x.monoOn (known σ) then some (x.traps σ.regs.env) else if x.canTrap then none else some false

theorem symTraps_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {w : Nat} {x : Expr w} {b : Bool}
    (e : symTraps σ x = some b) : x.traps s.env = b := by
  unfold symTraps at e
  split at e
  · next m =>
    cases e
    have one := Expr.traps_mono h.env.1 x m
    have two := Expr.traps_mono h.env.2 x m
    cases p : x.traps s.env <;> cases q : x.traps σ.regs.env <;> simp_all
  · split at e
    · cases e
    · next c => cases e; exact Expr.traps_of_not_canTrap x _ (by simpa using c)

/-! ## The bits of a NaN -/

/-- Bit `i` is the literal `g i`, or the new variable `next + i`. -/
def pattern (next w : Nat) (g : Nat → Option Nat) : List Nat :=
  (List.range w).map fun i => (g i).getD (2 * (next + i))

theorem pattern_ok {ρ : List Bool} {next w : Nat} (size : ρ.length = next) {g : Nat → Option Nat} (b : BitVec w)
    (h : ∀ i, i < w → ∀ l, g i = some l → litVal ρ l = some (b.getLsbD i)) :
    ∃ ρ', Grows ρ ρ' ∧ ρ'.length = next + w ∧ BitsOK ρ' (pattern next w g) b := by
  refine ⟨ρ ++ (List.range w).map b.getLsbD, ⟨_, rfl⟩, by simp [size], fun i hi => ?_⟩
  refine ⟨(g i).getD (2 * (next + i)), by simp [pattern, List.getElem?_range hi], ?_⟩
  cases e : g i with
  | some l => exact Grows.lit ⟨_, rfl⟩ (h i hi l e)
  | none =>
    have a : 2 * (next + i) / 2 = next + i := by omega
    have m : 2 * (next + i) % 2 = 0 := by omega
    simp only [Option.getD_none, litVal, a, m]
    rw [List.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left]
    simp [List.getElem?_range hi]

/-- A quiet NaN with a free sign and a free payload. -/
def quietBits (f : FPFormat) (i : Nat) : Option Nat := if f.frac - 1 ≤ i ∧ i < f.width - 1 then some 1 else none

/-- A signaling NaN with a free sign and the payload `p`. -/
def signalBits (f : FPFormat) (p i : Nat) : Option Nat :=
  if i < f.frac - 1 then some (constLit (p.testBit i)) else if i < f.frac then some 0
  else if i < f.width - 1 then some 1 else none

theorem nan_bit {f : FPFormat} (h : f ∈ FPFormat.all) {s q p : Nat} (hq : q < 2) (hp : p < 2 ^ (f.frac - 1)) (i : Nat) :
    (f.nan s q p).testBit i = if i < f.frac - 1 then p.testBit i else if i < f.frac then q == 1
      else if i < f.width - 1 then true else s.testBit (i - (f.width - 1)) := by
  have shape : 0 < f.frac ∧ f.frac ≤ f.width - 1 := by
    simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨fp, fw⟩ := shape
  have low : 2 ^ (f.frac - 1) * q + p < 2 ^ f.frac := by
    have : 2 ^ f.frac = 2 ^ (f.frac - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
    have : 2 ^ (f.frac - 1) * q ≤ 2 ^ (f.frac - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have mid : 2 ^ f.frac * f.top + (2 ^ (f.frac - 1) * q + p) < 2 ^ (f.width - 1) := by
    have e : 2 ^ (f.width - 1) = 2 ^ f.frac * 2 ^ (f.width - 1 - f.frac) := by rw [← Nat.pow_add]; congr 1; omega
    have t : f.top + 1 = 2 ^ (f.width - 1 - f.frac) := Nat.sub_add_cancel (Nat.two_pow_pos _)
    rw [e, ← t, Nat.mul_succ]; omega
  have e : f.nan s q p = 2 ^ (f.width - 1) * s + (2 ^ f.frac * f.top + (2 ^ (f.frac - 1) * q + p)) := by
    simp only [FPFormat.nan, FPFormat.encode]
    rw [Nat.mul_comm s, Nat.mul_comm f.top, Nat.mul_comm q]; omega
  rw [e, Nat.testBit_two_pow_mul_add _ mid, Nat.testBit_two_pow_mul_add _ low, Nat.testBit_two_pow_mul_add _ hp]
  have tb : ∀ k, f.top.testBit k = decide (k < f.width - 1 - f.frac) := fun k => Nat.testBit_two_pow_sub_one ..
  by_cases a : i < f.frac - 1
  · simp [a, show i < f.width - 1 by omega, show i < f.frac by omega]
  · by_cases b : i < f.frac
    · have z : i - (f.frac - 1) = 0 := by omega
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp [a, b, z, show i < f.width - 1 by omega]
    · by_cases c : i < f.width - 1
      · simp [a, b, c, tb, show i - f.frac < f.width - 1 - f.frac by omega]
      · simp [a, b, c]

theorem ofNat_bit {w : Nat} (n i : Nat) (hi : i < w) : (BitVec.ofNat w n).getLsbD i = n.testBit i := by
  rw [BitVec.getLsbD_ofNat]; simp [hi]

/-- The forms of a NaN result. `q` and `p` are the quiet bit and the payload of the operand in the
    result format. -/
def NaNShape (f : FPFormat) (q p y : Nat) : Prop :=
  (∃ s p', p' < 2 ^ (f.frac - 1) ∧ y = f.nan s 1 p') ∨ (q = 0 ∧ ∃ s, y = f.nan s 0 p)

theorem carry_lt {a b : FPFormat} (ha : a ∈ FPFormat.all) (hb : b ∈ FPFormat.all) {p : Nat} (hp : p < 2 ^ (a.frac - 1)) :
    carry a b p < 2 ^ (b.frac - 1) := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [carry, FPFormat.half, FPFormat.bfloat, FPFormat.single, FPFormat.double, Nat.reduceLeDiff, ite_true,
      ite_false, Nat.reduceSub, Nat.reducePow] at hp ⊢ <;> omega

theorem quietBit_lt {f : FPFormat} (h : f ∈ FPFormat.all) (x : Nat) : f.quietBit x < 2 := by
  simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [FPFormat.quietBit, FPFormat.fraction, FPFormat.half, FPFormat.bfloat, FPFormat.single, FPFormat.double,
      Nat.reduceSub, Nat.reducePow] <;> omega

theorem castRun_shape {env : FPEnv} {a b : FPFormat} (ha : a ∈ FPFormat.all) (hb : b ∈ FPFormat.all) {x : Nat}
    (n : a.isNaN x = true) (k : Nat) :
    NaNShape b (a.quietBit x) (carry a b (a.payload x)) (castRun env a b x k) := by
  have pl : carry a b (a.payload x) < 2 ^ (b.frac - 1) := carry_lt ha hb (Nat.mod_lt _ (Nat.two_pow_pos _))
  have al : NaNAllowed b (env.extra (castKey a b) [x]) [(a.quietBit x, carry a b (a.payload x))] (castRun env a b x k) := by
    simp only [castRun, n, ite_true]
    exact nanResult_allowed ..
  generalize castRun env a b x k = y at al
  cases al with
  | @preferred s _ => exact .inl ⟨s, 0, Nat.two_pow_pos _, rfl⟩
  | @quieting s q p _ mem => cases List.mem_singleton.1 mem; exact .inl ⟨s, _, pl, rfl⟩
  | @unchanged s q p _ mem _ =>
    cases List.mem_singleton.1 mem
    have := quietBit_lt ha x
    have d : a.quietBit x = 0 ∨ a.quietBit x = 1 := by omega
    rcases d with d | d
    · exact .inr ⟨d, s, by rw [d]⟩
    · exact .inl ⟨s, _, pl, by rw [d]⟩
  | @extra s p _ lt _ => exact .inl ⟨s, p, lt, rfl⟩

theorem canonRun_shape {env : FPEnv} {f : FPFormat} {x : Nat} (n : f.isNaN x = true) (k q p : Nat) :
    NaNShape f q p (canonRun env f x k) := by
  simp only [canonRun, n, ite_true]
  split
  · exact .inl ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩
  · exact .inl ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos _), rfl⟩

theorem quiet_ok {ρ : List Bool} (z : ρ[0]? = some false) {f : FPFormat} (h : f ∈ FPFormat.all) {s p : Nat}
    (hp : p < 2 ^ (f.frac - 1)) : ∀ i, i < f.width → ∀ l, quietBits f i = some l →
      litVal ρ l = some ((BitVec.ofNat f.width (f.nan s 1 p)).getLsbD i) := by
  intro i hi l e
  unfold quietBits at e
  split at e
  · next c =>
    cases e
    rw [ofNat_bit _ _ hi, nan_bit h (by decide) hp]
    have : ¬ i < f.frac - 1 := by omega
    simp [this, c.2, litVal, z]
  · cases e

theorem signal_ok {ρ : List Bool} (z : ρ[0]? = some false) {f : FPFormat} (h : f ∈ FPFormat.all) {s p : Nat}
    (hp : p < 2 ^ (f.frac - 1)) : ∀ i, i < f.width → ∀ l, signalBits f p i = some l →
      litVal ρ l = some ((BitVec.ofNat f.width (f.nan s 0 p)).getLsbD i) := by
  intro i hi l e
  rw [ofNat_bit _ _ hi, nan_bit h (by decide) hp]
  unfold signalBits at e
  split at e
  · next c => cases e; rw [litVal_const z]; simp [c]
  · next c =>
    split at e
    · next d => cases e; simp [c, d, litVal, z]
    · next d =>
      split at e
      · next g => cases e; simp [c, d, g, litVal, z]
      · cases e

/-! ## Sites -/

/-- `FPOp.alts` has a rule for the operation. A square root has `rootAlts`. -/
def FPOp.modeled : FPOp → Bool
  | .cast a b | .castIn _ _ _ _ a b => decide (a ∈ FPFormat.all) && decide (b ∈ FPFormat.all)
  | .canon f | .canonIn _ _ f => decide (f ∈ FPFormat.all)
  | .root _ => false
  | .int _ _ f => decide (f ∈ FPFormat.all)

/-- The operand is an integer. Then there is no NaN. -/
def FPOp.integral : FPOp → Bool
  | .int .. => true
  | _ => false

/-- The operation has the default mode, or it has one result in each mode. -/
def FPOp.plain : FPOp → Bool
  | .cast _ _ | .canon _ | .root _ | .int .. => true
  | .castIn .. | .canonIn .. => false

/-- The literals show a quiet NaN. -/
def quietLits (f : FPFormat) (ls : List Nat) : Bool :=
  ((ls.drop (f.frac - 1)).take (f.width - f.frac)).length == f.width - f.frac &&
    ((ls.drop (f.frac - 1)).take (f.width - f.frac)).all (· == 1)

/-- The results of a site in the default mode. With a choice number there is one, and each target has that result. -/
def FPOp.plainAlts (o : FPOp) (next : Nat) (coin : Option Nat) : SVal → List SVal
  | .poison => [.poison]
  | .unknown => [.unknown]
  | .known x =>
    let x := x % 2 ^ o.src
    match o.exact x with
    | some c => [.known c]
    | none =>
      let quiet := SVal.bits (pattern next o.dst (quietBits o.to))
      match coin with
      | some n => match o.fixed x (n % 2 ^ o.coins) with
        | some c => [.known c]
        | none => match o with
          | .canon _ => [quiet]
          | _ => [.unknown]
      | none => match o with
        | .cast a b => if a.quietBit x = 0 then
            [quiet, .bits (pattern next b.width (signalBits b (carry a b (a.payload x))))] else [quiet]
        | .canon _ => [quiet]
        | _ => [.unknown]
  | .bits ls =>
    if !o.integral && quietLits o.from ls then
      match o, coin with
      | .cast _ b, some n => if n % 2 ^ b.coins / 2 % 4 = 0 then [.known (b.nan (n % 2 ^ b.coins % 2) 1 0)]
          else [.bits (pattern next b.width (quietBits b))]
      | _, _ => [.bits (pattern next o.dst (quietBits o.to))]
    else [.bits (pattern next o.dst fun _ => none)]

/-- The different numbers of a list. -/
def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then distinct xs else x :: distinct xs

theorem mem_distinct {y : Nat} : ∀ {xs : List Nat}, y ∈ xs → y ∈ distinct xs
  | x :: xs, m => by
    simp only [distinct]
    split
    · next c =>
      rcases List.mem_cons.1 m with rfl | m
      · exact mem_distinct (by simpa using c)
      · exact mem_distinct m
    · rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_distinct m)

/-- The results of a site. A denormal mode changes only the results for a number. The list has the result of each
    reading of the open points, so the test does not know the reading. -/
def FPOp.alts (o : FPOp) (next : Nat) (coin : Option Nat) (v : SVal) : List SVal :=
  if o.plain then o.plainAlts next coin v else match v with
  | .known x =>
    let y := x % 2 ^ o.src
    if o.from.isNaN y then o.base.plainAlts next coin v
    else (distinct (match coin with
      | some n => o.values y (n % 2 ^ o.coins)
      | none => o.every y)).map .known
  | v => o.base.plainAlts next coin v

/-- One result `v` of the list describes the value `x`, for some values of the new variables. -/
def Described (ρ : List Bool) (next : Nat) {w : Nat} (x : Value w) (vs : List SVal) : Prop :=
  ∃ v ∈ vs, ∃ ρ', Grows ρ ρ' ∧ ρ'.length = next + w ∧ v.Holds ρ' x

theorem Described.plain {ρ : List Bool} {next w : Nat} (size : ρ.length = next) {x : Value w} {v : SVal} {vs : List SVal}
    (mem : v ∈ vs) (h : v.Holds ρ x) : Described ρ next x vs :=
  ⟨v, mem, ρ ++ List.replicate w false, ⟨_, rfl⟩, by simp [size], h.grow ⟨_, rfl⟩⟩

theorem Described.pattern {ρ : List Bool} {next w : Nat} (size : ρ.length = next) {b : BitVec w} {g : Nat → Option Nat}
    {vs : List SVal} (mem : .bits (GMIR.pattern next w g) ∈ vs)
    (h : ∀ i, i < w → ∀ l, g i = some l → litVal ρ l = some (b.getLsbD i)) : Described ρ next (.val b) vs := by
  obtain ⟨ρ', a, c, d⟩ := pattern_ok size b h
  exact ⟨_, mem, ρ', a, c, b, rfl, d⟩

theorem quietLits_ok {ρ : List Bool} (z : ρ[0]? = some false) {f : FPFormat} (h : f ∈ FPFormat.all) {ls : List Nat}
    {b : BitVec f.width} (ok : BitsOK ρ ls b) (q : quietLits f ls = true) :
    f.isNaN b.toNat = true ∧ f.quietBit b.toNat = 1 := by
  have shape : 0 < f.frac ∧ f.frac < f.width - 1 := by
    simp only [FPFormat.all, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨fp, fw⟩ := shape
  simp only [quietLits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at q
  have one : ∀ i, i < f.width - f.frac → b.toNat.testBit (f.frac - 1 + i) = true := by
    intro i hi
    obtain ⟨l, g, v⟩ := ok (f.frac - 1 + i) (by omega)
    have m : l ∈ (ls.drop (f.frac - 1)).take (f.width - f.frac) := by
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      exact g
    have l1 := q.2 l m
    subst l1
    have : b.getLsbD (f.frac - 1 + i) = true := by simpa [litVal, z] using v.symm
    exact this
  have quiet : f.quietBit b.toNat = 1 := by
    have a := one 0 (by omega)
    have lt := quietBit_lt h b.toNat
    have e : f.fraction b.toNat / 2 ^ (f.frac - 1) = f.quietBit b.toNat := rfl
    have t : (f.fraction b.toNat).testBit (f.frac - 1) = true := by
      simp only [FPFormat.fraction, Nat.testBit_mod_two_pow]
      simpa [show f.frac - 1 < f.frac by omega] using a
    rw [Nat.testBit_eq_decide_div_mod_eq, e] at t
    have := of_decide_eq_true t
    omega
  have exp : f.exponent b.toNat = f.top := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [FPFormat.exponent, FPFormat.top, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
      Nat.testBit_div_two_pow]
    by_cases c : i < f.width - 1 - f.frac
    · have := one (i + 1) (by omega)
      rw [show f.frac - 1 + (i + 1) = i + f.frac by omega] at this
      simp [c, this]
    · simp [c]
  refine ⟨?_, quiet⟩
  have ne : f.fraction b.toNat ≠ 0 := by
    intro e
    rw [FPFormat.quietBit, e, Nat.zero_div] at quiet
    cases quiet
  simp [FPFormat.isNaN, exp, ne]

theorem FPOp.exact_none {o : FPOp} (pl : o.plain = true) (m : o.modeled = true) {x : Nat} (h : o.exact x = none) :
    o.integral = false ∧ o.from.isNaN x = true := by
  cases o with
  | castIn | canonIn => cases pl
  | root => cases m
  | int => cases h
  | cast | canon => simp only [FPOp.exact] at h; split at h <;> first | exact ⟨rfl, by assumption⟩ | cases h

theorem FPOp.shape {o : FPOp} (pl : o.plain = true) (m : o.modeled = true) (fp : o.integral = false) {x : Nat}
    (n : o.from.isNaN x = true) (env : FPEnv) (k : Nat) :
    o.to ∈ FPFormat.all ∧ NaNShape o.to (match o with | .cast a _ => a.quietBit x | _ => 1)
      (match o with | .cast a b => carry a b (a.payload x) | _ => 0) (o.run env x k) := by
  cases o with
  | castIn | canonIn => cases pl
  | cast a b =>
    simp only [FPOp.modeled, Bool.and_eq_true, decide_eq_true_eq] at m
    exact ⟨m.2, castRun_shape m.1 m.2 n k⟩
  | canon f =>
    simp only [FPOp.modeled, decide_eq_true_eq] at m
    exact ⟨m, canonRun_shape n k 1 0⟩
  | root f => cases m
  | int => cases fp

theorem FPOp.plainAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {o : FPOp}
    (pl : o.plain = true) (m : o.modeled = true) (env : FPEnv) {v : SVal} {x : Value o.src} (h : v.Holds ρ x) (n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue o.dst (o.run env) (n % 2 ^ o.coins) x) (o.plainAlts next coin v) := by
  cases v with
  | poison => cases h; exact .plain size (List.mem_singleton.2 rfl) rfl
  | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
  | known y =>
    cases h
    simp only [siteValue, BitVec.toNat_ofNat, FPOp.plainAlts]
    generalize y % 2 ^ o.src = y
    generalize hk : n % 2 ^ o.coins = k
    split
    · next c e =>
      rw [FPOp.exact_run e]
      exact .plain size (List.mem_singleton.2 rfl) rfl
    · next e =>
      obtain ⟨fp, nan⟩ := FPOp.exact_none pl m e
      obtain ⟨mem, sh⟩ := FPOp.shape pl m fp nan env k
      rcases hc with rfl | rfl
      · cases o with
        | root f => cases m
        | int => cases fp
        | castIn | canonIn => cases pl
        | canon f =>
          rcases sh with ⟨s, p, lt, eq⟩ | ⟨q, _⟩
          · rw [eq]
            exact .pattern size (List.mem_singleton.2 rfl) (quiet_ok z mem lt)
          · cases q
        | cast a b =>
          rcases sh with ⟨s, p, lt, eq⟩ | ⟨q, s, eq⟩
          · rw [eq]
            refine .pattern size (g := quietBits b) ?_ (quiet_ok z mem lt)
            show _ ∈ (if _ then _ else _)
            split <;> exact List.mem_cons_self ..
          · rw [eq]
            simp only [FPOp.modeled, Bool.and_eq_true, decide_eq_true_eq] at m
            have q : a.quietBit y = 0 := q
            refine .pattern size (g := signalBits b (carry a b (a.payload y))) ?_
              (signal_ok z mem (carry_lt m.1 m.2 (Nat.mod_lt _ (Nat.two_pow_pos _))))
            show _ ∈ (if _ then _ else _)
            rw [ite_eq_left q]
            exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
      · simp only [hk]
        split
        · next c f =>
          rw [FPOp.fixed_run f]
          exact .plain size (List.mem_singleton.2 rfl) rfl
        · cases o with
          | root f => cases m
          | int => cases fp
          | castIn | canonIn => cases pl
          | cast a b => exact .plain size (List.mem_singleton.2 rfl) trivial
          | canon f =>
            rcases sh with ⟨s, p, lt, eq⟩ | ⟨q, _⟩
            · rw [eq]
              exact .pattern size (List.mem_singleton.2 rfl) (quiet_ok z mem lt)
            · cases q
  | bits ls =>
    obtain ⟨b, rfl, ok⟩ := h
    simp only [siteValue, FPOp.plainAlts]
    generalize hk : n % 2 ^ o.coins = k
    split
    · next q =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at q
      obtain ⟨fp, q⟩ := q
      have src : o.from ∈ FPFormat.all := by
        cases o with
        | castIn | canonIn => cases pl
        | root => cases m
        | int => cases fp
        | cast => simp only [FPOp.modeled, Bool.and_eq_true, decide_eq_true_eq] at m; exact m.1
        | canon => simp only [FPOp.modeled, decide_eq_true_eq] at m; exact m
      have nq : o.from.isNaN b.toNat = true ∧ o.from.quietBit b.toNat = 1 := by
        cases o with
        | castIn | canonIn => cases pl
        | cast a c => exact quietLits_ok z src ok q
        | canon f => exact quietLits_ok z src ok q
        | root f => cases m
        | int => cases fp
      obtain ⟨mem, sh⟩ := FPOp.shape pl m fp nq.1 env k
      cases o with
      | root f => cases m
      | int => cases fp
      | castIn | canonIn => cases pl
      | canon f =>
        rcases sh with ⟨s, p, lt, eq⟩ | ⟨q, _⟩
        · rw [eq]
          exact .pattern size (List.mem_singleton.2 rfl) (quiet_ok z mem lt)
        · cases q
      | cast a c =>
        have full : ∀ vs, SVal.bits (pattern next c.width (quietBits c)) ∈ vs →
            Described ρ next (Value.val (BitVec.ofNat c.width (castRun env a c b.toNat k))) vs := by
          intro vs mv
          rcases sh with ⟨s, p, lt, eq⟩ | ⟨q0, _⟩
          · have eq : castRun env a c b.toNat k = c.nan s 1 p := eq
            rw [eq]
            exact .pattern size mv (quiet_ok z mem lt)
          · have q0 : a.quietBit b.toNat = 0 := q0
            have q1 : a.quietBit b.toNat = 1 := nq.2
            omega
        rcases hc with rfl | rfl
        · exact full _ (List.mem_singleton.2 rfl)
        · have hk : n % 2 ^ c.coins = k := hk
          show Described ρ next (Value.val (BitVec.ofNat c.width (castRun env a c b.toNat k))) (if _ then _ else _)
          rw [hk]
          split
          · next d =>
            have nan : a.isNaN b.toNat = true := nq.1
            have e : castRun env a c b.toNat k = c.nan (k % 2) 1 0 := by
              simp only [castRun, nan, ite_true, nanResult, d]
            rw [e]
            exact .plain size (List.mem_singleton.2 rfl) rfl
          · exact full _ (List.mem_singleton.2 rfl)
    · exact .pattern size (List.mem_singleton.2 rfl) fun _ _ _ e => by cases e

/-! ### Arithmetic -/

/-- The operand is not a signaling NaN. A symbolic operand is a quiet NaN. -/
def quietOperand (f : FPFormat) : SVal → Bool
  | .known x => !f.isNaN (x % 2 ^ f.width) || f.quietBit (x % 2 ^ f.width) == 1
  | .bits ls => quietLits f ls
  | _ => false

/-- A NaN result without a signaling operand. -/
def quietAlts (f : FPFormat) (next : Nat) (coin : Option Nat) : List SVal :=
  match coin with
  | some n => if n % 2 ^ f.coins / 2 % 4 = 0 then [.known (f.nan (n % 2 ^ f.coins % 2) 1 0)]
      else [.bits (pattern next f.width (quietBits f))]
  | none => [.bits (pattern next f.width (quietBits f))]

/-- The results of an operation on the known operands `xs`. `value` is the result that is not a NaN. -/
def resultAlts (f : FPFormat) (value : Option Nat) (next : Nat) (coin : Option Nat) (xs : List Nat) : List SVal :=
  match value with
  | some c => [.known c]
  | none =>
    let quiet := SVal.bits (pattern next f.width (quietBits f))
    match coin with
    | some n => match nanFixed f none xs (n % 2 ^ f.coins) with
      | some c => [.known c]
      | none => [quiet]
    | none => quiet :: ((f.nans xs).filter (·.1 == 0)).map fun q => .bits (pattern next f.width (signalBits f q.2))

/-- The results of G_FADD, G_FSUB, G_FMUL, G_FDIV or G_FREM. -/
def arithAlts (op : FPArithOp) (f : FPFormat) (next : Nat) (coin : Option Nat) (a b : SVal) : List SVal :=
  match a, b with
  | .poison, _ => [.poison]
  | _, .poison => [.poison]
  | .unknown, _ => [.unknown]
  | _, .unknown => [.unknown]
  | .known x, .known y =>
    let x := x % 2 ^ f.width
    let y := y % 2 ^ f.width
    resultAlts f (f.arithExact op x y) next coin [x, y]
  | a, b => if quietOperand f a && quietOperand f b then quietAlts f next coin
      else [.bits (pattern next f.width fun _ => none)]

/-- The results of G_FSQRT. -/
def rootAlts (f : FPFormat) (next : Nat) (coin : Option Nat) : SVal → List SVal
  | .poison => [.poison]
  | .unknown => [.unknown]
  | .known x =>
    let x := x % 2 ^ f.width
    resultAlts f (f.rootExact x) next coin [x]
  | .bits ls => if quietLits f ls then quietAlts f next coin else [.bits (pattern next f.width fun _ => none)]

theorem nans_mem {f : FPFormat} (h : f ∈ FPFormat.all) {xs : List Nat} {q p : Nat} (m : (q, p) ∈ f.nans xs) :
    q < 2 ∧ p < 2 ^ (f.frac - 1) ∧ ∃ x ∈ xs, f.isNaN x = true ∧ q = f.quietBit x := by
  obtain ⟨x, mem, e⟩ := List.mem_map.1 m
  cases e
  exact ⟨quietBit_lt h x, Nat.mod_lt _ (Nat.two_pow_pos _), x, (List.mem_filter.1 mem).1, (List.mem_filter.1 mem).2, rfl⟩

/-- A NaN result is quiet, or it is an unchanged signaling operand. -/
theorem nanResult_shape {f : FPFormat} (h : f ∈ FPFormat.all) (g : Nat → Bool) (xs : List Nat) (k : Nat) :
    (∃ s p, p < 2 ^ (f.frac - 1) ∧ nanResult f g (f.nans xs) k = f.nan s 1 p) ∨
    ∃ s p, (0, p) ∈ f.nans xs ∧ nanResult f g (f.nans xs) k = f.nan s 0 p := by
  have al := nanResult_allowed f g (f.nans xs) k
  generalize nanResult f g (f.nans xs) k = y at al
  cases al with
  | @preferred s _ => exact .inl ⟨s, 0, Nat.two_pow_pos _, rfl⟩
  | @quieting s q p _ mem => exact .inl ⟨s, p, (nans_mem h mem).2.1, rfl⟩
  | @unchanged s q p _ mem _ =>
    have lt := (nans_mem h mem).1
    have d : q = 0 ∨ q = 1 := by omega
    rcases d with rfl | rfl
    · exact .inr ⟨s, p, mem, rfl⟩
    · exact .inl ⟨s, p, (nans_mem h mem).2.1, rfl⟩
  | @extra s p _ lt _ => exact .inl ⟨s, p, lt, rfl⟩

/-- A choice that is not fixed selects a payload of the target. The result is quiet. -/
theorem nanResult_open (f : FPFormat) (g : Nat → Bool) (ins : List (Nat × Nat)) {k : Nat} (h : k / 2 % 4 = 3) :
    ∃ s p, p < 2 ^ (f.frac - 1) ∧ nanResult f g ins k = f.nan s 1 p := by
  simp only [nanResult, h]
  split
  · next c => exact ⟨_, _, c.1, rfl⟩
  · exact ⟨_, 0, Nat.two_pow_pos _, rfl⟩

theorem resultAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {f : FPFormat}
    (h : f ∈ FPFormat.all) (value : Option Nat) (g : Nat → Bool) (xs : List Nat) (n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) :
    Described ρ next (Value.val (BitVec.ofNat f.width (match value with
      | some r => r
      | none => nanResult f g (f.nans xs) (n % 2 ^ f.coins)))) (resultAlts f value next coin xs) := by
  cases value with
  | some c => exact .plain size (List.mem_singleton.2 rfl) rfl
  | none =>
    simp only [resultAlts]
    generalize hk : n % 2 ^ f.coins = k
    rcases hc with rfl | rfl
    · rcases nanResult_shape h g xs k with ⟨s, p, lt, e⟩ | ⟨s, p, mem, e⟩
      · rw [e]; exact .pattern size (List.mem_cons_self ..) (quiet_ok z h lt)
      · rw [e]
        refine .pattern size (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(0, p), List.mem_filter.2 ⟨mem, rfl⟩, rfl⟩))
          (signal_ok z h (nans_mem h mem).2.1)
    · simp only [hk]
      split
      · next c e =>
        have e := nanFixed_run e g
        dsimp only at e
        rw [e]; exact .plain size (List.mem_singleton.2 rfl) rfl
      · next e =>
        have o : k / 2 % 4 = 3 := by
          simp only [nanFixed] at e
          split at e
          · assumption
          · cases e
        obtain ⟨s, p, lt, e⟩ := nanResult_open f g (f.nans xs) o
        rw [e]; exact .pattern size (List.mem_singleton.2 rfl) (quiet_ok z h lt)

theorem quietAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {f : FPFormat}
    (h : f ∈ FPFormat.all) (g : Nat → Bool) {xs : List Nat} (quiet : ∀ x ∈ xs, f.isNaN x = true → f.quietBit x = 1)
    (n : Nat) {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (Value.val (BitVec.ofNat f.width (nanResult f g (f.nans xs) (n % 2 ^ f.coins))))
      (quietAlts f next coin) := by
  have full : ∀ vs, SVal.bits (pattern next f.width (quietBits f)) ∈ vs →
      Described ρ next (Value.val (BitVec.ofNat f.width (nanResult f g (f.nans xs) (n % 2 ^ f.coins)))) vs := by
    intro vs mv
    rcases nanResult_shape h g xs (n % 2 ^ f.coins) with ⟨s, p, lt, e⟩ | ⟨s, p, mem, _⟩
    · rw [e]; exact .pattern size mv (quiet_ok z h lt)
    · obtain ⟨_, _, x, m, nan, q⟩ := nans_mem h mem
      have := quiet x m nan
      omega
  rcases hc with rfl | rfl
  · exact full _ (List.mem_singleton.2 rfl)
  · simp only [quietAlts]
    split
    · next d =>
      have e : nanResult f g (f.nans xs) (n % 2 ^ f.coins) = f.nan (n % 2 ^ f.coins % 2) 1 0 := by
        simp only [nanResult, d]
      rw [e]; exact .plain size (List.mem_singleton.2 rfl) rfl
    · exact full _ (List.mem_singleton.2 rfl)

theorem Described.free {ρ : List Bool} {next : Nat} (size : ρ.length = next) {w : Nat} (b : BitVec w) :
    Described ρ next (.val b) [.bits (GMIR.pattern next w fun _ => none)] :=
  .pattern size (List.mem_singleton.2 rfl) fun _ _ _ e => by cases e

theorem quietOperand_ok {ρ : List Bool} (z : ρ[0]? = some false) {f : FPFormat} (h : f ∈ FPFormat.all) {v : SVal}
    {x : Value f.width} (g : v.Holds ρ x) (q : quietOperand f v = true) :
    ∃ b, x = .val b ∧ (f.isNaN b.toNat = true → f.quietBit b.toNat = 1) ∧
      ((∃ ls, v = .bits ls) → f.isNaN b.toNat = true) := by
  cases v with
  | known y =>
    refine ⟨_, g, fun nan => ?_, fun ⟨_, e⟩ => by cases e⟩
    rw [BitVec.toNat_ofNat] at nan ⊢
    simpa [quietOperand, nan] using q
  | bits ls =>
    obtain ⟨b, e, ok⟩ := g
    have := quietLits_ok z h ok q
    exact ⟨b, e, fun _ => this.2, fun _ => this.1⟩
  | _ => cases q

theorem SVal.Holds.defined {ρ : List Bool} {w : Nat} {x : Value w} {v : SVal} (g : v.Holds ρ x)
    (d : (∃ n, v = .known n) ∨ ∃ ls, v = .bits ls) : ∃ b, x = .val b := by
  rcases d with ⟨n, rfl⟩ | ⟨ls, rfl⟩
  · exact ⟨_, g⟩
  · obtain ⟨b, e, _⟩ := g; exact ⟨b, e⟩

/-- Both operands have a value, and one of them is symbolic. -/
private theorem arith_mixed {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false)
    {op : FPArithOp} {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv) {u v : SVal} {x y : Value f.width}
    (hu : u.Holds ρ x) (hv : v.Holds ρ y) (du : (∃ n, u = .known n) ∨ ∃ ls, u = .bits ls)
    (dv : (∃ n, v = .known n) ∨ ∃ ls, v = .bits ls) (sym : (∃ ls, u = .bits ls) ∨ ∃ ls, v = .bits ls) (n : Nat)
    {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) x y)
      (if quietOperand f u && quietOperand f v then quietAlts f next coin
        else [.bits (pattern next f.width fun _ => none)]) := by
  split
  · next q =>
    rw [Bool.and_eq_true] at q
    obtain ⟨a, rfl, qa, na⟩ := quietOperand_ok z h hu q.1
    obtain ⟨b, rfl, qb, nb⟩ := quietOperand_ok z h hv q.2
    have nan : (f.isNaN a.toNat || f.isNaN b.toNat) = true := by
      rcases sym with s | s
      · rw [na s]; rfl
      · rw [nb s, Bool.or_true]
    simp only [siteValue₂, arithRun, nan, ite_true]
    refine quietAlts_ok size z h _ (fun x m => ?_) n hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact qa
    · exact qb
  · obtain ⟨a, rfl⟩ := hu.defined du
    obtain ⟨b, rfl⟩ := hv.defined dv
    exact .free size _

theorem arithAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {op : FPArithOp}
    {f : FPFormat} (h : f ∈ FPFormat.all) (env : FPEnv) {u v : SVal} {x y : Value f.width} (hu : u.Holds ρ x)
    (hv : v.Holds ρ y) (n : Nat) {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) x y) (arithAlts op f next coin u v) := by
  have poison : u = .poison ∨ v = .poison → siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) x y = .poison := by
    rintro (rfl | rfl)
    · cases hu; rfl
    · cases hv; cases x <;> rfl
  cases u with
  | poison => rw [poison (.inl rfl)]; exact .plain size (List.mem_singleton.2 rfl) rfl
  | unknown =>
    cases v with
    | poison => rw [poison (.inr rfl)]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | _ => exact .plain size (List.mem_singleton.2 rfl) trivial
  | known a =>
    cases v with
    | poison => rw [poison (.inr rfl)]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
    | known b =>
      cases hu; cases hv
      simp only [siteValue₂, BitVec.toNat_ofNat, arithAlts]
      exact resultAlts_ok size z h (f.arithExact op (a % 2 ^ f.width) (b % 2 ^ f.width)) _ _ n hc
    | bits ls => exact arith_mixed size z h env hu hv (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) n hc
  | bits ls =>
    cases v with
    | poison => rw [poison (.inr rfl)]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
    | known b => exact arith_mixed size z h env hu hv (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc
    | bits ms => exact arith_mixed size z h env hu hv (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc

theorem rootAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {f : FPFormat}
    (h : f ∈ FPFormat.all) (env : FPEnv) {v : SVal} {x : Value f.width} (hv : v.Holds ρ x) (n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue f.width (rootRun env f) (n % 2 ^ f.coins) x) (rootAlts f next coin v) := by
  cases v with
  | poison => cases hv; exact .plain size (List.mem_singleton.2 rfl) rfl
  | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
  | known a =>
    cases hv
    simp only [siteValue, BitVec.toNat_ofNat, rootAlts]
    exact resultAlts_ok size z h (f.rootExact (a % 2 ^ f.width)) _ _ n hc
  | bits ls =>
    obtain ⟨b, rfl, ok⟩ := hv
    simp only [rootAlts]
    split
    · next q =>
      obtain ⟨nan, one⟩ := quietLits_ok z h ok q
      simp only [siteValue, rootRun, nan, ite_true]
      refine quietAlts_ok size z h _ (fun x m _ => ?_) n hc
      cases List.mem_singleton.1 m
      exact one
    · exact .free size _

theorem FPOp.alts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {o : FPOp}
    (m : o.modeled = true) (env : FPEnv) {v : SVal} {x : Value o.src} (h : v.Holds ρ x) (n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue o.dst (o.run env) (n % 2 ^ o.coins) x) (o.alts next coin v) := by
  by_cases pl : o.plain = true
  · rw [FPOp.alts.eq_def, ite_eq_left pl]
    exact FPOp.plainAlts_ok size z pl m env h n hc
  -- A NaN has the results of the default mode.
  have same : ∀ {b : BitVec o.src}, x = .val b → o.from.isNaN b.toNat = true →
      Described ρ next (siteValue o.dst (o.run env) (n % 2 ^ o.coins) x) (o.base.plainAlts next coin v) := by
    intro b e nan
    subst e
    cases o with
    | cast | canon | root | int => exact absurd rfl pl
    | castIn i w v o a c =>
      have nan : a.isNaN b.toNat = true := nan
      show Described ρ next (.val (BitVec.ofNat c.width (GMIR.castIn env i w v o a c b.toNat (n % 2 ^ c.coins)))) _
      rw [castIn_nan nan]
      exact FPOp.plainAlts_ok (o := .cast a c) size z rfl m env (x := .val b) h n hc
    | canonIn i u f =>
      have nan : f.isNaN b.toNat = true := nan
      show Described ρ next (.val (BitVec.ofNat f.width (GMIR.canonIn env i u f b.toNat (n % 2 ^ f.coins)))) _
      rw [canonIn_nan nan]
      exact FPOp.plainAlts_ok (o := .canon f) size z rfl m env (x := .val b) h n hc
  rw [FPOp.alts.eq_def, ite_eq_right pl]
  cases v with
  | poison => cases h; cases o <;> exact .plain size (List.mem_singleton.2 rfl) rfl
  | unknown => cases o <;> exact .plain size (List.mem_singleton.2 rfl) trivial
  | bits ls =>
    obtain ⟨b, e, ok⟩ := id h
    by_cases q : quietLits o.from ls = true
    · refine same e ?_
      cases o with
      | cast | canon | root | int => exact absurd rfl pl
      | castIn => simp only [FPOp.modeled, Bool.and_eq_true, decide_eq_true_eq] at m; exact (quietLits_ok z m.1 ok q).1
      | canonIn => simp only [FPOp.modeled, decide_eq_true_eq] at m; exact (quietLits_ok z m ok q).1
    · subst e
      have q' : ¬ (!o.base.integral && quietLits o.base.from ls) = true := by
        intro c
        rw [Bool.and_eq_true] at c
        exact q (by cases o <;> exact c.2)
      simp only [siteValue, FPOp.plainAlts, ite_eq_right q']
      cases o <;> exact .pattern size (List.mem_singleton.2 rfl) fun _ _ _ e => by cases e
  | known y =>
    have e : x = .val (BitVec.ofNat o.src y) := h
    dsimp only
    split
    · next nan => exact same e (by rw [BitVec.toNat_ofNat]; exact nan)
    · next nan =>
      subst e
      simp only [siteValue, BitVec.toNat_ofNat]
      refine .plain (v := .known (o.run env (y % 2 ^ o.src) (n % 2 ^ o.coins))) size (List.mem_map_of_mem ?_) rfl
      refine mem_distinct ?_
      have nan : o.from.isNaN (y % 2 ^ o.src) = false := by simpa using nan
      have conv : ∀ f, o ≠ .root f := by rintro f rfl; exact pl rfl
      rcases hc with rfl | rfl
      · exact FPOp.values_all conv nan env _
      · exact FPOp.values_run conv nan env _

/-! ### G_FMA and the minimum and maximum operations -/

/-- One result for each outcome in `vs`. -/
def outcomeAlts (f : FPFormat) (vs : List (Option Nat)) (next : Nat) (coin : Option Nat) (xs : List Nat) : List SVal :=
  vs.flatMap fun v => resultAlts f v next coin xs

/-- The known number, for an operation with two operands. The other operand is a quiet NaN. -/
def numberOperand (f : FPFormat) : SVal → Option Nat
  | .known x => if f.isNaN (x % 2 ^ f.width) then none else some (x % 2 ^ f.width)
  | _ => none

/-- The results for operands with a value that are not signaling NaNs. One of them is a symbolic quiet NaN. -/
def FPWide.silentAlts (next : Nat) (coin : Option Nat) (a b : SVal) : FPWide → List SVal
  | .fma f => quietAlts f next coin
  | .extreme op f => match numberOperand f a, numberOperand f b with
    | none, none => quietAlts f next coin
    | some x, none | none, some x => if op.rule = .propagate then quietAlts f next coin else [.known x]
    | some _, some _ => [.bits (pattern next f.width fun _ => none)]
  | .extremeIn _ _ _ f | .moded _ _ _ f | .integral _ _ _ f => [.bits (pattern next f.width fun _ => none)]

/-- The outcomes for the choice `coin`, or for each choice. -/
def FPWide.selected (o : FPWide) (coin : Option Nat) (x y z : Nat) : List (Option Nat) :=
  match coin with
  | some n => o.outcomes (n % 2 == 1) (n / 2 ^ o.format.coins % 2 == 1) (n / 2 ^ FPExtreme.coins o.format % 2 == 1) x y z
  | none => o.outcomes true true true x y z

/-- The results of an operation of GMIR/FPWide.lean. An operation with two operands reads the first two. -/
def wideAlts (o : FPWide) (next : Nat) (coin : Option Nat) (a b c : SVal) : List SVal :=
  match a, b, c with
  | .poison, _, _ | _, .poison, _ | _, _, .poison => [.poison]
  | .known x, .known y, .known z =>
    let f := o.format
    let x := x % 2 ^ f.width
    let y := y % 2 ^ f.width
    let z := z % 2 ^ f.width
    outcomeAlts f (o.selected coin x y z) next coin (o.ins x y z)
  | .unknown, _, _ | _, .unknown, _ | _, _, .unknown => [.unknown]
  | a, b, c =>
    if quietOperand o.format a && quietOperand o.format b && quietOperand o.format c then o.silentAlts next coin a b
    else [.bits (pattern next o.format.width fun _ => none)]

theorem Described.mono {ρ : List Bool} {next w : Nat} {x : Value w} {vs ws : List SVal} (h : Described ρ next x vs)
    (le : ∀ v ∈ vs, v ∈ ws) : Described ρ next x ws := by
  obtain ⟨v, m, r⟩ := h; exact ⟨v, le v m, r⟩

/-- The operands are numbers with a known pattern. -/
theorem wide_known {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {o : FPWide}
    (h : o.format ∈ FPFormat.all) (env : FPEnv) (a b c n : Nat) {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (Value.val (BitVec.ofNat o.format.width (o.run env a b c (n % 2 ^ o.coins))))
      (outcomeAlts o.format (o.selected coin a b c) next coin (o.ins a b c)) := by
  obtain ⟨v, mem, e⟩ := o.run_outcome env h a b c n
  rw [e]
  refine (resultAlts_ok size z h v (o.extra env a b c) (o.ins a b c) n hc).mono fun r m => List.mem_flatMap.2 ⟨v, ?_, m⟩
  rcases hc with rfl | rfl
  · exact o.outcomes_every _ _ _ _ _ _ mem
  · exact mem

private theorem number_none {ρ : List Bool} {f : FPFormat} {v : SVal} {b : BitVec f.width} (g : v.Holds ρ (.val b))
    (q : quietOperand f v = true) (nan : (∃ ls, v = .bits ls) → f.isNaN b.toNat = true) (e : numberOperand f v = none) :
    f.isNaN b.toNat = true := by
  cases v with
  | known y =>
    have g : Value.val b = .val (BitVec.ofNat f.width y) := g
    cases g
    rw [BitVec.toNat_ofNat]
    simp only [numberOperand] at e
    split at e
    · assumption
    · cases e
  | bits ls => exact nan ⟨ls, rfl⟩
  | _ => cases q

private theorem number_some {ρ : List Bool} {f : FPFormat} {v : SVal} {b : BitVec f.width} {x : Nat}
    (g : v.Holds ρ (.val b)) (e : numberOperand f v = some x) : f.isNaN b.toNat = false ∧ b.toNat = x := by
  cases v with
  | known y =>
    have g : Value.val b = .val (BitVec.ofNat f.width y) := g
    cases g
    rw [BitVec.toNat_ofNat]
    simp only [numberOperand] at e
    split at e
    · cases e
    · next n => cases e; exact ⟨by simpa using n, rfl⟩
  | _ => cases e

/-- The operands have a value, and one of them is symbolic. -/
private theorem wide_mixed {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {o : FPWide}
    (h : o.format ∈ FPFormat.all) (env : FPEnv) {u v w : SVal} {x y t : Value o.format.width} (hu : u.Holds ρ x)
    (hv : v.Holds ρ y) (hw : w.Holds ρ t) (du : (∃ n, u = .known n) ∨ ∃ ls, u = .bits ls)
    (dv : (∃ n, v = .known n) ∨ ∃ ls, v = .bits ls) (dw : (∃ n, w = .known n) ∨ ∃ ls, w = .bits ls)
    (sym : (∃ ls, u = .bits ls) ∨ (∃ ls, v = .bits ls) ∨ ∃ ls, w = .bits ls) (n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) x y t)
      (if quietOperand o.format u && quietOperand o.format v && quietOperand o.format w then o.silentAlts next coin u v
        else [.bits (pattern next o.format.width fun _ => none)]) := by
  split
  · next q =>
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨qu, qv⟩, qw⟩ := q
    obtain ⟨a, rfl, qa, na⟩ := quietOperand_ok z h hu qu
    obtain ⟨b, rfl, qb, nb⟩ := quietOperand_ok z h hv qv
    obtain ⟨c, rfl, qc, nc⟩ := quietOperand_ok z h hw qw
    simp only [siteValue₃]
    obtain ⟨r, mem, e⟩ := o.run_outcome env h a.toNat b.toNat c.toNat n
    rw [e]
    -- The numbers have no width, so the format of the operation can become `f`.
    obtain ⟨x, hx⟩ : ∃ x, x = a.toNat := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = b.toNat := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = c.toNat := ⟨_, rfl⟩
    rw [← hx, ← hy, ← ht] at mem ⊢
    have ka : numberOperand o.format u = none → o.format.isNaN x = true := fun e => hx ▸ number_none hu qu na e
    have kb : numberOperand o.format v = none → o.format.isNaN y = true := fun e => hy ▸ number_none hv qv nb e
    have la : ∀ k, numberOperand o.format u = some k → o.format.isNaN x = false ∧ x = k := fun _ e => hx ▸ number_some hu e
    have lb : ∀ k, numberOperand o.format v = some k → o.format.isNaN y = false ∧ y = k := fun _ e => hy ▸ number_some hv e
    rw [← hx] at qa na
    rw [← hy] at qb nb
    rw [← ht] at qc nc
    clear hx hy ht hu hv hw qu qv qw
    cases o with
    | extremeIn => exact .free size _
    | moded | integral => exact .free size _
    | fma f =>
      have nan : (f.isNaN x || f.isNaN y || f.isNaN t) = true := by
        rcases sym with s | s | s
        · have q : f.isNaN x = true := na s; rw [q]; rfl
        · have q : f.isNaN y = true := nb s; rw [q, Bool.or_true]; rfl
        · have q : f.isNaN t = true := nc s; rw [q, Bool.or_true]
      simp only [FPWide.outcomes, nan, ite_true] at mem
      cases List.mem_singleton.1 mem
      refine quietAlts_ok (f := f) size z h _ (fun x m => ?_) n hc
      simp only [FPWide.ins, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · exact qa
      · exact qb
      · exact qc
    | extreme op f =>
      have h : f ∈ FPFormat.all := h
      have quiet : ∀ w ∈ (FPWide.extreme op f).ins x y t, f.isNaN w = true → f.quietBit w = 1 := by
        intro w m nx
        simp only [FPWide.ins] at m
        split at m
        · have go : ∀ y, f.isNaN (f.quieten y) = true → f.quietBit (f.quieten y) = 1 := by
            intro y k
            cases s : f.isNaN y with
            | true => exact (FPFormat.quieten_fields h s).2.1
            | false => rw [FPFormat.quieten, s] at k; rw [ite_eq_right (by decide), s] at k; cases k
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl <;> exact go _ nx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl
          · exact qa nx
          · exact qb nx
      have full := quietAlts_ok (f := f) size z h ((FPWide.extreme op f).extra env x y t) quiet n hc
      -- One quiet NaN `m` and the number `k`.
      have one : ∀ {m k : Nat} {high : Bool}, f.quietBit m = 1 → r ∈ op.single f high m k →
          Described ρ next (Value.val (BitVec.ofNat f.width (outcomeResult f
            ((FPWide.extreme op f).extra env x y t) ((FPWide.extreme op f).ins x y t)
            (n % 2 ^ f.coins) r))) (if op.rule = .propagate then quietAlts f next coin else [.known k]) := by
        intro m k high qm mem
        unfold FPExtreme.single at mem
        cases s : op.rule <;> simp only [s, qm, ite_true] at mem <;> cases List.mem_singleton.1 mem <;>
          simp only [ite_true, ite_false, reduceCtorEq] <;>
          first | exact full | exact .plain size (List.mem_singleton.2 rfl) rfl
      simp only [FPWide.outcomes, FPExtreme.outcomes] at mem
      simp only [FPWide.silentAlts]
      cases ea : numberOperand f u with
      | none =>
        have a1 : f.isNaN x = true := ka ea
        cases eb : numberOperand f v with
        | none =>
          have b1 : f.isNaN y = true := kb eb
          simp only [a1, b1, ite_true] at mem
          cases List.mem_singleton.1 mem
          exact full
        | some k =>
          obtain ⟨b0, rfl⟩ : f.isNaN y = false ∧ y = k := lb k eb
          simp only [a1, b0, ite_true, ite_false, Bool.false_eq_true] at mem
          exact one (qa a1) mem
      | some k =>
        obtain ⟨a0, rfl⟩ : f.isNaN x = false ∧ x = k := la k ea
        cases eb : numberOperand f v with
        | none =>
          have b1 : f.isNaN y = true := kb eb
          simp only [a0, b1, ite_true, ite_false, Bool.false_eq_true] at mem
          exact one (qb b1) mem
        | some _ => exact .free size _
  · obtain ⟨a, rfl⟩ := hu.defined du
    obtain ⟨b, rfl⟩ := hv.defined dv
    obtain ⟨c, rfl⟩ := hw.defined dw
    exact .free size _

theorem wideAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {o : FPWide}
    (h : o.format ∈ FPFormat.all) (env : FPEnv) {u v w : SVal} {x y t : Value o.format.width} (hu : u.Holds ρ x)
    (hv : v.Holds ρ y) (hw : w.Holds ρ t) (n : Nat) {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) x y t) (wideAlts o next coin u v w) := by
  have poison : u = .poison ∨ v = .poison ∨ w = .poison →
      siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) x y t = .poison := by
    rintro (rfl | rfl | rfl)
    · cases hu; rfl
    · cases hv; cases x <;> rfl
    · cases hw; cases x <;> cases y <;> rfl
  cases u with
  | poison => rw [poison (.inl rfl)]; exact .plain size (List.mem_singleton.2 rfl) rfl
  | unknown =>
    cases v with
    | poison => rw [poison (.inr (.inl rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | _ => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | _ => exact .plain size (List.mem_singleton.2 rfl) trivial
  | known a => cases v with
    | poison => rw [poison (.inr (.inl rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | unknown => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | _ => exact .plain size (List.mem_singleton.2 rfl) trivial
    | known b => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
      | known c =>
        cases hu; cases hv; cases hw
        simp only [siteValue₃, BitVec.toNat_ofNat, wideAlts]
        exact wide_known size z h env _ _ _ n hc
      | bits ls => exact wide_mixed size z h env hu hv hw (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inr (.inr ⟨_, rfl⟩)) n hc
    | bits ms => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
      | known c => exact wide_mixed size z h env hu hv hw (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inr (.inl ⟨_, rfl⟩)) n hc
      | bits ls => exact wide_mixed size z h env hu hv hw (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inr (.inl ⟨_, rfl⟩)) n hc
  | bits ks => cases v with
    | poison => rw [poison (.inr (.inl rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
    | unknown => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | _ => exact .plain size (List.mem_singleton.2 rfl) trivial
    | known b => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
      | known c => exact wide_mixed size z h env hu hv hw (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc
      | bits ls => exact wide_mixed size z h env hu hv hw (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc
    | bits ms => cases w with
      | poison => rw [poison (.inr (.inr rfl))]; exact .plain size (List.mem_singleton.2 rfl) rfl
      | unknown => exact .plain size (List.mem_singleton.2 rfl) trivial
      | known c => exact wide_mixed size z h env hu hv hw (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc
      | bits ls => exact wide_mixed size z h env hu hv hw (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) n hc

/-! ### The instructions of the fast-math flags -/

/-- `flip` has at most two results. A hole gives its operand, because its flags alone permit nothing (`FPEnv.Idle`). -/
def markAlts (m : FPMark) (coin : Option Nat) (v : SVal) : List SVal :=
  match v, m with
  | .poison, _ => [.poison]
  | v, .hole _ _ => [v]
  | .known x, .flip f => match coin with
    | none => [.known (flipRun f (x % 2 ^ f.width) 0), .known (flipRun f (x % 2 ^ f.width) 1)]
    | some n => [.known (flipRun f (x % 2 ^ f.width) (n % 2 ^ m.coins))]
  | .bits ls, .flip f => if quietLits f ls then [.bits ls] else [.unknown]
  | .unknown, .flip _ => [.unknown]

theorem FPFormat.nan_not_zero {f : FPFormat} {x : Nat} (h : f.isNaN x = true) : f.isZero x = false := by
  cases z : f.isZero x with
  | false => rfl
  | true =>
    simp only [FPFormat.isNaN, FPFormat.isZero, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h z
    omega

theorem markAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (z : ρ[0]? = some false) {m : FPMark}
    (h : m.format ∈ FPFormat.all) {env : FPEnv} (idle : env.Idle) {x : Value m.format.width} {v : SVal}
    (g : v.Holds ρ x) (n : Nat) {coin : Option Nat} (hc : coin = none ∨ coin = some n) :
    Described ρ next (siteValue m.format.width (m.run env) (n % 2 ^ m.coins) x) (markAlts m coin v) := by
  have poison : v = .poison → Described ρ next (siteValue m.format.width (m.run env) (n % 2 ^ m.coins) x)
      (markAlts m coin v) := by
    rintro rfl
    cases (show x = .poison from g)
    exact .plain size (List.mem_singleton.2 rfl) rfl
  -- The instruction keeps the operand.
  have keep : (∀ y, m.run env y (n % 2 ^ m.coins) = y) →
      v.Holds ρ (siteValue m.format.width (m.run env) (n % 2 ^ m.coins) x) := by
    intro same
    have e : siteValue m.format.width (m.run env) (n % 2 ^ m.coins) x = x := by
      cases x with
      | poison => rfl
      | val b => simp only [siteValue, same, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact e.symm ▸ g
  cases m with
  | hole L f =>
    have alts : markAlts (.hole L f) coin v = [v] := by cases v <;> rfl
    rw [alts]
    exact .plain size (List.mem_singleton.2 rfl) (keep fun y => holeRun_idle idle L y _)
  | flip f =>
    cases v with
    | poison => exact poison rfl
    | unknown => exact .plain size (List.mem_singleton.2 rfl) True.intro
    | known y =>
      cases (show x = .val (BitVec.ofNat f.width y) from g)
      have value : ∀ k, siteValue f.width (flipRun f) k (.val (BitVec.ofNat f.width y)) =
          .val (BitVec.ofNat f.width (flipRun f (y % 2 ^ f.width) k)) := fun k => by
        simp only [siteValue, BitVec.toNat_ofNat]
      rcases hc with rfl | rfl
      · have two : n % 2 ^ 1 = 0 ∨ n % 2 ^ 1 = 1 := by omega
        rcases two with e | e
        · exact .plain size (List.mem_cons_self ..) ((congrArg (fun k => siteValue f.width (flipRun f) k _) e).trans (value 0))
        · exact .plain size (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
            ((congrArg (fun k => siteValue f.width (flipRun f) k _) e).trans (value 1))
      · exact .plain size (List.mem_singleton.2 rfl) (value _)
    | bits ls =>
      show Described _ _ _ (if quietLits f ls then [.bits ls] else [.unknown])
      split
      · next q =>
        obtain ⟨b, rfl, ok⟩ := g
        have nan := (quietLits_ok z h ok q).1
        refine .plain size (List.mem_singleton.2 rfl) ⟨b, ?_, ok⟩
        have same : ∀ (c : BitVec f.width) (k : Nat), f.isNaN c.toNat = true →
            siteValue f.width (flipRun f) k (.val c) = .val c := fun c k nan => by
          simp only [siteValue, flipRun_other (FPFormat.nan_not_zero nan), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact same b _ nan
      · exact .plain size (List.mem_singleton.2 rfl) True.intro

/-- An arbitrary value. One bit has its two values as separate results: an operation with a range needs a known direction
    of the rounding (GMIR/FPReading.lean). -/
def anyAlts (next w : Nat) : Option Nat → List SVal
  | none => if w = 1 then [.known 0, .known 1] else [.bits (pattern next w fun _ => none)]
  | some n => [.known n]

theorem anyAlts_ok {ρ : List Bool} {next : Nat} (size : ρ.length = next) (w n : Nat) {coin : Option Nat}
    (hc : coin = none ∨ coin = some n) : Described ρ next (.val (BitVec.ofNat w n)) (anyAlts next w coin) := by
  rcases hc with rfl | rfl
  · simp only [anyAlts]
    split
    · next one =>
      subst one
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · exact .plain size (List.mem_cons_self ..) (congrArg Value.val (BitVec.eq_of_toNat_eq (by simp [e])))
      · exact .plain size (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
          (congrArg Value.val (BitVec.eq_of_toNat_eq (by simp [e])))
    · exact .pattern size (List.mem_singleton.2 rfl) fun _ _ _ e => by cases e
  · exact .plain size (List.mem_singleton.2 rfl) rfl

/-- The results of a site of GMIR/Choice.lean. -/
def choiceAlts (σ : SRegs) (next : Nat) (coin : Option Nat) : ChoiceInst → List SVal
  | .pick w _ => anyAlts next w coin
  | .freeze w _ s => match σ w s with
    | .poison => anyAlts next w coin
    | .known n => [.known n]
    | .bits ls => [.bits ls]
    | .unknown => [.bits (pattern next w fun _ => none)]
  | .anyext v w _ s => match σ v s, coin with
    | .poison, _ => [.poison]
    | .unknown, _ => [.unknown]
    -- A concrete value, so that a conversion or an arithmetic operation can read it.
    | .known m, some n => match GMIR.anyext (.val (BitVec.ofNat v m)) (BitVec.ofNat w n) with
      | .val b => [.known b.toNat]
      | .poison => [.unknown]
    | x, _ => match x.lits v with
      | some ls => [.bits (pattern next w fun i => if i < v then ls[i]? else coin.map fun n => constLit (n.testBit i))]
      | none => [.unknown]
  | .use w _ s f => match σ 1 f with
    | .known b => if b % 2 = 1 then anyAlts next w coin else [σ w s]
    | _ => [.unknown]
  | _ => [.unknown]

theorem choiceAlts_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {i : ChoiceInst}
    {n : Nat} {coin : Option Nat} (hc : coin = none ∨ coin = some n) (det : ∀ j, i ≠ .det j) :
    ∃ x : Value i.def.1, i.run s n = some (s.set i.def.1 i.def.2 x) ∧ Described ρ next x (choiceAlts σ next coin i) := by
  cases i with
  | det j => exact absurd rfl (det j)
  | pick w d => exact ⟨_, rfl, anyAlts_ok h.size w n hc⟩
  | call | call₂ | call₃ => exact ⟨_, rfl, .plain h.size (List.mem_singleton.2 rfl) trivial⟩
  | freeze w d x =>
    refine ⟨_, rfl, ?_⟩
    have g := h.holds w x
    simp only [choiceAlts]
    cases e : σ w x with
    | poison =>
      rw [e] at g
      have g : s w x = .poison := g
      rw [g]
      exact anyAlts_ok h.size w n hc
    | known m =>
      rw [e] at g
      have g : s w x = .val (BitVec.ofNat w m) := g
      rw [g]
      exact .plain h.size (List.mem_singleton.2 rfl) rfl
    | bits ls =>
      rw [e] at g
      obtain ⟨b, g, ok⟩ := g
      rw [g]
      exact .plain h.size (List.mem_singleton.2 rfl) ⟨b, rfl, ok⟩
    | unknown =>
      obtain ⟨b, eb⟩ : ∃ b, GMIR.freeze (s w x) (BitVec.ofNat w n) = .val b := by cases s w x <;> exact ⟨_, rfl⟩
      rw [eb]
      exact .pattern h.size (List.mem_singleton.2 rfl) fun _ _ _ e => by cases e
  | anyext v w d x =>
    refine ⟨_, rfl, ?_⟩
    have g := h.holds v x
    simp only [choiceAlts]
    have value : ∀ ls, (∃ b, s v x = .val b ∧ BitsOK ρ ls b) → Described ρ next (GMIR.anyext (s v x) (BitVec.ofNat w n))
        [.bits (pattern next w fun i => if i < v then ls[i]? else coin.map fun n => constLit (n.testBit i))] := by
      rintro ls ⟨b, eb, ok⟩
      rw [eb]
      refine .pattern h.size (List.mem_singleton.2 rfl) fun i hi l el => ?_
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_allOnes, ofNat_bit _ _ hi]
      by_cases c : i < v
      · simp only [c, ite_true] at el
        obtain ⟨l', a, r⟩ := ok i c
        rw [el] at a; cases a
        simp [r, c, hi]
      · simp only [c, ite_false] at el
        rcases hc with rfl | rfl
        · cases el
        · cases el
          rw [litVal_const h.zero]
          simp [c, hi, BitVec.getLsbD_of_ge b i (Nat.le_of_not_lt c)]
    cases e : σ v x with
    | poison =>
      rw [e] at g
      have g : s v x = .poison := g
      rw [g]
      exact .plain h.size (List.mem_singleton.2 rfl) rfl
    | unknown => exact .plain h.size (List.mem_singleton.2 rfl) trivial
    | known m =>
      rw [e] at g
      rcases hc with rfl | rfl
      · exact value _ (SVal.lits_ok h.zero g rfl)
      · have g : s v x = .val (BitVec.ofNat v m) := g
        rw [g]
        exact .plain h.size (List.mem_singleton.2 rfl)
          (congrArg Value.val (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm)
    | bits ls => rw [e] at g; exact value _ (SVal.lits_ok h.zero g rfl)
  | use w d x f =>
    refine ⟨_, rfl, ?_⟩
    have g := h.holds 1 f
    simp only [choiceAlts]
    cases e : σ 1 f with
    | known b =>
      rw [e] at g
      have g : s 1 f = .val (BitVec.ofNat 1 b) := g
      rw [g]
      by_cases c : b % 2 = 1
      · have one : BitVec.ofNat 1 b = 1#1 := by apply BitVec.eq_of_toNat_eq; simp [c]
        simp only [c, ite_true, useValue, one]
        exact anyAlts_ok h.size w n hc
      · have one : BitVec.ofNat 1 b ≠ 1#1 := by
          intro q
          have := congrArg BitVec.toNat q
          simp at this
          omega
        simp only [c, ite_false, useValue, one]
        exact .plain h.size (List.mem_singleton.2 rfl) (h.holds w x)
    | _ => exact .plain h.size (List.mem_singleton.2 rfl) trivial

/-! ## One block -/

/-- Compute a value before its use, so the kernel does not repeat the work. -/
def SVal.force (k : SVal → Bool) : SVal → Bool
  | .known 0 => k (.known 0)
  | .known (n+1) => k (.known (n+1))
  | v => k v

theorem SVal.force_eq (k : SVal → Bool) (v : SVal) : v.force k = k v := by
  cases v with
  | known n => cases n <;> rfl
  | _ => rfl

/-- The results of an instruction that is not deterministic. An operation of a later stage gives no information. -/
def FPInst.alts (σ : SRegs) (next : Nat) (coin : Option Nat) (i : FPInst) : List SVal :=
  match i with
  | .base j => choiceAlts σ next coin j
  | .cast a b _ s => (FPOp.cast a b).alts next coin (σ a.width s)
  | .canon f _ s => (FPOp.canon f).alts next coin (σ f.width s)
  | .int g v f _ s => (FPOp.int g v f).alts next coin (σ v s)
  | .arith op f _ a b => arithAlts op f next coin (σ f.width a) (σ f.width b)
  | .root f _ s => rootAlts f next coin (σ f.width s)
  | .castIn i w u o a b _ s => (FPOp.castIn i w u o a b).alts next coin (σ a.width s)
  | .canonIn i o f _ s => (FPOp.canonIn i o f).alts next coin (σ f.width s)
  | .wide o _ a b c => wideAlts o next coin (σ o.format.width a) (σ o.format.width b) (σ o.format.width c)
  | .mark m _ s => markAlts m coin (σ m.format.width s)
  | .rewrite _ _ _ _ _ => [.unknown]      -- Nothing is known about a rewrite without a rule.

def FPInst.modeled : FPInst → Bool
  | .cast a b _ _ => (FPOp.cast a b).modeled
  | .canon f _ _ => (FPOp.canon f).modeled
  | .int g v f _ _ => (FPOp.int g v f).modeled
  | .castIn i w u o a b _ _ => (FPOp.castIn i w u o a b).modeled
  | .canonIn i o f _ _ => (FPOp.canonIn i o f).modeled
  | .arith _ f _ _ _ | .root f _ _ => decide (f ∈ FPFormat.all)
  | .wide o _ _ _ _ => decide (o.format ∈ FPFormat.all)
  | .base _ => true
  | .mark m _ _ => decide (m.format ∈ FPFormat.all)
  | .rewrite _ _ _ _ _ => true

/-- `k` holds for each result of the instructions, and `u` for undefined behavior. The list `coins`
    fixes the choices. Without it, `k` holds for all choices. -/
def symInsts (u : Bool) (k : SRegs → Nat → Bool) : List FPInst → Option (List Nat) → SRegs → Nat → Bool
  | [], _, σ, next => k σ next
  | .base (.det i) :: rest, coins, σ, next =>
    match symTraps σ i.e with
    | none => false
    | some true => u
    | some false => (symEval σ i.e).force fun v => symInsts u k rest (coins.map List.tail) (σ.set i.w i.dst v) next
  | i :: rest, coins, σ, next => i.modeled &&
    (i.alts σ next (coins.map (·.headD 0))).all fun v =>
      v.force fun v => symInsts u k rest (coins.map List.tail) (σ.set i.def.1 i.def.2 v) (next + i.def.1)

/-- Only a mark uses the idle-environment premise of the refutation checker. -/
private def unmarked : FPInst → Bool
  | .mark .. => false
  | _ => true

private theorem symInsts_safe {env : FPEnv} {u : Bool} {k : SRegs → Nat → Bool} : ∀ {A : List FPInst} {coins : Option (List Nat)}
    {ns : List Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs}, (env.Idle ∨ A.all unmarked = true) →
    (coins = none ∨ coins = some ns) →
    St ρ next σ s → symInsts u k A coins σ next = true →
      (runWith (compileAll env A) ns s = none ∧ u = true) ∨
      ∃ t ρ' σ', runWith (compileAll env A) ns s = some t ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' t ∧ k σ' ρ'.length = true
  | [], coins, ns, ρ, next, σ, s, _, _, h, e => .inr ⟨s, ρ, σ, rfl, .refl ρ, h.size ▸ h, by rw [h.size]; exact e⟩
  | i :: A, coins, ns, ρ, next, σ, s, safe, hc, h, e => by
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have tails : coins.map List.tail = none ∨ coins.map List.tail = some ns.tail := by
      rcases hc with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have heads : coins.map (·.headD 0) = none ∨ coins.map (·.headD 0) = some (ns.headD 0) := by
      rcases hc with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    -- The rest of the list, from a described state.
    have next' : ∀ {t : Regs} {ρ1 : List Bool} {σ1 : SRegs}, (i.compile env).run s (ns.headD 0) = some t → Grows ρ ρ1 →
        St ρ1 ρ1.length σ1 t → symInsts u k A (coins.map List.tail) σ1 ρ1.length = true →
        (runWith (compileAll env (i :: A)) ns s = none ∧ u = true) ∨
        ∃ t ρ' σ', runWith (compileAll env (i :: A)) ns s = some t ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' t ∧
          k σ' ρ'.length = true := by
      intro t ρ1 σ1 run g st e
      have split : runWith (compileAll env (i :: A)) ns s = runWith (compileAll env A) ns.tail t := by
        show runWith (i.compile env :: compileAll env A) ns s = _
        simp only [runWith, run]
      rw [split]
      rcases symInsts_safe (safe.imp_right And.right) tails st e with x | ⟨t', ρ', σ', a, b, c, d⟩
      · exact .inl x
      · exact .inr ⟨t', ρ', σ', a, g.trans b, c, d⟩
    -- A site: one result of the list describes the value.
    have site : ∀ {x : Value i.def.1}, (i.compile env).run s (ns.headD 0) = some (s.set i.def.1 i.def.2 x) →
        Described ρ next x (i.alts σ next (coins.map (·.headD 0))) →
        ((i.alts σ next (coins.map (·.headD 0))).all fun v => v.force fun v =>
          symInsts u k A (coins.map List.tail) (σ.set i.def.1 i.def.2 v) (next + i.def.1)) = true →
        (runWith (compileAll env (i :: A)) ns s = none ∧ u = true) ∨
        ∃ t ρ' σ', runWith (compileAll env (i :: A)) ns s = some t ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' t ∧
          k σ' ρ'.length = true := by
      rintro x run ⟨v, mem, ρ1, g, size, hv⟩ all
      have a := List.all_eq_true.1 all v mem
      rw [SVal.force_eq] at a
      exact next' run g (h.set g rfl hv) (size ▸ a)
    cases i with
    | cast a b d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (FPOp.alts_ok (o := .cast a b) h.size h.zero e.1 env (h.holds a.width x) _ heads) e.2
    | canon f d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (FPOp.alts_ok (o := .canon f) h.size h.zero e.1 env (h.holds f.width x) _ heads) e.2
    | arith op f d a b =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (arithAlts_ok h.size h.zero (of_decide_eq_true e.1) env (h.holds f.width a) (h.holds f.width b) _
        heads) e.2
    | root f d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (rootAlts_ok h.size h.zero (of_decide_eq_true e.1) env (h.holds f.width x) _ heads) e.2
    | int g v f d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (FPOp.alts_ok (o := .int g v f) h.size h.zero e.1 env (h.holds v x) _ heads) e.2
    | castIn i w u o a b d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (FPOp.alts_ok (o := .castIn i w u o a b) h.size h.zero e.1 env (h.holds a.width x) _ heads) e.2
    | canonIn i o f d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (FPOp.alts_ok (o := .canonIn i o f) h.size h.zero e.1 env (h.holds f.width x) _ heads) e.2
    | wide o d a b c =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (wideAlts_ok h.size h.zero (of_decide_eq_true e.1) env (h.holds o.format.width a)
        (h.holds o.format.width b) (h.holds o.format.width c) _ heads) e.2
    | mark m d x =>
      simp only [symInsts, Bool.and_eq_true] at e
      have idle := safe.resolve_right (by simp [unmarked])
      exact site rfl (markAlts_ok h.size h.zero (of_decide_eq_true e.1) idle (h.holds m.format.width x) _ heads) e.2
    | rewrite R d x a b =>
      simp only [symInsts, Bool.and_eq_true] at e
      exact site rfl (.plain h.size (List.mem_singleton.2 rfl) True.intro) e.2
    | base c =>
      by_cases det : ∃ j, c = .det j
      · obtain ⟨j, rfl⟩ := det
        simp only [symInsts] at e
        split at e
        · cases e
        · next t =>
          have tr := symTraps_ok h t
          refine .inl ⟨?_, e⟩
          show runWith (.det j :: compileAll env A) ns s = none
          simp only [runWith, ChoiceInst.run, Inst.exec, tr, ite_true]
        · next t =>
          have tr := symTraps_ok h t
          rw [SVal.force_eq] at e
          refine next' (t := s.set j.w j.dst (j.e.eval s.env)) ?_ (.refl ρ)
            (h.set (.refl ρ) rfl (symEval_ok h j.e)) (h.size ▸ e)
          show j.exec s = _
          simp only [Inst.exec, tr, Bool.false_eq_true, ite_false]
      · have no : ∀ j, c ≠ .det j := fun j q => det ⟨j, q⟩
        obtain ⟨x, run, dsc⟩ := choiceAlts_ok h heads no
        refine site (x := x) run dsc ?_
        cases c with
        | det j => exact absurd rfl (no j)
        | _ => simp only [symInsts, Bool.and_eq_true] at e; exact e.2

theorem symInsts_ok {env : FPEnv} (idle : env.Idle) {u : Bool} {k : SRegs → Nat → Bool} : ∀ {A : List FPInst} {coins : Option (List Nat)}
    {ns : List Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs}, (coins = none ∨ coins = some ns) →
    St ρ next σ s → symInsts u k A coins σ next = true →
      (runWith (compileAll env A) ns s = none ∧ u = true) ∨
      ∃ t ρ' σ', runWith (compileAll env A) ns s = some t ∧ Grows ρ ρ' ∧ St ρ' ρ'.length σ' t ∧ k σ' ρ'.length = true :=
  symInsts_safe (.inl idle)

/-! ## Constant folds under a shared i1 condition

Check every outcome on both sides. An unresolved payload cannot establish a known value.
A poison source condition imposes no constraint on the target condition. -/

namespace FPSelect

def entry (c : Nat) (v : SVal) : SRegs := fun w i => if w = 1 ∧ i = c then v else .unknown

private theorem entry_ok {c : Nat} {v : SVal} {s : Regs} (h : v.Holds [false] (s 1 c)) :
    St [false] 1 (entry c v) s := by
  refine ⟨rfl, rfl, fun w i => ?_⟩
  unfold entry
  split
  · next e => obtain ⟨rfl, rfl⟩ := e; exact h
  · trivial

def outputRefines : SVal → SVal → Bool
  | .poison, _ => true
  | .known a, .known b => a == b
  | _, _ => false

private theorem outputRefines_ok {w : Nat} {a b : SVal} {x y : Value w} {ρ τ : List Bool}
    (ha : a.Holds ρ x) (hb : b.Holds τ y) (h : outputRefines a b = true) : Refines x y := by
  cases a with
  | poison => rw [show x = .poison from ha]; trivial
  | known n =>
    cases b <;> simp [outputRefines] at h
    rw [show x = _ from ha, show y = _ from hb, h]
    exact .refl _
  | _ => cases b <;> cases h

def branch (A B : List FPInst) (c d : Nat) (outs : List (Nat × Nat × Nat)) (x y : SVal) : Bool :=
  symInsts false (fun σ _ =>
    symInsts false (fun τ _ => outs.all fun (w, a, b) => outputRefines (σ w a) (τ w b))
      B none (entry d y) 1) A none (entry c x) 1

def check (A B : List FPInst) (c d : Nat) (outs : List (Nat × Nat × Nat)) : Bool :=
  (A ++ B).all unmarked &&
    branch A B c d outs .poison .unknown &&
    branch A B c d outs (.known 0) (.known 0) &&
    branch A B c d outs (.known 1) (.known 1)

private theorem inputs {so sn : Regs} {c d : Nat} (h : Refines (so 1 c) (sn 1 d))
    {p : SVal → SVal → Bool} (a : p .poison .unknown = true) (b : p (.known 0) (.known 0) = true)
    (e : p (.known 1) (.known 1) = true) :
    ∃ x y, St [false] 1 (entry c x) so ∧ St [false] 1 (entry d y) sn ∧ p x y = true := by
  cases ho : so 1 c with
  | poison => exact ⟨.poison, .unknown, entry_ok ho, entry_ok True.intro, a⟩
  | val v =>
    rw [ho] at h
    cases hn : sn 1 d with
    | poison => rw [hn] at h; contradiction
    | val u =>
      rw [hn] at h
      change v = u at h
      subst u
      have bits : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
      rcases bits v with rfl | rfl
      · exact ⟨.known 0, .known 0, entry_ok ho, entry_ok hn, b⟩
      · exact ⟨.known 1, .known 1, entry_ok ho, entry_ok hn, e⟩

end FPSelect

theorem FPSim.selectFold {D D' : Rel} {F : List OldFact} {A B : List FPInst}
    (c d : Nat) (outs : List (Nat × Nat × Nat))
    (checked : FPSelect.check A B c d outs = true)
    (ok : fpRegionOK D A B [(1, c, d)] outs D' = true) :
    FPSim D F A B D' (keepFacts A F) := by
  refine .region (.of_coins fun env so sn hin ns => ?_) ok
  simp only [FPSelect.check, List.all_append, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨ma, mb⟩, poison⟩, zero⟩, one⟩ := checked
  obtain ⟨x, y, ho, hn, both⟩ := FPSelect.inputs (c := c) (d := d) (so := so) (sn := sn)
    (p := FPSelect.branch A B c d outs) (hin _ (.head _)) poison zero one
  unfold FPSelect.branch at both
  obtain ⟨to, _, _, ro, _, sto, right⟩ :=
    (symInsts_safe (env := env) (ns := []) (.inr ma) (.inl rfl) ho both).resolve_left (by simp)
  obtain ⟨tn, _, _, rn, _, stn, result⟩ :=
    (symInsts_safe (env := env) (ns := ns) (.inr mb) (.inl rfl) hn right).resolve_left (by simp)
  refine ⟨[], ?_⟩
  rw [fpRun_eq, ro]
  exact ⟨tn, (fpRun_eq ..).trans rn, fun o m =>
    FPSelect.outputRefines_ok (sto.holds _ _) (stn.holds _ _) (List.all_eq_true.1 result o m)⟩

/-! ## The end of a block -/

/-- The end of a run: undefined behavior, or a return with `(width, location, value)`. -/
inductive SEnd where
  | undef
  | done (tag : String) (seen : List (Nat × Nat × SVal))

/-- The parallel assignment of an edge. -/
def symPhis (σ : SRegs) (k : SRegs → Bool) : List Inst → SRegs → Bool
  | [], τ => k τ
  | i :: xs, τ => (symEval σ i.e).force fun v => symPhis σ k xs (τ.set i.w i.dst v)

theorem symPhis_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {k : SRegs → Bool} :
    ∀ {xs : List Inst} {τ : SRegs} {t : Regs}, St ρ next τ t → symPhis σ k xs τ = true →
      ∃ τ', St ρ next τ' (xs.foldl (fun t i => t.set i.w i.dst (i.e.eval s.env)) t) ∧ k τ' = true
  | [], τ, _, g, e => ⟨τ, g, e⟩
  | i :: xs, τ, t, g, e => by
    rw [symPhis, SVal.force_eq] at e
    exact symPhis_ok h (xs := xs) (g.set (d := i.dst) (.refl ρ) g.size (symEval_ok h i.e)) e

def symJump (stop : SEnd → Bool) (go : Nat → SRegs → Bool) (σ : SRegs) : Jump → Bool
  | .br t phis => symPhis σ (go t) phis σ
  | .brcond c t tp f fp => match σ 1 c with
    | .poison => stop .undef
    | .known b => if b % 2 = 1 then symPhis σ (go t) tp σ else symPhis σ (go f) fp σ
    | _ => false
  | .ret tag obs => stop (.done tag (obs.map fun (w, r) => (w, r, σ w r)))

/-- The observation has the described values. -/
def SeenHold (ρ : List Bool) : List (Nat × Nat × SVal) → List Seen → Prop
  | [], [] => True
  | x :: xs, y :: ys => (y.w = x.1 ∧ y.loc = x.2.1 ∧ x.2.2.Holds ρ y.value) ∧ SeenHold ρ xs ys
  | _, _ => False

theorem SeenHold.grow {ρ ρ' : List Bool} (g : Grows ρ ρ') : ∀ {xs : List (Nat × Nat × SVal)} {ys : List Seen},
    SeenHold ρ xs ys → SeenHold ρ' xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.grow g⟩, SeenHold.grow g h.2⟩

def SEnd.Holds (ρ : List Bool) : SEnd → Step Config Obs → Prop
  | .undef, r => r = .undef
  | .done tag xs, r => ∃ o, r = .done o ∧ o.tag = tag ∧ SeenHold ρ xs o.values

theorem symJump_ok {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs} (h : St ρ next σ s) {stop : SEnd → Bool}
    {go : Nat → SRegs → Bool} {j : Jump} (e : symJump stop go σ j = true) :
    (∃ x, stop x = true ∧ x.Holds ρ (j.exec s)) ∨ ∃ pc τ t, go pc τ = true ∧ j.exec s = .next ⟨pc, t⟩ ∧ St ρ next τ t := by
  cases j with
  | br t phis =>
    obtain ⟨τ, a, b⟩ := symPhis_ok h h e
    exact .inr ⟨t, τ, _, b, rfl, a⟩
  | ret tag obs =>
    refine .inl ⟨_, e, _, rfl, rfl, ?_⟩
    clear e
    show SeenHold ρ (obs.map _) (obs.map _)
    induction obs with
    | nil => trivial
    | cons x obs ih => exact ⟨⟨rfl, rfl, h.holds x.1 x.2⟩, ih⟩
  | brcond c t tp f fp =>
    have g := h.holds 1 c
    simp only [symJump] at e
    split at e
    · next q =>
      rw [q] at g
      have g : s 1 c = .poison := g
      exact .inl ⟨.undef, e, by simp [SEnd.Holds, Jump.exec, g]⟩
    · next b q =>
      rw [q] at g
      have g : s 1 c = .val (BitVec.ofNat 1 b) := g
      split at e
      · next o =>
        obtain ⟨τ, a, k⟩ := symPhis_ok h h e
        have one : BitVec.ofNat 1 b = 1 := by apply BitVec.eq_of_toNat_eq; simp [o]
        exact .inr ⟨t, τ, _, k, by simp only [Jump.exec, g, one, ite_true]; rfl, a⟩
      · next o =>
        obtain ⟨τ, a, k⟩ := symPhis_ok h h e
        have one : BitVec.ofNat 1 b ≠ 1 := by
          intro q
          have := congrArg BitVec.toNat q
          simp at this
          omega
        exact .inr ⟨f, τ, _, k, by simp only [Jump.exec, g, one, ite_false]; rfl, a⟩
    · cases e

/-! ## The new side: one execution -/

def symNew (p : FPProgram) (K : SEnd → Nat → Bool) : List (List Nat) → Nat → SRegs → Nat → Bool
  | [], _, _, _ => false
  | ns :: rest, pc, σ, next => match p.blocks[pc]? with
    | none => false
    | some b => symInsts (K .undef next) (fun σ' next' =>
        symJump (fun e => K e next') (fun pc' τ => symNew p K rest pc' τ next') σ' b.term) b.insts (some ns) σ next

/-- The behavior of the new side that the end of the run describes. -/
def SEnd.Behaves (ρ : List Bool) (p : ChoiceProgram) (c : Config) : SEnd → Prop
  | .undef => p.machine.behaviors c (.ub [])
  | .done tag xs => ∃ o, p.machine.behaviors c (.ret [] o) ∧ o.tag = tag ∧ SeenHold ρ xs o.values

theorem SEnd.behaves_step {ρ : List Bool} {p : ChoiceProgram} {c : Config} {e : SEnd} {r : Step Config Obs}
    (st : p.StepTo c r) (h : e.Holds ρ r) : e.Behaves ρ p c := by
  cases e with
  | undef => cases h; exact ⟨c, ⟨0, .refl _⟩, st, rfl⟩
  | done tag xs => obtain ⟨o, rfl, a⟩ := h; exact ⟨o, ⟨c, ⟨0, .refl _⟩, st, rfl⟩, a⟩

theorem SEnd.behaves_next {ρ : List Bool} {p : ChoiceProgram} {c d : Config} {e : SEnd}
    (st : p.StepTo c (.next d)) (h : e.Behaves ρ p d) : e.Behaves ρ p c := by
  cases e with
  | undef => exact NMachine.Undefined.of_reaches ⟨1, .cons st (.refl _)⟩ h
  | done tag xs => obtain ⟨o, a, b⟩ := h; exact ⟨o, NMachine.Returns.of_reaches ⟨1, .cons st (.refl _)⟩ a, b⟩

theorem FPProgram.at_get {p : FPProgram} {pc : Nat} {b : FPBlock} (e : p.blocks[pc]? = some b) (env : FPEnv) :
    (p.at env).blocks[pc]? = some (b.at env) := by
  show (p.blocks.map _)[pc]? = _
  rw [List.getElem?_map, e]; rfl

theorem symNew_ok {env : FPEnv} (idle : env.Idle) {p : FPProgram} {K : SEnd → Nat → Bool} : ∀ {coins : List (List Nat)} {pc : Nat}
    {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs}, St ρ next σ s → symNew p K coins pc σ next = true →
      ∃ e ρ', K e ρ'.length = true ∧ Grows ρ ρ' ∧ e.Behaves ρ' (p.at env) ⟨pc, s⟩
  | [], _, _, _, _, _, _, e => by cases e
  | ns :: rest, pc, ρ, next, σ, s, h, e => by
    simp only [symNew] at e
    split at e
    · cases e
    · next b eb =>
      have get := p.at_get eb env
      have run := runs_runWith (compileAll env b.insts) ns s
      rcases symInsts_ok idle (ns := ns) (.inr rfl) h e with ⟨x, u⟩ | ⟨t, ρ', σ', x, g, st, k⟩
      · refine ⟨.undef, ρ, h.size ▸ u, .refl ρ, SEnd.behaves_step (r := .undef) (.inr ⟨_, none, get, x ▸ run, rfl⟩) rfl⟩
      · have step : (p.at env).StepTo ⟨pc, s⟩ (b.term.exec t) := .inr ⟨_, some t, get, x ▸ run, rfl⟩
        rcases symJump_ok st k with ⟨end', ke, he⟩ | ⟨pc', τ, t', go, ex, st'⟩
        · exact ⟨end', ρ', ke, g, SEnd.behaves_step step he⟩
        · obtain ⟨end', ρ2, ke, g2, be⟩ := symNew_ok idle st' go
          rw [ex] at step
          exact ⟨end', ρ2, ke, g.trans g2, SEnd.behaves_next step be⟩

/-! ## The old side: all executions -/

def symOld (p : FPProgram) (K : SEnd → Bool) : Nat → Nat → SRegs → Nat → Bool
  | 0, _, _, _ => false
  | n+1, pc, σ, next => match p.blocks[pc]? with
    | none => false
    | some b => symInsts false (fun σ' next' => symJump (fun e => match e with | .undef => false | e => K e)
        (fun pc' τ => symOld p K n pc' τ next') σ' b.term) b.insts none σ next

theorem symOld_ok {env : FPEnv} (idle : env.Idle) {p : FPProgram} {K : SEnd → Bool} {P : Obs → Prop} {ρ0 : List Bool}
    (hK : ∀ ρ, Grows ρ0 ρ → ∀ tag xs o, K (.done tag xs) = true → o.tag = tag → SeenHold ρ xs o.values → P o) :
    ∀ {n pc : Nat} {ρ : List Bool} {next : Nat} {σ : SRegs} {s : Regs}, Grows ρ0 ρ → St ρ next σ s →
      symOld p K n pc σ next = true → (p.at env).AllDone P n ⟨pc, s⟩
  | 0, _, _, _, _, _, _, _, e => by cases e
  | n+1, pc, ρ, next, σ, s, g0, h, e => by
    simp only [symOld] at e
    split at e
    · cases e
    · next b eb =>
      have get := p.at_get eb env
      -- Each step has the described result.
      have step : ∀ r, (p.at env).StepTo ⟨pc, s⟩ r → (∃ o, r = .done o ∧ P o) ∨
          ∃ d, r = .next d ∧ (p.at env).AllDone P n d := by
        rintro r (⟨q, _⟩ | ⟨b', m, q, run, er⟩)
        · rw [get] at q; cases q
        · rw [get] at q; cases q
          obtain ⟨ns, en⟩ := runs_iff.1 run
          rcases symInsts_ok idle (ns := ns) (.inl rfl) h e with ⟨_, u⟩ | ⟨t, ρ', σ', x, g, st, k⟩
          · cases u
          · have em : m = some t := en.symm.trans x
            subst em
            have er : r = b.term.exec t := er
            rcases symJump_ok st k with ⟨end', ke, he⟩ | ⟨pc', τ, t', go, ex, st'⟩
            · cases end' with
              | undef => cases ke
              | done tag xs =>
                obtain ⟨o, eo, a, c⟩ := he
                exact .inl ⟨o, er.trans eo, hK ρ' (g0.trans g) tag xs o ke a c⟩
            · exact .inr ⟨_, er.trans ex, symOld_ok idle hK (g0.trans g) st' go⟩
      refine ⟨fun st => ?_, fun o st => ?_, fun d st => ?_⟩
      · rcases step _ st with ⟨_, q, _⟩ | ⟨_, q, _⟩ <;> cases q
      · rcases step _ st with ⟨_, q, a⟩ | ⟨_, q, _⟩ <;> cases q
        exact a
      · rcases step _ st with ⟨_, q, _⟩ | ⟨_, q, a⟩ <;> cases q
        exact a

/-! ## Clash -/

/-- Variables that must be true and variables that must be false, as bit sets. -/
abbrev LitNeeds := Nat × Nat

def LitNeeds.Sat (ρ : List Bool) (n : LitNeeds) : Prop := ∀ k,
  (n.1.testBit k = true → ρ[k]? = some true) ∧ (n.2.testBit k = true → ρ[k]? = some false)

def LitNeeds.add (n : LitNeeds) (k : Nat) (b : Bool) : LitNeeds :=
  if b then (n.1 ||| 1 <<< k, n.2) else (n.1, n.2 ||| 1 <<< k)

theorem testBit_add (a k i : Nat) : (a ||| 1 <<< k).testBit i = (a.testBit i || decide (i = k)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.2 eq_comm

theorem LitNeeds.Sat.add {ρ : List Bool} {n : LitNeeds} (h : n.Sat ρ) {k : Nat} {b : Bool} (e : ρ[k]? = some b) :
    (n.add k b).Sat ρ := by
  intro i
  cases b <;> simp only [LitNeeds.add, Bool.false_eq_true, ite_true, ite_false, testBit_add, Bool.or_eq_true,
    decide_eq_true_eq]
  · exact ⟨(h i).1, fun q => q.elim (h i).2 fun q => q ▸ e⟩
  · exact ⟨fun q => q.elim (h i).1 fun q => q ▸ e, (h i).2⟩

/-- The conditions for equal literals, if one of them is a constant. -/
def needEqual : List Nat → List Nat → LitNeeds → LitNeeds
  | x :: xs, y :: ys, n =>
    needEqual xs ys (if y < 2 then n.add (x / 2) ((y == 1) ^^ (x % 2 == 1))
      else if x < 2 then n.add (y / 2) ((x == 1) ^^ (y % 2 == 1)) else n)
  | _, _, n => n

theorem needEqual_ok {ρ : List Bool} (z : ρ[0]? = some false) : ∀ {xs ys : List Nat} {n : LitNeeds}, n.Sat ρ →
    (∀ (i x y : Nat), xs[i]? = some x → ys[i]? = some y → ∃ b, litVal ρ x = some b ∧ litVal ρ y = some b) →
      (needEqual xs ys n).Sat ρ
  | [], _, _, h, _ => by simpa only [needEqual] using h
  | _ :: _, [], _, h, _ => by simpa only [needEqual] using h
  | x :: xs, y :: ys, n, h, eq => by
    rw [needEqual]
    refine needEqual_ok z ?_ fun i a b ha hb => eq (i+1) a b (by simpa using ha) (by simpa using hb)
    obtain ⟨b, hx, hy⟩ := eq 0 x y (by simp) (by simp)
    have var : ∀ {l : Nat}, litVal ρ l = some b → ρ[l / 2]? = some (b ^^ (l % 2 == 1)) := by
      intro l h
      simp only [litVal, Option.map_eq_some_iff] at h
      obtain ⟨a, e, rfl⟩ := h
      rw [e]
      simp
    split
    · next lt => exact h.add (litVal_01 z hy lt ▸ var hx)
    · split
      · next lt => exact h.add (litVal_01 z hx lt ▸ var hy)
      · exact h

/-- The conditions under which the new values refine the old ones. `none`: they never do. -/
def seenNeeds : List (Nat × Nat × SVal) → List (Nat × Nat × SVal) → LitNeeds → Option LitNeeds
  | [], [], n => some n
  | (w, r, x) :: xs, (w', r', y) :: ys, n =>
    if w = w' ∧ place r = place r' then
      match x.lits w with
      | none => seenNeeds xs ys n
      | some ls => match y with
        | .poison => none
        | .unknown => seenNeeds xs ys n
        | y => match y.lits w with
          | none => seenNeeds xs ys n
          | some ms => seenNeeds xs ys (needEqual (ls.take w) (ms.take w) n)
    else none
  | _, _, _ => none

theorem seenNeeds_ok {ρ : List Bool} (z : ρ[0]? = some false) : ∀ {xs ys : List (Nat × Nat × SVal)} {as bs : List Seen}
    {n : LitNeeds}, n.Sat ρ → SeenHold ρ xs as → SeenHold ρ ys bs → SeenAll as bs → ∃ m, seenNeeds xs ys n = some m ∧ m.Sat ρ
  | [], [], [], [], n, h, _, _, _ => ⟨n, rfl, h⟩
  | [], _ :: _, [], [], _, _, _, g, _ => by cases g
  | [], _, [], _ :: _, _, _, _, _, r => by cases r
  | [], _, _ :: _, _, _, _, f, _, _ => by cases f
  | _ :: _, _, [], _, _, _, f, _, _ => by cases f
  | _ :: _, _, _ :: _, [], _, _, _, _, r => by cases r
  | _ :: _, [], _ :: _, _ :: _, _, _, _, g, _ => by cases g
  | (w, r, x) :: xs, (w', r', y) :: ys, ⟨wa, la, va⟩ :: as, ⟨wb, lb, vb⟩ :: bs, n, h, f, g, rel => by
    obtain ⟨⟨ew, el, hx⟩, f⟩ := f
    obtain ⟨⟨ew', el', hy⟩, g⟩ := g
    obtain ⟨⟨pl, ww, rf⟩, rel⟩ := rel
    dsimp only at ew el hx ew' el' hy pl ww rf
    subst ew; subst el; subst ew'; subst el'; subst ww
    dsimp only at rf
    have go := fun m (hm : LitNeeds.Sat ρ m) => seenNeeds_ok z hm f g rel
    simp only [seenNeeds, pl, and_self, ite_true]
    split
    · exact go n h
    · next ls e =>
      obtain ⟨b, eb, ob⟩ := SVal.lits_ok z hx e
      have ev : vb = .val b := by rw [eb] at rf; exact rf.eq_of_val
      cases y with
      | poison =>
        have hy : vb = .poison := hy
        rw [hy] at ev; cases ev
      | unknown => exact go n h
      | known m =>
        obtain ⟨b', eb', ob'⟩ := SVal.lits_ok z hy (ls := constBits wa m) rfl
        rw [ev] at eb'; cases eb'
        exact go _ (needEqual_ok z h (bits_equal ob ob'))
      | bits ms =>
        obtain ⟨b', eb', ob'⟩ := hy
        rw [ev] at eb'; cases eb'
        exact go _ (needEqual_ok z h (bits_equal ob ob'))
where
  bits_equal {ρ : List Bool} {w : Nat} {b : BitVec w} {ls ms : List Nat} (h : BitsOK ρ ls b) (g : BitsOK ρ ms b)
      (i x y : Nat) (hx : (ls.take w)[i]? = some x) (hy : (ms.take w)[i]? = some y) :
      ∃ c, litVal ρ x = some c ∧ litVal ρ y = some c := by
    have lt : i < w := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      rw [List.length_take] at this
      omega
    rw [List.getElem?_take_of_lt lt] at hx hy
    obtain ⟨l, a, u⟩ := h i lt
    obtain ⟨m, c, v⟩ := g i lt
    rw [hx] at a; rw [hy] at c
    cases a; cases c
    exact ⟨_, u, v⟩

/-- No values of the variables let the new end refine the old one. Variable 0 is false. -/
def SEnd.clash (old new : SEnd) : Bool :=
  match old, new with
  | .undef, _ => false
  | .done _ _, .undef => true
  | .done tag xs, .done tag' ys => tag != tag' || match seenNeeds xs ys (0, 1) with
    | none => true
    | some m => m.1 &&& m.2 != 0

theorem SEnd.clash_ok {ρ : List Bool} (z : ρ[0]? = some false) {tag tag' : String} {xs ys : List (Nat × Nat × SVal)}
    {o o' : Obs} (ho : o.tag = tag) (hx : SeenHold ρ xs o.values) (hn : o'.tag = tag') (hy : SeenHold ρ ys o'.values)
    (c : SEnd.clash (.done tag xs) (.done tag' ys) = true) : ¬ ObsRefines o o' := by
  rintro ⟨et, rel⟩
  have start : LitNeeds.Sat ρ (0, 1) := fun k => ⟨by simp, fun q => by
    have : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at q
    subst this; exact z⟩
  obtain ⟨m, e, sat⟩ := seenNeeds_ok z start hx hy rel
  simp only [SEnd.clash, ← ho, ← hn, et, bne_self_eq_false, Bool.false_or, e, bne_iff_ne, ne_eq] at c
  refine c (Nat.eq_of_testBit_eq fun k => ?_)
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases p : m.1.testBit k with
  | false => rfl
  | true =>
    cases q : m.2.testBit k with
    | false => rfl
    | true =>
      have a := (sat k).1 p
      rw [(sat k).2 q] at a
      cases a

/-! ## The test -/

/-- The entry state. A register that the list does not have is poison. -/
def symEntry (z : List (Nat × Nat × Nat)) : SRegs := fun w i =>
  match z.find? (fun x => x.1 == w && x.2.1 == i) with
  | some x => .known x.2.2
  | none => .poison

theorem symEntry_ok (z : List (Nat × Nat × Nat)) : St [false] 1 (symEntry z) (entryRegs z) := by
  refine ⟨rfl, rfl, fun w i => ?_⟩
  unfold symEntry entryRegs
  cases z.find? (fun x => x.1 == w && x.2.1 == i) <;> rfl

/-- The kernel test of a refutation. `coins` gives one execution of the new side, and the old side
    returns within `fuel` steps for each choice, with a result that does not allow the new one. -/
def FPProgram.refutes (old new : FPProgram) (z : List (Nat × Nat × Nat)) (fuel : Nat) (coins : List (List Nat)) : Bool :=
  symNew new (fun en next => symOld old (fun eo => eo.clash en) fuel 0 (symEntry z) next) coins 0 (symEntry z) 1

/-- **Soundness of refutation**, for each `FPEnv` in which a rewrite flag of one instruction alone permits nothing. -/
theorem FPProgram.refutedOn_of_refutes {old new : FPProgram} {z : List (Nat × Nat × Nat)} {fuel : Nat}
    {coins : List (List Nat)} {A : Regs → Prop} (legal : A (entryRegs z))
    (h : old.refutes new z fuel coins = true) : old.RefutedOn new A := by
  intro env idle
  have st := symEntry_ok z
  obtain ⟨en, ρ, src, g, be⟩ := symNew_ok idle st h
  have st' : St ρ ρ.length (symEntry z) (entryRegs z) :=
    ⟨rfl, g.get st.zero, fun w i => (st.holds w i).grow g⟩
  cases en with
  | undef =>
    refine ChoiceProgram.not_refinesOn_of_allDone (z := entryRegs z) (n := fuel) (t := .ub []) legal ?_ be
    exact symOld_ok idle (ρ0 := ρ) (fun _ _ _ _ _ _ _ _ al => al) (.refl ρ) st' src
  | done tag ys =>
    obtain ⟨o', bn, et, hy⟩ := be
    refine ChoiceProgram.not_refinesOn_of_allDone (z := entryRegs z) (n := fuel) (t := .ret [] o') legal ?_ bn
    refine symOld_ok idle (ρ0 := ρ) (fun ρ' g' tag' xs o c eo hx al => ?_) (.refl ρ) st' src
    have al : ([] : List Empty) = [] ∧ ObsRefines o o' := al
    exact SEnd.clash_ok (g'.get st'.zero) eo hx et (hy.grow g') c al.2

theorem FPProgram.refuted_of_refutes {old new : FPProgram} {z : List (Nat × Nat × Nat)} {fuel : Nat}
    {coins : List (List Nat)} (h : old.refutes new z fuel coins = true) : old.Refuted new :=
  FPProgram.refutedOn_of_refutes (A := fun _ => True) trivial h

end GMIR
