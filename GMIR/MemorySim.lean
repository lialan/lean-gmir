import GMIR.Rename
import GMIR.MemoryProgram
import GMIR.LoadFacts

/-!
Proof rules for programs with sequential memory (Phase 2.8, A3 and A4).

A proof relates both executions at each point by two relations: `Rel` for the registers, as in
`Simulation.lean`, and `MemRel` for the memory. `MemRel` says which bytes can differ and what is known about
the old memory. Each rule has a side condition that the kernel decides.

| Rule | Old | New | Use |
|---|---|---|---|
| `MemorySim.pure` | instructions without an access | the same kind | each rule of `ChoicesSim` |
| `MemorySim.load`, `store` | access | the same access | addresses can come from different registers |
| `MemorySim.oldLoad` | load | nothing | forwarding from a store, a repeated load, an unused load |
| `MemorySim.oldStore` | store | nothing | the bytes become different until a later store covers them |
| `MemorySim.newStore` | nothing | store | the store that the old side has already done |
| `MemorySim.newLoad` | nothing | load | the load that the old side has already done |
| `MemorySim.again`, `sums` | nothing | an operation | a value that an old register still has |

A byte that differs at a return must be in a store that the contract does not observe.
-/

namespace GMIR
open RegionCore

/-! ## Addresses -/

def num {w : Nat} : Value w → Nat
  | .poison => 0
  | .val v => v.toNat

/-- A range of bytes: a constant offset from the value of a register of the old side, or a constant address. -/
structure Span where
  store : Nat
  root : Option (Nat × Nat)
  off : Nat
  size : Nat
  deriving DecidableEq, Repr

def Span.at (l : Span) (s : Regs) : Nat :=
  match l.root with
  | none => l.off
  | some (w, r) => (num (s w r) + l.off) % 2 ^ w

def Span.Has (l : Span) (s : Regs) (st a : Nat) : Prop := st = l.store ∧ l.at s ≤ a ∧ a < l.at s + l.size

/-- The distance from the start of `l` to the start of `d`, around the address space. -/
def Span.gap (l d : Span) (w : Nat) : Nat := (d.off + (2 ^ w - l.off % 2 ^ w)) % 2 ^ w

/-- No byte is in both ranges, for each value of the root. -/
def Span.apart (l d : Span) : Bool :=
  l.store != d.store || (l.root == d.root &&
    match l.root with
    | none => decide (l.off + l.size ≤ d.off) || decide (d.off + d.size ≤ l.off)
    | some (w, _) => decide (l.size ≤ l.gap d w) && decide (l.gap d w + d.size ≤ 2 ^ w))

/-- Each byte of `d` is in `l`, if `l` does not wrap. -/
def Span.covers (l d : Span) : Bool :=
  l.store == d.store && l.root == d.root &&
    match l.root with
    | none => decide (l.off ≤ d.off) && decide (d.off + d.size ≤ l.off + l.size)
    | some (w, _) => decide (l.gap d w + d.size ≤ l.size)

theorem gap_at (v x y M : Nat) (h : 0 < M) :
    (v + y) % M = ((v + x) % M + (y + (M - x % M)) % M) % M := by
  have lt := Nat.mod_lt x h
  have e : v + x + (y + (M - x % M)) = v + y + M * (x / M + 1) := by
    have := Nat.div_add_mod x M
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [← Nat.add_mod, e, Nat.add_mul_mod_self_left]

theorem Span.apart_sound {l d : Span} (h : l.apart d = true) (s : Regs) {st a : Nat} (x : l.Has s st a)
    (y : d.Has s st a) : False := by
  obtain ⟨xs, xl, xu⟩ := x
  obtain ⟨ys, yl, yu⟩ := y
  simp only [Span.apart, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨r, h⟩
  · exact h (xs.symm.trans ys)
  · unfold Span.at at xl xu yl yu
    rw [← r] at yl yu
    cases e : l.root with
    | none =>
      simp only [e, Bool.or_eq_true, decide_eq_true_eq] at h xl xu yl yu
      omega
    | some p =>
      obtain ⟨w, q⟩ := p
      simp only [e, Bool.and_eq_true, decide_eq_true_eq] at h xl xu yl yu
      have pos : 0 < 2 ^ w := Nat.two_pow_pos w
      have g := gap_at (num (s w q)) l.off d.off (2 ^ w) pos
      have lt := Nat.mod_lt (num (s w q) + l.off) pos
      have lt' : l.gap d w < 2 ^ w := Nat.mod_lt _ pos
      change _ = (_ + l.gap d w) % 2 ^ w at g
      generalize (num (s w q) + l.off) % 2 ^ w = A at *
      generalize (num (s w q) + d.off) % 2 ^ w = B at *
      generalize l.gap d w = δ at *
      by_cases c : A + δ < 2 ^ w
      · rw [Nat.mod_eq_of_lt c] at g; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at g; omega

theorem Span.covers_sound {l d : Span} (h : l.covers d = true) (s : Regs)
    (fits : ∀ w r, l.root = some (w, r) → l.at s + l.size ≤ 2 ^ w) {st a : Nat} (y : d.Has s st a) : l.Has s st a := by
  obtain ⟨ys, yl, yu⟩ := y
  simp only [Span.covers, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨es, r⟩, h⟩ := h
  refine ⟨ys.trans es.symm, ?_⟩
  unfold Span.at at yl yu fits ⊢
  rw [← r] at yl yu
  cases e : l.root with
  | none =>
    simp only [e, Bool.and_eq_true, decide_eq_true_eq] at h yl yu ⊢
    omega
  | some p =>
    obtain ⟨w, q⟩ := p
    have f := fits w q e
    simp only [e, decide_eq_true_eq] at h yl yu f ⊢
    have pos : 0 < 2 ^ w := Nat.two_pow_pos w
    have g := gap_at (num (s w q)) l.off d.off (2 ^ w) pos
    change _ = (_ + l.gap d w) % 2 ^ w at g
    generalize (num (s w q) + l.off) % 2 ^ w = A at *
    generalize (num (s w q) + d.off) % 2 ^ w = B at *
    generalize l.gap d w = δ at *
    by_cases z : d.size = 0
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)] at g; omega

/-! ## What is known about the old registers -/

/-- The register `q` holds a constant, or the register `p` plus a constant. -/
structure RegFact where
  w : Nat
  q : Nat
  p : Option Nat
  k : Nat
  deriving DecidableEq, Repr

def plus {w : Nat} (x : Value w) (k : Nat) : Value w :=
  match x with
  | .poison => .poison
  | .val v => .val (v + BitVec.ofNat w k)

/-- The value of a root and an offset. -/
def rootValue (s : Regs) (w : Nat) (r : Option Nat × Nat) : Value w :=
  match r.1 with
  | none => constVal w r.2
  | some p => plus (s w p) r.2

def RegFact.Holds (f : RegFact) (s : Regs) : Prop := s f.w f.q = rootValue s f.w (f.p, f.k)

def RegFact.uses (f : RegFact) (x : Nat × Nat) : Bool := x == (f.w, f.q) || (f.p.map fun p => (f.w, p)) == some x

def resolve (fs : List RegFact) (w q : Nat) : Option Nat × Nat :=
  match fs.find? fun f => f.w == w && f.q == q with
  | some f => (f.p, f.k)
  | none => (some q, 0)

theorem plus_zero {w : Nat} (x : Value w) : plus x 0 = x := by cases x <;> simp [plus]

theorem resolve_spec {fs : List RegFact} {s : Regs} (h : ∀ f ∈ fs, f.Holds s) (w q : Nat) :
    s w q = rootValue s w (resolve fs w q) := by
  unfold resolve
  cases e : fs.find? fun f => f.w == w && f.q == q with
  | none => simp [rootValue, plus_zero]
  | some f =>
    have m := h f (List.mem_of_find?_eq_some e)
    have c := List.find?_some e
    simp only [Bool.and_eq_true, beq_iff_eq] at c
    obtain ⟨rfl, rfl⟩ := c
    exact m

theorem rootValue_plus (s : Regs) (w : Nat) (r : Option Nat × Nat) (k : Nat) :
    plus (rootValue s w r) k = rootValue s w (r.1, r.2 + k) := by
  obtain ⟨p, j⟩ := r
  cases p with
  | none => simp [rootValue, plus, constVal, BitVec.ofNat_add]
  | some p =>
    simp only [rootValue]
    cases s w p with
    | poison => rfl
    | val v => simp [plus, BitVec.ofNat_add, BitVec.add_assoc]

/-- The root and the offset that an instruction gives to its register. -/
def Inst.root (fs : List RegFact) (i : Inst) : Option (Option Nat × Nat) :=
  match i.e with
  | .lit x => some (none, x.toNat)
  | .input p => some (resolve fs i.w p)
  | .bin .add (.input p) (.lit x) => some ((resolve fs i.w p).1, (resolve fs i.w p).2 + x.toNat)
  | .bin .add (.input p) (.input c) =>
    match resolve fs i.w c with
    | (none, k) => some ((resolve fs i.w p).1, (resolve fs i.w p).2 + k)
    | _ => none
  | _ => none

theorem add_const {w : Nat} (x : Value w) (n : Nat) : Op.add.eval x (constVal w n) = plus x n := by
  cases x <;> rfl

theorem Inst.root_spec {fs : List RegFact} {i : Inst} {r : Option Nat × Nat} (h : i.root fs = some r) {s : Regs}
    (hf : ∀ f ∈ fs, f.Holds s) : i.e.eval s.env = rootValue s i.w r := by
  obtain ⟨w, d, e⟩ := i
  cases e with
  | lit x => cases h; simp [Expr.eval, rootValue, constVal]
  | input p => cases h; exact resolve_spec hf _ _
  | bin op a b =>
    cases op with
    | add =>
      cases a with
      | input p =>
        cases b with
        | lit x =>
          cases h
          show Op.add.eval (s w p) (.val x) = _
          have c : (Value.val x : Value w) = constVal w x.toNat := by simp [constVal]
          rw [c, add_const, resolve_spec hf w p, rootValue_plus]
        | input c =>
          have h' : (match resolve fs w c with
            | (none, k) => some ((resolve fs w p).1, (resolve fs w p).2 + k)
            | _ => none) = some r := h
          split at h'
          · rename_i k ek
            cases h'
            show Op.add.eval (s w p) (s w c) = _
            have v := resolve_spec hf w c
            rw [ek] at v
            rw [v, show rootValue s w (none, k) = constVal w k from rfl, add_const, resolve_spec hf w p, rootValue_plus]
          · cases h'
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

/-! ## The relation of the memories -/

/-- A load of the bytes `span` of the old memory gives the old register `v`. With `exact`, the bytes are the bytes of `v`. -/
structure Held where
  span : Span
  big : Bool
  w : Nat
  v : Nat
  exact : Bool
  deriving DecidableEq, Repr

deriving instance DecidableEq for Overflow, Count, Carry, Pred, SaturatingTrunc
instance : DecidableEq Op := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)
deriving instance DecidableEq for Expr, Pieces
deriving instance DecidableEq for Inst

/-- * `facts`: roots of old registers.
    * `defs`: old instructions whose operands and result did not change since they ran.
    * `held`: values that the old memory has.
    * `dirty`, `lost`: ranges and complete stores where the new memory can differ from the old one.
    * `done`: old accesses that ran and would run again.
    * `bits`: known bits of old registers (`LoadFacts.lean`). `MemoryLoad.lean` has the rules that use them. -/
structure MemRel where
  facts : List RegFact := []
  held : List Held := []
  dirty : List Span := []
  lost : List Nat := []
  done : List MemoryEffect := []
  defs : List Inst := []
  bits : List Row := []

/-- The register still has the value that the instruction gives. -/
def Inst.Stands (i : Inst) (s : Regs) : Prop := s i.w i.dst = i.e.eval s.env

/-- The instruction does not name the register. -/
def Inst.spares (i : Inst) (x : Nat × Nat) : Bool := i.def != x && i.e.monoOn fun w r => (w, r) != x

theorem Expr.eval_keep {w : Nat} (e : Expr w) {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : (e.monoOn fun w r => (w, r) != x) = true) : e.eval t.env = e.eval s.env := by
  refine GMIR.Refines.antisymm (Expr.eval_mono (fun w r n => ?_) e h) (Expr.eval_mono (fun w r n => ?_) e h)
  all_goals
    show GMIR.Refines (_ : Value w) _
    have k := keep w r (by simpa using n)
    simp only [Regs.env, k]
    exact .refl _

theorem Inst.Stands.keep {i : Inst} {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : i.spares x = true) (g : i.Stands s) : i.Stands t := by
  simp only [Inst.spares, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  unfold Inst.Stands
  rw [i.e.eval_keep keep h.2, keep _ _ h.1]
  exact g

def Held.Holds (h : Held) (s : Regs) (m : MemoryState) : Prop :=
  m.load h.span.store (h.span.at s) h.span.size h.big h.w = s h.w h.v ∧
    (h.exact = true → ∀ i, i < h.span.size →
      m.bytes h.span.store (h.span.at s + i) = byteOf (s h.w h.v) (slot h.big h.span.size i))

def MemoryEffect.Runs (e : MemoryEffect) (s : Regs) (m : MemoryState) : Prop :=
  ∃ a, e.cell s = some a ∧ m.allows e.level e.place.view a e.size = true

structure MemRel.Holds (J : MemRel) (so : Regs) (mo mn : MemoryState) : Prop where
  access : mn.access = mo.access
  facts : ∀ f ∈ J.facts, f.Holds so
  held : ∀ h ∈ J.held, h.Holds so mo
  bytes : ∀ st a, st ∉ J.lost → (∀ d ∈ J.dirty, ¬ d.Has so st a) → GMIR.Refines (mo.bytes st a) (mn.bytes st a)
  done : ∀ e ∈ J.done, e.Runs so mo
  defs : ∀ i ∈ J.defs, i.Stands so
  bits : ∀ r ∈ J.bits, r.Holds so

/-- `J` implies `J'`. -/
def MemRel.implies (J J' : MemRel) : Bool :=
  J'.facts.all (fun f => decide (f ∈ J.facts)) && J'.held.all (fun h => decide (h ∈ J.held)) &&
  J.dirty.all (fun d => decide (d ∈ J'.dirty) || decide (d.store ∈ J'.lost)) &&
  J.lost.all (fun l => decide (l ∈ J'.lost)) && J'.done.all (fun e => decide (e ∈ J.done)) &&
  J'.defs.all (fun i => decide (i ∈ J.defs)) && J'.bits.all (fun r => decide (r ∈ J.bits))

theorem MemRel.Holds.weaken {J J' : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn)
    (ok : J.implies J' = true) : J'.Holds so mo mn := by
  simp only [MemRel.implies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨f, l⟩, d⟩, t⟩, e⟩, i⟩, b⟩ := ok
  refine ⟨h.access, fun x m => h.facts x (f x m), fun x m => h.held x (l x m), fun st a no clean => ?_,
    fun x m => h.done x (e x m), fun x m => h.defs x (i x m), fun x m => h.bits x (b x m)⟩
  refine h.bytes st a (fun m => no (t st m)) fun x m has => ?_
  rcases d x m with g | g
  · exact clean x g has
  · exact no (has.1 ▸ g)

/-! A write to a register removes what mentions it. -/

def Span.uses (l : Span) (x : Nat × Nat) : Bool := l.root == some x

def Held.uses (h : Held) (x : Nat × Nat) : Bool := h.span.uses x || x == (h.w, h.v)

def MemoryEffect.reads (e : MemoryEffect) (x : Nat × Nat) : Bool :=
  x == (e.aw, e.addr) || match e.place with
    | .space _ => false
    | .frame _ b => x == (e.aw, b)

def MemRel.forget (J : MemRel) (x : Nat × Nat) : MemRel where
  facts := J.facts.filter fun f => !f.uses x
  held := J.held.filter fun h => !h.uses x
  dirty := J.dirty
  lost := J.lost
  done := J.done.filter fun e => !e.reads x
  defs := J.defs.filter fun i => i.spares x
  bits := J.bits.filter fun r => !r.uses x

/-- No range of different bytes needs the register. -/
def MemRel.free (J : MemRel) (x : Nat × Nat) : Bool := J.dirty.all fun d => !d.uses x

theorem Span.at_keep {l : Span} {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : l.uses x = false) : l.at t = l.at s := by
  unfold Span.at
  cases e : l.root with
  | none => rfl
  | some p =>
    obtain ⟨w, r⟩ := p
    have : (w, r) ≠ x := fun c => by simp [Span.uses, e, c] at h
    simp only [keep w r this]

theorem RegFact.keep {f : RegFact} {s t : Regs} {x : Nat × Nat} (keep : ∀ w r, (w, r) ≠ x → t w r = s w r)
    (h : f.uses x = false) (g : f.Holds s) : f.Holds t := by
  simp only [RegFact.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold RegFact.Holds rootValue at g ⊢
  rw [keep _ _ fun c => h.1 c.symm, g]
  cases e : f.p with
  | none => rfl
  | some p =>
    have : (f.w, p) ≠ x := fun c => h.2 (by simp [e, c])
    simp only [keep _ _ this]

theorem MemoryEffect.cell_keep {e : MemoryEffect} {s t : Regs} {x : Nat × Nat}
    (keep : ∀ w r, (w, r) ≠ x → t w r = s w r) (h : e.reads x = false) : e.cell t = e.cell s := by
  simp only [MemoryEffect.reads, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold MemoryEffect.cell
  rw [keep _ _ fun c => h.1 c.symm]
  cases p : e.place with
  | space n => rfl
  | frame k b =>
    have g := h.2
    simp only [p, beq_eq_false_iff_ne, ne_eq] at g
    simp only [keep _ _ fun c => g c.symm]

theorem MemRel.Holds.forget {J : MemRel} {s t : Regs} {mo mn : MemoryState} {x : Nat × Nat} (h : J.Holds s mo mn)
    (keep : ∀ w r, (w, r) ≠ x → t w r = s w r) (free : J.free x = true) : (J.forget x).Holds t mo mn := by
  simp only [MemRel.free, List.all_eq_true, Bool.not_eq_true'] at free
  refine ⟨h.access, ?_, ?_, ?_, ?_, fun i m => ?_, fun r m => ?_⟩
  · intro f m
    simp only [MemRel.forget, List.mem_filter, Bool.not_eq_true'] at m
    exact f.keep keep m.2 (h.facts f m.1)
  · intro l m
    simp only [MemRel.forget, List.mem_filter, Bool.not_eq_true', Held.uses, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq] at m
    obtain ⟨m, a, b⟩ := m
    have v := keep l.w l.v fun c => b c.symm
    unfold Held.Holds
    rw [Span.at_keep keep a, v]
    exact h.held l m
  · intro st a no clean
    refine h.bytes st a no fun d m has => clean d m ?_
    unfold Span.Has at has ⊢
    rw [Span.at_keep keep (free d m)]
    exact has
  · intro e m
    simp only [MemRel.forget, List.mem_filter, Bool.not_eq_true'] at m
    unfold MemoryEffect.Runs
    rw [MemoryEffect.cell_keep keep m.2]
    exact h.done e m.1
  · simp only [MemRel.forget, List.mem_filter] at m
    exact (h.defs i m.1).keep keep m.2
  · simp only [MemRel.forget, List.mem_filter, Bool.not_eq_true'] at m
    exact Row.keep keep m.2 (h.bits r m.1)

/-- The relation after one instruction without an access. -/
def MemRel.after (J : MemRel) (i : ChoiceInst) : MemRel :=
  let J' := J.forget i.def
  let bits := (match i.fact fun w q => some (rowFact J.bits w q) with
    | some f => if f.root = some i.def then [] else [⟨i.def.1, i.def.2, f⟩]
    | none => []) ++ J'.bits
  match i with
  | .det i =>
    { J' with
      facts := (match i.root J.facts with
        | some (p, k) => if p = some i.dst then [] else [⟨i.w, i.dst, p, k⟩]
        | none => []) ++ J'.facts
      defs := (if i.e.monoOn fun w r => (w, r) != i.def then [i] else []) ++ J'.defs
      bits := bits }
  | _ => { J' with bits := bits }

def MemRel.afterAll : List ChoiceInst → MemRel → MemRel
  | [], J => J
  | i :: is, J => MemRel.afterAll is (J.after i)

def MemRel.freeAll (J : MemRel) (A : List ChoiceInst) : Bool := A.all fun i => J.free i.def

theorem MemRel.after_dirty (J : MemRel) (i : ChoiceInst) : (J.after i).dirty = J.dirty := by
  unfold MemRel.after
  cases i <;> rfl

theorem MemRel.Holds.after {J : MemRel} {s t : Regs} {mo mn : MemoryState} {i : ChoiceInst} {n : Nat}
    (h : J.Holds s mo mn) (e : i.run s n = some t) (free : J.free i.def = true) : (J.after i).Holds t mo mn := by
  have base := h.forget (fun w r no => ChoiceInst.run_keep e no) free
  have bits : ∀ r ∈ (match i.fact fun w q => some (rowFact J.bits w q) with
      | some f => if f.root = some i.def then [] else [(⟨i.def.1, i.def.2, f⟩ : Row)]
      | none => []) ++ (J.forget i.def).bits, r.Holds t := by
    intro r m
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i f ef
        split at m
        · cases m
        · rename_i other
          simp only [List.mem_singleton] at m
          subst m
          have g := i.fact_sound (s := s) (fun w q f h => by cases h; exact rowFact_spec h.bits w q) ef e
          exact g.keep (fun w r no => ChoiceInst.run_keep e no) other
      · cases m
    · exact base.bits r m
  cases i with
  | det i =>
    have v : t i.w i.dst = i.e.eval s.env := by
      simp only [ChoiceInst.run, Inst.exec] at e
      split at e
      · cases e
      · cases e; exact Regs.set_same _ _ _ _
    have keep : ∀ w r, (w, r) ≠ i.def → t w r = s w r := fun w r no => ChoiceInst.run_keep e no
    refine ⟨base.access, fun f m => ?_, base.held, base.bytes, base.done, fun j m => ?_, bits⟩
    · rcases List.mem_append.1 m with m | m
      · split at m
        · rename_i p k er
          split at m
          · cases m
          · rename_i other
            simp only [List.mem_singleton] at m
            subst m
            unfold RegFact.Holds
            dsimp only
            rw [v, Inst.root_spec er h.facts]
            unfold rootValue
            cases p with
            | none => rfl
            | some p =>
              dsimp only
              rw [keep _ _ fun c => other (by rw [(Prod.mk.inj c).2])]
        · cases m
      · exact base.facts f m
    · rcases List.mem_append.1 m with m | m
      · split at m
        · rename_i own
          simp only [List.mem_singleton] at m
          subst m
          unfold Inst.Stands
          rw [v, j.e.eval_keep keep own]
        · cases m
      · exact base.defs j m
  | pick | freeze | anyext | use => exact ⟨base.access, base.facts, base.held, base.bytes, base.done, base.defs, bits⟩

theorem MemRel.Holds.afterAll {A : List ChoiceInst} : ∀ {J : MemRel} {s t : Regs} {mo mn : MemoryState},
    J.Holds s mo mn → GMIR.Runs A s (some t) → J.freeAll A = true → (MemRel.afterAll A J).Holds t mo mn := by
  induction A with
  | nil => intro J s t mo mn h r _; cases r; exact h
  | cons i A ih =>
    intro J s t mo mn h r free
    simp only [MemRel.freeAll, List.all_cons, Bool.and_eq_true] at free
    cases r with
    | cons e rest =>
      refine ih (h.after e free.1) rest ?_
      simp only [MemRel.freeAll, MemRel.free, MemRel.after_dirty]
      exact free.2

/-! ## Rules for instruction lists -/

/-- For each result of the new list, the old list has a result that allows it, with related registers and memories. -/
def MemorySim (D : Rel) (J : MemRel) (A B : List MemoryInst) (D' : Rel) (J' : MemRel) : Prop :=
  ∀ so sn mo mn, D.Holds so sn → J.Holds so mo mn → ∀ r, MemoryRuns B ⟨sn, mn⟩ r →
    MemoryRuns A ⟨so, mo⟩ none ∨ ∃ x y : World, MemoryRuns A ⟨so, mo⟩ (some x) ∧ r = some y ∧
      D'.Holds x.regs y.regs ∧ J'.Holds x.regs x.mem y.mem

theorem MemoryRuns.append_split {A B : List MemoryInst} {x : World} {r : Option World} (h : MemoryRuns (A ++ B) x r) :
    (MemoryRuns A x none ∧ r = none) ∨ ∃ y, MemoryRuns A x (some y) ∧ MemoryRuns B y r := by
  induction A generalizing x with
  | nil => exact .inr ⟨x, .nil x, h⟩
  | cons i A ih =>
    have h' : MemoryRuns (i :: (A ++ B)) x r := h
    cases h' with
    | trap e => exact .inl ⟨.trap e, rfl⟩
    | cons e rest =>
      rcases ih rest with ⟨a, z⟩ | ⟨t, a, b⟩
      · exact .inl ⟨.cons e a, z⟩
      · exact .inr ⟨t, .cons e a, b⟩

theorem MemoryRuns.append {A B : List MemoryInst} {x y : World} {r : Option World} (h : MemoryRuns A x (some y))
    (g : MemoryRuns B y r) : MemoryRuns (A ++ B) x r := by
  induction A generalizing x with
  | nil => cases h; exact g
  | cons i A ih =>
    show MemoryRuns (i :: (A ++ B)) x r
    cases h with
    | cons e rest => exact .cons e (ih rest)

theorem MemoryRuns.append_none {A : List MemoryInst} (B : List MemoryInst) {x : World} (h : MemoryRuns A x none) :
    MemoryRuns (A ++ B) x none := by
  induction A generalizing x with
  | nil => cases h
  | cons i A ih =>
    show MemoryRuns (i :: (A ++ B)) x none
    cases h with
    | trap e => exact .trap e
    | cons e rest => exact .cons e (ih rest)

theorem MemoryRuns.single {i : MemoryInst} {x : World} {r : Option World} (h : MemoryRuns [i] x r) :
    ∃ n, i.run x n = r := by
  cases h with
  | trap e => exact ⟨_, e⟩
  | cons e rest => cases rest; exact ⟨_, e⟩

theorem MemoryRuns.one {i : MemoryInst} {x y : World} {n : Nat} (e : i.run x n = some y) : MemoryRuns [i] x (some y) :=
  .cons e (.nil y)

theorem memoryRuns_pure {A : List ChoiceInst} {x : World} {r : Option World} :
    MemoryRuns (A.map .pure) x r ↔ ∃ m, GMIR.Runs A x.regs m ∧ r = m.map fun s => ⟨s, x.mem⟩ := by
  constructor
  · intro h
    induction A generalizing x with
    | nil => cases h; exact ⟨_, .nil _, rfl⟩
    | cons i A ih =>
      have h' : MemoryRuns (.pure i :: A.map .pure) x r := h
      cases h' with
      | @trap _ _ _ n e =>
        have e : (i.run x.regs n).map _ = none := e
        exact ⟨none, .trap (Option.map_eq_none_iff.1 e), rfl⟩
      | @cons _ _ _ y n _ e rest =>
        have e : (i.run x.regs n).map _ = some y := e
        obtain ⟨s, es, ey⟩ := Option.map_eq_some_iff.1 e
        subst ey
        obtain ⟨m, a, b⟩ := ih rest
        exact ⟨m, .cons es a, b⟩
  · rintro ⟨m, h, rfl⟩
    obtain ⟨s, mem⟩ := x
    dsimp only at h ⊢
    induction h with
    | nil s => exact .nil _
    | @trap i rest s n e =>
      show MemoryRuns (.pure i :: rest.map .pure) _ none
      exact .trap (n := n) (by simp [MemoryInst.run, e])
    | @cons i rest s t n r e _ ih =>
      show MemoryRuns (.pure i :: rest.map .pure) _ _
      exact .cons (n := n) (y := ⟨t, mem⟩) (by simp [MemoryInst.run, e]) ih

theorem MemorySim.nil (D : Rel) (J : MemRel) : MemorySim D J [] [] D J := by
  intro so sn mo mn h j r run
  cases run
  exact .inr ⟨_, _, .nil _, rfl, h, j⟩

theorem MemorySim.append {D D₁ D₂ : Rel} {J J₁ J₂ : MemRel} {A B A' B' : List MemoryInst}
    (h : MemorySim D J A B D₁ J₁) (g : MemorySim D₁ J₁ A' B' D₂ J₂) : MemorySim D J (A ++ A') (B ++ B') D₂ J₂ := by
  intro so sn mo mn hd hj r run
  rcases run.append_split with ⟨b, _⟩ | ⟨y, b, b'⟩
  · rcases h so sn mo mn hd hj none b with u | ⟨_, _, _, e, _⟩
    · exact .inl (u.append_none A')
    · cases e
  · rcases h so sn mo mn hd hj (some y) b with u | ⟨x, y', a, e, d, j⟩
    · exact .inl (u.append_none A')
    · cases e
      rcases g x.regs y.regs x.mem y.mem d j r b' with u | ⟨x', y', a', e', d', j'⟩
      · exact .inl (a.append u)
      · exact .inr ⟨x', y', a.append a', e', d', j'⟩

/-- Instructions without an access. The memory stays, and the facts follow the old instructions. -/
theorem MemorySim.pure {D D' : Rel} {J J' : MemRel} {A B : List ChoiceInst} (h : ChoicesSim D A B D')
    (ok : (J.freeAll A && (MemRel.afterAll A J).implies J') = true) :
    MemorySim D J (A.map .pure) (B.map .pure) D' J' := by
  simp only [Bool.and_eq_true] at ok
  intro so sn mo mn hd hj r run
  obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 run
  rcases h so sn hd m rb with u | ⟨to, tn, a, e, ht⟩
  · exact .inl (memoryRuns_pure.2 ⟨none, u, rfl⟩)
  · subst e
    exact .inr ⟨⟨to, mo⟩, ⟨tn, mn⟩, memoryRuns_pure.2 ⟨some to, a, rfl⟩, rfl, ht, (hj.afterAll a ok.1).weaken ok.2⟩

/-- The instruction `t` with the operand `i` in the register `l[i]` and the result in `d`. -/
def Inst.fill (t : Inst) (l : List Nat) (d : Nat) : Inst := ⟨t.w, d, t.e.subst fun _ r => .input (l.getD r 0)⟩

theorem Inst.fill_exec (t : Inst) (l : List Nat) (d : Nat) (s : Regs) : execInsts [t.fill l d] s =
    if t.e.traps (s.pull fun r => l.getD r 0).env then none
    else some (s.set t.w d (t.e.eval (s.pull fun r => l.getD r 0).env)) := by
  have h : (t.fill l d).exec s = if t.e.traps (s.pull fun r => l.getD r 0).env then none
      else some (s.set t.w d (t.e.eval (s.pull fun r => l.getD r 0).env)) := by
    unfold Inst.exec Inst.fill
    rw [Expr.traps_rename (fun r => l.getD r 0), Expr.eval_rename (fun r => l.getD r 0)]
  unfold execInsts
  rw [h]
  split <;> simp_all [execInsts]

/-- **Congruence.** Both sides run the same operation on related operands. One new register can stand for two old
    registers, for example after a load became the copy of an earlier load. -/
theorem InstsSim.congr {D D' : Rel} {a b : Inst} (t : Inst) (l m : List Nat)
    (ok : (decide (a = t.fill l a.dst) && decide (b = t.fill m b.dst) &&
      t.e.monoOn (fun w i => D.related w (l.getD i 0) (m.getD i 0)) &&
      frameOK D [a.def] [b.def] [(t.w, a.dst, b.dst)] [] [] D') = true) : InstsSim D [a] [b] D' := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ea, eb⟩, mono⟩, fo⟩ := ok
  generalize a.dst = da at ea fo
  generalize b.dst = db at eb fo
  subst ea eb
  intro so sn hd to run
  have env : EnvRefines (fun w i => D.related w (l.getD i 0) (m.getD i 0))
      (so.pull fun r => l.getD r 0).env (sn.pull fun r => m.getD r 0).env := fun w i r => hd.related r
  rw [Inst.fill_exec] at run
  by_cases trap : t.e.traps (so.pull fun r => l.getD r 0).env = true
  · rw [if_pos trap] at run; cases run
  · have safe := Expr.traps_mono env t.e mono (Bool.eq_false_iff.2 trap)
    rw [if_neg trap] at run
    cases run
    refine ⟨sn.set t.w db (t.e.eval (sn.pull fun r => m.getD r 0).env), ?_, ?_⟩
    · rw [Inst.fill_exec, if_neg (by rw [safe]; exact Bool.false_ne_true)]
    · refine hd.frame fo ?_ ?_ ?_ (by simp) (by simp)
      · exact fun w i no => Regs.set_other _ _ _ _ _ _ fun h => no (by simp [Inst.def, Inst.fill, h])
      · exact fun w i no => Regs.set_other _ _ _ _ _ _ fun h => no (by simp [Inst.def, Inst.fill, h])
      · intro w p q mem
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl, rfl⟩ := mem
        rw [Regs.set_same, Regs.set_same]
        exact Expr.eval_mono env t.e mono

/-! ## Rules for accesses -/

/-- Where an old access is, as a range. `none` for a frame object with an unknown offset. -/
def MemoryEffect.locate (fs : List RegFact) (e : MemoryEffect) : Option Span :=
  let r := resolve fs e.aw e.addr
  match e.place with
  | .space n => some ⟨(Place.space n).store, r.1.map fun p => (e.aw, p),
      match r.1 with
      | none => r.2 % 2 ^ e.aw
      | some _ => r.2, e.size⟩
  | .frame k b =>
    let o := resolve fs e.aw b
    if r.1 = o.1 then some ⟨16 + k, none, (r.2 + (2 ^ e.aw - o.2 % 2 ^ e.aw)) % 2 ^ e.aw, e.size⟩ else none

theorem plus_num {w : Nat} {x : Value w} {k : Nat} {v : BitVec w} (h : plus x k = .val v) :
    v.toNat = (num x + k) % 2 ^ w := by
  cases x with
  | poison => cases h
  | val a =>
    simp only [plus, Value.val.injEq] at h
    subst h
    simp [num, BitVec.toNat_add]

theorem MemoryEffect.cell_some {e : MemoryEffect} {s : Regs} {a : Nat} (h : e.cell s = some a) :
    ∃ v : BitVec e.aw, s e.aw e.addr = .val v ∧ v.toNat % e.align = 0 ∧ v.toNat + e.size ≤ 2 ^ e.aw ∧
      match e.place with
      | .space _ => a = v.toNat
      | .frame _ b => ∃ c : BitVec e.aw, s e.aw b = .val c ∧ a = (v - c).toNat := by
  unfold MemoryEffect.cell at h
  cases x : s e.aw e.addr with
  | poison => rw [x] at h; cases h
  | val v =>
    rw [x] at h
    dsimp only at h
    split at h
    · rename_i c
      refine ⟨v, rfl, c.1, c.2, ?_⟩
      cases p : e.place with
      | space n => rw [p] at h; cases h; rfl
      | frame k b =>
        rw [p] at h
        dsimp only at h ⊢
        cases y : s e.aw b with
        | poison => rw [y] at h; cases h
        | val c => rw [y] at h; cases h; exact ⟨c, rfl, rfl⟩
    · cases h

theorem sub_roots {w : Nat} (s : Regs) (p : Option Nat) (j k : Nat) {v c : BitVec w}
    (hv : rootValue s w (p, j) = .val v) (hc : rootValue s w (p, k) = .val c) :
    (v - c).toNat = (j + (2 ^ w - k % 2 ^ w)) % 2 ^ w := by
  have e : v - c = BitVec.ofNat w j - BitVec.ofNat w k := by
    cases p with
    | none =>
      simp only [rootValue, constVal, Value.val.injEq] at hv hc
      rw [← hv, ← hc]
    | some p =>
      simp only [rootValue] at hv hc
      cases x : s w p with
      | poison => rw [x] at hv; cases hv
      | val a =>
        rw [x] at hv hc
        simp only [plus, Value.val.injEq] at hv hc
        rw [← hv, ← hc]
        rw [BitVec.sub_eq_iff_eq_add]
        rw [BitVec.add_comm a (BitVec.ofNat w k), ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_comm]
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem MemoryEffect.locate_spec {fs : List RegFact} {e : MemoryEffect} {l : Span} (h : e.locate fs = some l) {s : Regs}
    (hf : ∀ f ∈ fs, f.Holds s) {a : Nat} (c : e.cell s = some a) :
    l.store = e.place.store ∧ l.size = e.size ∧ l.at s = a ∧ ∀ w r, l.root = some (w, r) → l.at s + l.size ≤ 2 ^ w := by
  obtain ⟨v, ev, _, fits, at'⟩ := e.cell_some c
  have rv := resolve_spec hf e.aw e.addr
  rw [ev] at rv
  unfold MemoryEffect.locate at h
  cases p : e.place with
  | space n =>
    simp only [p, Option.some.injEq] at h at'
    subst h at'
    cases er : resolve fs e.aw e.addr with
    | mk q k =>
      rw [er] at rv
      cases q with
      | none =>
        simp only [rootValue, constVal, Value.val.injEq] at rv
        refine ⟨rfl, rfl, ?_, fun w r c => by simp at c⟩
        simp only [Span.at, Option.map_none]
        rw [rv, BitVec.toNat_ofNat]
      | some q =>
        have nv := plus_num (show plus (s e.aw q) k = .val v from rv.symm)
        have at'' : (Span.mk (Place.space n).store (some (e.aw, q)) k e.size).at s = v.toNat := nv.symm
        refine ⟨rfl, rfl, at'', fun w r c => ?_⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at c
        rw [← c.1]
        show (Span.mk (Place.space n).store (some (e.aw, q)) k e.size).at s + e.size ≤ _
        rw [at'']
        exact fits
  | frame k b =>
    simp only [p] at h at'
    obtain ⟨c, ec, rfl⟩ := at'
    have rb := resolve_spec hf e.aw b
    rw [ec] at rb
    split at h
    · rename_i same
      cases h
      refine ⟨rfl, rfl, ?_, fun w r c => by cases c⟩
      show _ % _ = _
      refine (sub_roots s (resolve fs e.aw b).1 _ _ ?_ rb.symm).symm
      rw [← same]
      exact rv.symm
    · cases h

/-- The bytes of the access are the same on both sides. -/
def MemRel.clean (J : MemRel) (st : Nat) (l : Option Span) : Bool :=
  !decide (st ∈ J.lost) && J.dirty.all fun d => d.store != st || match l with
    | none => false
    | some l => l.apart d

theorem MemRel.Holds.clean {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {e : MemoryEffect}
    {a : Nat} (c : e.cell so = some a) (ok : J.clean e.place.store (e.locate J.facts) = true) {i : Nat} (hi : i < e.size) :
    GMIR.Refines (mo.bytes e.place.store (a + i)) (mn.bytes e.place.store (a + i)) := by
  simp only [MemRel.clean, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  refine h.bytes _ _ ok.1 fun d m has => ?_
  rcases ok.2 d m with g | g
  · exact g has.1.symm
  · cases el : e.locate J.facts with
    | none => rw [el] at g; cases g
    | some l =>
      rw [el] at g
      obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el h.facts c
      exact l.apart_sound g so ⟨s1.symm, by omega, by omega⟩ has

/-- The new access has the address of the old one. The new alignment is not a stronger demand. -/
def twin (D : Rel) (eo en : MemoryEffect) : Bool :=
  eo.aw == en.aw && eo.size == en.size && eo.big == en.big && eo.w == en.w && D.related eo.aw eo.addr en.addr &&
  eo.align % en.align == 0 &&
  match eo.place, en.place with
  | .space n, .space m => n == m
  | .frame k b, .frame j c => k == j && D.related eo.aw b c
  | _, _ => false

theorem twin_cell {D : Rel} {eo en : MemoryEffect} (t : twin D eo en = true) {so sn : Regs} (hd : D.Holds so sn) {a : Nat}
    (c : eo.cell so = some a) : en.cell sn = some a ∧ en.place.store = eo.place.store ∧ en.place.view = eo.place.view ∧
      eo.size = en.size ∧ eo.big = en.big ∧ eo.w = en.w := by
  obtain ⟨v, ev, al, fits, at'⟩ := eo.cell_some c
  obtain ⟨ko, po, awo, addo, so', alo, wo, ro, bo, lo, xo, oo, go, uo, co, io⟩ := eo
  obtain ⟨kn, pn, awn, addn, sn', aln, wn, rn, bn, ln, xn, on, gn, un, cn, inn⟩ := en
  simp only [twin, Bool.and_eq_true, beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ra⟩, ral⟩, rp⟩ := t
  dsimp only at ev al fits at' ra ral rp ⊢
  have nv := hd.related ra
  rw [ev] at nv
  have nv := nv.eq_of_val
  have al' : v.toNat % aln = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ral) (Nat.dvd_of_mod_eq_zero al))
  cases po with
  | space n =>
    cases pn with
    | frame => simp at rp
    | space m =>
      simp only [beq_iff_eq] at rp
      subst rp
      simp only at at'
      subst at'
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [MemoryEffect.cell, nv, al', fits, and_self, ite_true]
  | frame k b =>
    cases pn with
    | space => simp at rp
    | frame j c' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at rp
      obtain ⟨rfl, rb⟩ := rp
      obtain ⟨c, ec, rfl⟩ := at'
      have nb := hd.related rb
      rw [ec] at nb
      have nb := nb.eq_of_val
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
      simp only [MemoryEffect.cell, nv, nb, al', fits, and_self, ite_true]

theorem allows_access {m m' : MemoryState} (h : m'.access = m.access) (l v a n : Nat) :
    m'.allows l v a n = m.allows l v a n := by
  unfold MemoryState.allows; rw [h]

theorem allows_less {m : MemoryState} {l l' v a n : Nat} (le : l' ≤ l) (h : m.allows l v a n = true) :
    m.allows l' v a n = true := by
  simp only [MemoryState.allows, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun i hi => Nat.le_trans le (h i hi)

/-- After a load of the old side: its register has the value of the bytes. -/
def MemRel.loaded (J : MemRel) (e : MemoryEffect) : MemRel :=
  let J' := J.forget (e.w, e.reg)
  { J' with
    held := (match e.locate J.facts with
      | some l => if l.uses (e.w, e.reg) then [] else [⟨l, e.big, e.w, e.reg, false⟩]
      | none => []) ++ J'.held
    done := (if e.reads (e.w, e.reg) then [] else [e]) ++ J'.done
    -- A repeated load has the bits of the value that the memory still holds.
    bits := (match J.held.find? fun h => some h.span == e.locate J.facts && h.big == e.big && h.w == e.w with
      | some h => if (rowFact J.bits e.w h.v).root = some (e.w, e.reg) then [] else [⟨e.w, e.reg, rowFact J.bits e.w h.v⟩]
      | none => []) ++ J'.bits }

theorem MemRel.Holds.loaded {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {e : MemoryEffect}
    {a : Nat} (c : e.cell so = some a) (perm : mo.allows e.level e.place.view a e.size = true)
    (free : J.free (e.w, e.reg) = true) :
    (J.loaded e).Holds (so.set e.w e.reg (mo.load e.place.store a e.size e.big e.w)) mo mn := by
  have keep : ∀ w r, (w, r) ≠ (e.w, e.reg) →
      (so.set e.w e.reg (mo.load e.place.store a e.size e.big e.w)) w r = so w r :=
    fun w r no => Regs.set_other _ _ _ _ _ _ fun ⟨x, y⟩ => no (by rw [x, y])
  have base := h.forget keep free
  refine ⟨base.access, base.facts, ?_, base.bytes, ?_, base.defs, ?_⟩
  · intro l m
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i l' el
        split at m
        · cases m
        · rename_i no
          simp only [List.mem_singleton] at m
          subst m
          obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el h.facts c
          refine ⟨?_, fun x => by cases x⟩
          simp only [Span.at_keep keep (by simpa using no), s1, s2, s3, Regs.set_same]
      · cases m
    · exact base.held l m
  · intro x m
    rcases List.mem_append.1 m with m | m
    · split at m
      · cases m
      · rename_i no
        simp only [List.mem_singleton] at m
        subst m
        refine ⟨a, ?_, perm⟩
        rw [MemoryEffect.cell_keep keep (by simpa using no)]
        exact c
    · exact base.done x m
  · intro x m
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i k ek
        split at m
        · cases m
        · rename_i other
          simp only [List.mem_singleton] at m
          subst m
          have same := List.find?_some ek
          have g := (h.held k (List.mem_of_find?_eq_some ek)).1
          obtain ⟨ks, kb, kw, kv, kx⟩ := k
          simp only [Bool.and_eq_true, beq_iff_eq] at same g other ⊢
          obtain ⟨⟨e1, rfl⟩, rfl⟩ := same
          obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec e1.symm h.facts c
          rw [s1, s2, s3] at g
          have f := rowFact_spec h.bits e.w kv
          rw [← g] at f
          show Fact.Of _ _ _
          simp only [Regs.set_same]
          exact f.keep keep other
      · cases m
    · exact base.bits x m

/-- **Both sides load** from one address where the memories agree. -/
theorem MemorySim.load {D D' : Rel} {J J' : MemRel} {eo en : MemoryEffect}
    (ok : (eo.kind == .load && en.kind == .load && twin D eo en && J.clean eo.place.store (eo.locate J.facts) &&
      J.free (eo.w, eo.reg) && frameOK D [(eo.w, eo.reg)] [(en.w, en.reg)] [(eo.w, eo.reg, en.reg)] [] [] D' &&
      (J.loaded eo).implies J') = true) : MemorySim D J [.access eo] [.access en] D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ko, kn⟩, t⟩, cl⟩, fr⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨n, e⟩ := run.single
  have e : en.run ⟨sn, mn⟩ = r := e
  cases eo' : eo.run ⟨so, mo⟩ with
  | none => exact .inl (.trap (n := 0) eo')
  | some x =>
    obtain ⟨a, c, perm, xm, xr⟩ := MemoryEffect.run_load ko eo'
    dsimp only at c perm xm xr
    obtain ⟨c', st, vw, sz, bg, wd⟩ := twin_cell t hd c
    have lo : eo.level = 1 := by simp [MemoryEffect.level, ko]
    have ln : en.level = 1 := by simp [MemoryEffect.level, kn]
    have perm' : mn.allows en.level en.place.view a en.size = true := by
      rw [ln, vw, ← sz, allows_access hj.access]; exact perm
    have rn : r = some ⟨sn.set en.w en.reg (mn.load en.place.store a en.size en.big en.w), mn⟩ := by
      rw [← e]; simp only [MemoryEffect.run, c', perm', kn, ite_true]
    refine .inr ⟨x, _, MemoryRuns.one (n := 0) eo', rn, ?_, ?_⟩
    · rw [xr]
      refine hd.frame fo (Regs.keep_one so _ _ _) (Regs.keep_one sn _ _ _) ?_ (by simp) (by simp)
      intro w p q m
      simp only [List.mem_singleton, Prod.mk.injEq] at m
      obtain ⟨rfl, rfl, rfl⟩ := m
      have v : GMIR.Refines (mo.load eo.place.store a eo.size eo.big eo.w) (mn.load eo.place.store a eo.size eo.big eo.w) :=
        MemoryState.load_mono fun i hi => hj.clean c cl hi
      rw [Regs.set_same]
      rw [st, ← sz, ← bg]
      generalize en.w = w' at wd
      subst wd
      dsimp only
      rw [Regs.set_same]
      exact v
    · rw [xr, xm]
      exact (hj.loaded c (by rw [lo]; exact perm) fr).weaken im

/-- **Only the old side loads.** Each `(v, b)` of `same` says that the old memory holds the old register `v`, so the
    new register `b` can stand for the result: forwarding and repeated loads. -/
theorem MemorySim.oldLoad {D D' : Rel} {J J' : MemRel} {eo : MemoryEffect} (same : List (Nat × Nat))
    (ok : (eo.kind == .load && J.free (eo.w, eo.reg) &&
      same.all (fun p => D.related eo.w p.1 p.2 && J.held.any fun h =>
        some h.span == eo.locate J.facts && h.big == eo.big && h.w == eo.w && h.v == p.1) &&
      frameOK D [(eo.w, eo.reg)] [] (same.map fun p => (eo.w, eo.reg, p.2)) [] [] D' &&
      (J.loaded eo).implies J') = true) : MemorySim D J [.access eo] [] D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨ko, fr⟩, sm⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  cases eo' : eo.run ⟨so, mo⟩ with
  | none => exact .inl (.trap (n := 0) eo')
  | some x =>
    obtain ⟨a, c, perm, xm, xr⟩ := MemoryEffect.run_load ko eo'
    dsimp only at c perm xm xr
    have lo : eo.level = 1 := by simp [MemoryEffect.level, ko]
    refine .inr ⟨x, _, MemoryRuns.one (n := 0) eo', rfl, ?_, ?_⟩
    · rw [xr]
      refine hd.frame fo (Regs.keep_one so _ _ _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
      intro w p q m
      simp only [List.mem_map, Prod.mk.injEq] at m
      obtain ⟨⟨v, b⟩, mem, rfl, rfl, rfl⟩ := m
      obtain ⟨rel, ⟨⟨hs, hb, hw, hv, hx⟩, hm, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩⟩⟩ := sm (v, b) mem
      dsimp only at e1 e2 e3 e4 rel ⊢
      have g := (hj.held _ hm).1
      obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec e1.symm hj.facts c
      dsimp only at g
      subst e2 e3 e4
      rw [s1, s2, s3] at g
      rw [Regs.set_same, g]
      exact hd.related rel
    · rw [xr, xm]
      exact (hj.loaded c (by rw [lo]; exact perm) fr).weaken im

/-- What the old memory holds after a store of the old side. -/
def MemRel.stored (J : MemRel) (e : MemoryEffect) (dirty : List Span) (lost : List Nat) : MemRel where
  facts := J.facts
  held := (match e.locate J.facts with
    | some l => [⟨l, e.big, e.w, e.reg, true⟩]
    | none => []) ++ J.held.filter fun h => h.span.store != e.place.store || match e.locate J.facts with
      | some l => l.apart h.span
      | none => false
  dirty := dirty
  lost := lost
  done := e :: J.done
  defs := J.defs
  bits := J.bits

theorem MemRel.Holds.stored_old {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {e : MemoryEffect}
    {a : Nat} (c : e.cell so = some a) (sup : e.supported = true)
    (perm : mo.allows e.level e.place.view a e.size = true) :
    (∀ x ∈ (J.stored e [] []).held, x.Holds so (mo.store e.place.store a e.size e.big (so e.w e.reg))) ∧
      ∀ x ∈ (J.stored e [] []).done, x.Runs so (mo.store e.place.store a e.size e.big (so e.w e.reg)) := by
  have size : 0 < e.size ∧ e.w = 8 * e.size := by
    simp only [MemoryEffect.supported, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at sup
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, p⟩, w⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := sup
    exact ⟨p, w⟩
  constructor
  · intro x m
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i l el
        simp only [List.mem_singleton] at m
        subst m
        obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el h.facts c
        refine ⟨?_, fun _ i hi => ?_⟩
        · dsimp only
          rw [s1, s2, s3]
          exact mo.load_store _ _ _ _ size.1 size.2
        · dsimp only at hi ⊢
          rw [s2] at hi
          rw [s1, s2, s3]
          exact mo.store_byte _ _ hi
      · cases m
    · simp only [List.mem_filter, Bool.or_eq_true, bne_iff_ne, ne_eq] at m
      obtain ⟨m, ap⟩ := m
      have out : ∀ i, i < x.span.size →
          ¬ (x.span.store = e.place.store ∧ a ≤ x.span.at so + i ∧ x.span.at so + i < a + e.size) := by
        rintro i hi ⟨p, q, r⟩
        rcases ap with ap | ap
        · exact ap p
        · split at ap
          · rename_i l el
            obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el h.facts c
            exact l.apart_sound ap so (st := x.span.store) (a := x.span.at so + i)
              ⟨p.trans s1.symm, by omega, by omega⟩ ⟨rfl, by omega, by omega⟩
          · cases ap
      have g := h.held x m
      refine ⟨?_, fun ex i hi => ?_⟩
      · rw [mo.load_store_other _ _ _ out]; exact g.1
      · rw [mo.store_other _ _ (out i hi)]; exact g.2 ex i hi
  · intro x m
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨a, c, perm⟩
    · exact h.done x m

/-- **Both sides store** related values to one address. The bytes agree after it. -/
theorem MemorySim.store {D : Rel} {J J' : MemRel} {eo en : MemoryEffect}
    (ok : (eo.kind == .store && en.kind == .store && eo.supported && twin D eo en && D.related eo.w eo.reg en.reg &&
      (J.stored eo (J.dirty.filter fun d => match eo.locate J.facts with
        | some l => !l.covers d
        | none => true) J.lost).implies J') = true) : MemorySim D J [.access eo] [.access en] D J' := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨ko, kn⟩, sup⟩, t⟩, rv⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨n, e⟩ := run.single
  have e : en.run ⟨sn, mn⟩ = r := e
  cases eo' : eo.run ⟨so, mo⟩ with
  | none => exact .inl (.trap (n := 0) eo')
  | some x =>
    obtain ⟨a, c, perm, xr, xm⟩ := MemoryEffect.run_store ko eo'
    dsimp only at c perm xm xr
    obtain ⟨c', st, vw, sz, bg, wd⟩ := twin_cell t hd c
    have lo : eo.level = 2 := by simp [MemoryEffect.level, ko]
    have ln : en.level = 2 := by simp [MemoryEffect.level, kn]
    have perm' : mn.allows en.level en.place.view a en.size = true := by
      rw [ln, vw, ← sz, allows_access hj.access]; exact perm
    have rn : r = some ⟨sn, mn.store en.place.store a en.size en.big (sn en.w en.reg)⟩ := by
      rw [← e]; simp only [MemoryEffect.run, c', perm', kn, ite_true]
    refine .inr ⟨x, _, MemoryRuns.one (n := 0) eo', rn, by rw [xr]; exact hd, ?_⟩
    rw [xr, xm]
    obtain ⟨hh, dn⟩ := hj.stored_old c sup (by rw [lo]; exact perm)
    refine MemRel.Holds.weaken ?_ im
    refine ⟨hj.access, hj.facts, hh, ?_, dn, hj.defs, hj.bits⟩
    intro st' b no clean
    dsimp only at no clean ⊢
    have val : ∀ i, GMIR.Refines (byteOf (so eo.w eo.reg) i) (byteOf (sn en.w en.reg) i) := by
      intro i
      have v := hd.related rv
      generalize en.w = w' at wd
      subst wd
      exact byteOf_mono v i
    by_cases inside : st' = eo.place.store ∧ a ≤ b ∧ b < a + eo.size
    · simp only [MemoryState.store, st, ← sz, ← bg, inside, and_self, ite_true]
      exact val _
    · rw [mo.store_other _ _ inside, mn.store_other _ _ (by rw [st, ← sz]; exact inside)]
      refine hj.bytes st' b no fun d m has => ?_
      by_cases cov : (match eo.locate J.facts with
        | some l => !l.covers d
        | none => true) = true
      · exact clean d (List.mem_filter.2 ⟨m, cov⟩) has
      · split at cov
        · rename_i l el
          obtain ⟨s1, s2, s3, s4⟩ := MemoryEffect.locate_spec el hj.facts c
          have g := l.covers_sound (by simpa using cov) so s4 has
          exact inside ⟨g.1.trans s1, by have := g.2.1; omega, by have := g.2.2; omega⟩
        · exact cov rfl

/-- **Only the old side stores.** The bytes of the access can differ from here. -/
theorem MemorySim.oldStore {D : Rel} {J J' : MemRel} {eo : MemoryEffect}
    (ok : (eo.kind == .store && eo.supported &&
      (match eo.locate J.facts with
        | some l => J.stored eo (l :: J.dirty) J.lost
        | none => J.stored eo J.dirty (eo.place.store :: J.lost)).implies J') = true) :
    MemorySim D J [.access eo] [] D J' := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨ko, sup⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  cases eo' : eo.run ⟨so, mo⟩ with
  | none => exact .inl (.trap (n := 0) eo')
  | some x =>
    obtain ⟨a, c, perm, xr, xm⟩ := MemoryEffect.run_store ko eo'
    dsimp only at c perm xm xr
    have lo : eo.level = 2 := by simp [MemoryEffect.level, ko]
    refine .inr ⟨x, _, MemoryRuns.one (n := 0) eo', rfl, by rw [xr]; exact hd, ?_⟩
    rw [xr, xm]
    obtain ⟨hh, dn⟩ := hj.stored_old c sup (by rw [lo]; exact perm)
    refine MemRel.Holds.weaken ?_ im
    split
    · rename_i l el
      refine ⟨hj.access, hj.facts, hh, ?_, dn, hj.defs, hj.bits⟩
      intro st' b no clean
      obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el hj.facts c
      rw [mo.store_other]
      · exact hj.bytes st' b no fun d m => clean d (.tail _ m)
      · rintro ⟨p, q, r⟩
        exact clean l (.head _) ⟨p.trans s1.symm, by omega, by omega⟩
    · refine ⟨hj.access, hj.facts, hh, ?_, dn, hj.defs, hj.bits⟩
      intro st' b no clean
      rw [mo.store_other]
      · exact hj.bytes st' b (fun m => no (.tail _ m)) clean
      · rintro ⟨p, _⟩
        exact no (p ▸ .head _)

/-- **Only the new side stores**, after the old side has done the same store `g`. The old memory still holds the
    bytes of the register `v`, so the bytes agree after it. -/
theorem MemorySim.newStore {D : Rel} {J J' : MemRel} {g en : MemoryEffect} {v : Nat}
    (ok : (en.kind == .store && decide (g ∈ J.done) && g.kind == .store && twin D g en && D.related g.w v en.reg &&
      match g.locate J.facts with
      | none => false
      | some l => decide ((⟨l, g.big, g.w, v, true⟩ : Held) ∈ J.held) &&
        ({ J with dirty := J.dirty.filter fun d => !l.covers d }).implies J') = true) :
    MemorySim D J [] [.access en] D J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨kn, gm⟩, kg⟩, t⟩, rv⟩, ok⟩ := ok
  cases el : g.locate J.facts with
  | none => rw [el] at ok; cases ok
  | some l =>
    rw [el] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hm, im⟩ := ok
    intro so sn mo mn hd hj r run
    obtain ⟨n, e⟩ := run.single
    have e : en.run ⟨sn, mn⟩ = r := e
    obtain ⟨a, c, perm⟩ := hj.done g gm
    obtain ⟨c', st, vw, sz, bg, wd⟩ := twin_cell t hd c
    have lg : g.level = 2 := by simp [MemoryEffect.level, kg]
    have ln : en.level = 2 := by simp [MemoryEffect.level, kn]
    have perm' : mn.allows en.level en.place.view a en.size = true := by
      rw [ln, vw, ← sz, allows_access hj.access, ← lg]; exact perm
    have rn : r = some ⟨sn, mn.store en.place.store a en.size en.big (sn en.w en.reg)⟩ := by
      rw [← e]; simp only [MemoryEffect.run, c', perm', kn, ite_true]
    refine .inr ⟨⟨so, mo⟩, _, .nil _, rn, hd, MemRel.Holds.weaken ?_ im⟩
    refine ⟨hj.access, hj.facts, hj.held, ?_, hj.done, hj.defs, hj.bits⟩
    obtain ⟨s1, s2, s3, s4⟩ := MemoryEffect.locate_spec el hj.facts c
    intro st' b no clean
    dsimp only at no clean ⊢
    by_cases inside : st' = g.place.store ∧ a ≤ b ∧ b < a + g.size
    · obtain ⟨rfl, low, high⟩ := inside
      have ex := (hj.held _ hm).2 rfl (b - a) (by dsimp only; omega)
      dsimp only at ex
      rw [s1, s2, s3, show a + (b - a) = b by omega] at ex
      rw [ex]
      have cond : g.place.store = en.place.store ∧ a ≤ b ∧ b < a + en.size := ⟨st.symm, low, by omega⟩
      simp only [MemoryState.store, cond, and_self, ite_true]
      rw [← sz, ← bg]
      have w := hd.related rv
      generalize en.w = w' at wd
      subst wd
      exact byteOf_mono w _
    · rw [mn.store_other _ _ (by rw [st, ← sz]; exact inside)]
      refine hj.bytes st' b no fun d m has => ?_
      by_cases cov : l.covers d = true
      · have q := l.covers_sound cov so s4 has
        exact inside ⟨q.1.trans s1, by have := q.2.1; omega, by have := q.2.2; omega⟩
      · exact clean d (List.mem_filter.2 ⟨m, by simpa using cov⟩) has

/-- **Only the new side loads**, after the old side has done the same load `g`. The old memory still gives the
    register `v` there, so the new register can stand for `v`. -/
theorem MemorySim.newLoad {D D' : Rel} {J J' : MemRel} {g en : MemoryEffect} {v : Nat}
    (ok : (en.kind == .load && decide (g ∈ J.done) && twin D g en && J.clean g.place.store (g.locate J.facts) &&
      frameOK D [] [(en.w, en.reg)] [(en.w, v, en.reg)] [] [] D' && J.implies J' &&
      J.held.any fun h => some h.span == g.locate J.facts && h.big == g.big && h.w == g.w && h.v == v) = true) :
    MemorySim D J [] [.access en] D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨kn, gm⟩, t⟩, cl⟩, fo⟩, im⟩, ⟨hs, hb, hw, hv, hx⟩, hm, ⟨⟨e1, e2⟩, e3⟩, e4⟩ := ok
  dsimp only at e1 e2 e3 e4
  intro so sn mo mn hd hj r run
  obtain ⟨n, e⟩ := run.single
  have e : en.run ⟨sn, mn⟩ = r := e
  obtain ⟨a, c, perm⟩ := hj.done g gm
  obtain ⟨c', st, vw, sz, bg, wd⟩ := twin_cell t hd c
  have ln : en.level = 1 := by simp [MemoryEffect.level, kn]
  have lg : 1 ≤ g.level := by unfold MemoryEffect.level; split <;> omega
  have perm' : mn.allows en.level en.place.view a en.size = true := by
    rw [ln, vw, ← sz, allows_access hj.access]; exact allows_less lg perm
  have rn : r = some ⟨sn.set en.w en.reg (mn.load en.place.store a en.size en.big en.w), mn⟩ := by
    rw [← e]; simp only [MemoryEffect.run, c', perm', kn, ite_true]
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rn, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) (Regs.keep_one sn _ _ _) ?_ (by simp) (by simp)
  intro w p q m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  have val := (hj.held _ hm).1
  obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec e1.symm hj.facts c
  dsimp only at val
  rw [s1, s2, s3, e2, e3, e4] at val
  have ld : GMIR.Refines (mo.load g.place.store a g.size g.big g.w) (mn.load g.place.store a g.size g.big g.w) :=
    MemoryState.load_mono fun i hi => hj.clean c cl hi
  rw [val] at ld
  dsimp only
  rw [Regs.set_same, st, ← sz, ← bg]
  generalize en.w = w' at wd
  subst wd
  exact ld

/-! ## Values that the old side has already -/

/-- **Only the new side computes**, and the old register of `a` still has the value of the same operation. So the two
    sides can have different orders, and one of them can compute a value more than once. -/
theorem MemorySim.again {D D₁ D' : Rel} {J J' : MemRel} {a b : Inst} (h : InstsSim D [a] [b] D₁)
    (ok : (decide (a ∈ J.defs) && !a.e.canTrap && D₁.related a.w a.dst b.dst && a.w == b.w &&
      frameOK D [] [b.def] [(a.w, a.dst, b.dst)] [] [] D' && J.implies J') = true) :
    MemorySim D J [] [.pure (.det b)] D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨mem, safe⟩, rel⟩, wd⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  have st : so.set a.w a.dst (a.e.eval so.env) = so := by
    funext w i
    by_cases c : w = a.w ∧ i = a.dst
    · obtain ⟨rfl, rfl⟩ := c
      rw [Regs.set_same]
      exact (hj.defs a mem).symm
    · exact Regs.set_other _ _ _ _ _ _ c
  have ex : execInsts [a] so = some so := by
    simp only [execInsts, Inst.exec, Expr.traps_of_not_canTrap a.e so.env safe, Bool.false_eq_true, ite_false, st]
  obtain ⟨tn, en, hn⟩ := h so sn hd so ex
  obtain ⟨n, e⟩ := run.single
  have e' : (b.exec sn).map (fun s => (⟨s, mn⟩ : World)) = r := e
  have bt : b.exec sn = some tn := by
    simp only [execInsts] at en
    cases x : b.exec sn with
    | none => rw [x] at en; cases en
    | some u => rw [x] at en; exact en
  rw [bt] at e'
  refine .inr ⟨⟨so, mo⟩, ⟨tn, mn⟩, .nil _, e'.symm, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) ?_ ?_ (by simp) (by simp)
  · intro w i no
    exact ChoiceInst.run_keep (i := .det b) (n := 0) bt fun c => no (List.mem_singleton.2 c)
  · intro w p q m
    simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    exact hn.related rel

theorem rootValue_mod {w j k : Nat} (h : j % 2 ^ w = k % 2 ^ w) (s : Regs) (r : Option Nat) :
    rootValue s w (r, j) = rootValue s w (r, k) := by
  have e : BitVec.ofNat w j = BitVec.ofNat w k := BitVec.eq_of_toNat_eq (by simpa using h)
  cases r with
  | none => simp only [rootValue, constVal, e]
  | some p => simp only [rootValue, plus, e]

theorem rootValue_poison {w j k : Nat} {s : Regs} {r : Option Nat} (h : rootValue s w (r, j) = .poison) :
    rootValue s w (r, k) = .poison := by
  cases r with
  | none => cases h
  | some p =>
    simp only [rootValue] at h ⊢
    cases e : s w p with
    | poison => rfl
    | val v => rw [e] at h; cases h

/-- An output `(w, a, v, b)`: after the new instructions `B`, the new register `b` is a register `q` plus a constant,
    `q` stands for the old register `v`, and `a` and `v` have one root. Then the constants must agree. Without `q`
    both registers are the same constant, and `v` has no meaning. -/
def sameSum (D : Rel) (J : MemRel) (B : List Inst) (o : Nat × Nat × Nat × Nat) : Bool :=
  let a := resolve J.facts o.1 o.2.1
  let v := resolve J.facts o.1 o.2.2.1
  let b := resolve (MemRel.afterAll (B.map .det) {}).facts o.1 o.2.2.2
  match b.1 with
  | none => a.1 == none && a.2 % 2 ^ o.1 == b.2 % 2 ^ o.1
  | some q => a.1 == v.1 && a.2 % 2 ^ o.1 == (v.2 + b.2) % 2 ^ o.1 && D.related o.1 o.2.2.1 q &&
      !decide ((o.1, q) ∈ B.map Inst.def)

/-- **Only the new side adds constants.** The kernel compares the sums and not the instructions. -/
theorem MemorySim.sums {D D' : Rel} {J J' : MemRel} {B : List Inst} (outs : List (Nat × Nat × Nat × Nat))
    (ok : (B.all (fun b => !b.e.canTrap) && outs.all (sameSum D J B) &&
      frameOK D [] (B.map Inst.def) (outs.map fun o => (o.1, o.2.1, o.2.2.2)) [] [] D' && J.implies J') = true) :
    MemorySim D J [] ((B.map ChoiceInst.det).map .pure) D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨safe, sums⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 run
  have start : ({} : MemRel).Holds sn mn mn :=
    ⟨rfl, fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ _ _ => .refl _, fun _ m => (nomatch m),
      fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  have ex : m = some (pureExec B sn) := by
    have h := runs_det_iff.1 rb
    have g := execInsts_of_noTrap (A := B) sn (List.all_eq_true.2 fun b mb => by rw [safe b mb]; rfl)
    exact h.symm.trans g
  subst ex
  have after := start.afterAll rb (by simp [MemRel.freeAll, MemRel.free])
  refine .inr ⟨⟨so, mo⟩, ⟨pureExec B sn, mn⟩, .nil _, rfl, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) (pureExec_keep B sn) ?_ (by simp) (by simp)
  intro w a b mem
  obtain ⟨⟨w', a', v, b'⟩, inside, e⟩ := List.mem_map.1 mem
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  have s := sums _ inside
  have vo := resolve_spec hj.facts w' a'
  have vv := resolve_spec hj.facts w' v
  have vn := resolve_spec after.facts w' b'
  dsimp only [sameSum] at s ⊢
  rw [vo, vn]
  generalize resolve J.facts w' a' = ra at s vo
  generalize resolve J.facts w' v = rv at s vv
  generalize resolve (MemRel.afterAll (B.map .det) {}).facts w' b' = rb at s vn
  obtain ⟨pa, ka⟩ := ra
  obtain ⟨pv, kv⟩ := rv
  obtain ⟨pb, kb⟩ := rb
  cases pb with
  | none =>
    simp only [Bool.and_eq_true, beq_iff_eq] at s
    obtain ⟨rfl, k⟩ := s
    rw [rootValue_mod k]
    exact .refl _
  | some q =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at s
    obtain ⟨⟨⟨rfl, k⟩, rel⟩, out⟩ := s
    have rel := hd.related rel
    rcases refines_iff.1 rel with e | e
    · rw [rootValue_poison (j := kv) (by rw [← vv]; exact e)]
      exact True.intro
    · have step : rootValue (pureExec B sn) w' (some q, kb) = plus (sn w' q) kb := by
        show plus (pureExec B sn w' q) kb = _
        rw [pureExec_keep B sn w' q out]
      rw [step, ← e, vv, rootValue_plus, rootValue_mod k]
      exact .refl _

/-! ## Choice sites with different registers -/

theorem ChoicesSim.site {D D' : Rel} {i j : ChoiceInst} {w d d' : Nat} {f g : Regs → Nat → Value w}
    (hi : i.Writes w d f) (hj : j.Writes w d' g)
    (ans : ∀ so sn, D.Holds so sn → ∀ n, ∃ m, GMIR.Refines (f so m) (g sn n))
    (ok : frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D' = true) : ChoicesSim D [i] [j] D' := by
  intro so sn hd rn run
  obtain ⟨n, e⟩ := run.single
  obtain ⟨m, r⟩ := ans so sn hd n
  refine .inr ⟨so.set w d (f so m), sn.set w d' (g sn n), Runs.one (hi so m), e.symm.trans (hj sn n), ?_⟩
  refine hd.frame ok (Regs.keep_one so w d _) (Regs.keep_one sn w d' _) ?_ (by simp) (by simp)
  intro w' a b mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact r

/-- The same site on both sides, with related operands. -/
def siteOK (D : Rel) (i j : ChoiceInst) (D' : Rel) : Bool :=
  match i, j with
  | .pick w d, .pick w' d' => w == w' && frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D'
  | .freeze w d a, .freeze w' d' b =>
    w == w' && D.related w a b && frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D'
  | .anyext v w d a, .anyext v' w' d' b =>
    v == v' && w == w' && D.related v a b && frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D'
  | .use w d a f, .use w' d' b g =>
    w == w' && D.related w a b && D.related 1 f g && frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D'
  | _, _ => false

theorem ChoicesSim.same {D D' : Rel} {i j : ChoiceInst} (ok : siteOK D i j D' = true) : ChoicesSim D [i] [j] D' := by
  cases i <;> cases j <;> simp only [siteOK, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at ok
  · obtain ⟨rfl, ok⟩ := ok
    exact .site (f := fun _ n => .val (BitVec.ofNat _ n)) (g := fun _ n => .val (BitVec.ofNat _ n))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ n => ⟨n, .refl _⟩) ok
  · rename_i w d a w' d' b
    obtain ⟨⟨rfl, rel⟩, ok⟩ := ok
    exact .site (f := fun s n => GMIR.freeze (s w a) (BitVec.ofNat w n)) (g := fun s n => GMIR.freeze (s w b) (BitVec.ofNat w n))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ hd n => freeze_match (hd.related rel) n) ok
  · rename_i v w d a v' w' d' b
    obtain ⟨⟨⟨rfl, rfl⟩, rel⟩, ok⟩ := ok
    refine .site (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n)) (g := fun s n => GMIR.anyext (s v b) (BitVec.ofNat w n))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun so sn hd n => ⟨n, ?_⟩) ok
    rcases refines_iff.1 (hd.related rel) with p | p
    · rw [p]; exact True.intro
    · rw [p]; exact .refl _
  · rename_i w d a f w' d' b g
    obtain ⟨⟨⟨rfl, rel⟩, flag⟩, ok⟩ := ok
    exact .site (f := fun s n => useValue (s 1 f) (s w a) (BitVec.ofNat w n)) (g := fun s n => useValue (s 1 g) (s w b) (BitVec.ofNat w n))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ hd n => ⟨n, useValue_refines (hd.related flag) (hd.related rel) _⟩) ok

/-! ## Edges, returns and blocks -/

/-- The PHIs of one edge whose operands are related, by their two registers. -/
def crossPhis (D : Rel) (po pn : List Inst) : List (Nat × Nat × Nat) :=
  po.flatMap fun a => (pn.filter fun b => a.w == b.w && phiValue D a b).map fun b => (a.w, a.dst, b.dst)

def crossEdgeOK (D : Rel) (po pn : List Inst) (D' : Rel) : Bool :=
  decide (po.map Inst.def).Nodup && decide (pn.map Inst.def).Nodup &&
  frameOK D (po.map Inst.def) (pn.map Inst.def) (crossPhis D po pn) [] [] D'

theorem crossEdge_sound {D D' : Rel} {po pn : List Inst} {so sn : Regs} (h : D.Holds so sn)
    (ok : crossEdgeOK D po pn D' = true) : D'.Holds (transfer po so) (transfer pn sn) := by
  simp only [crossEdgeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine h.frame ok.2 (transfer_keep po so) (transfer_keep pn sn) ?_ (by simp) (by simp)
  intro w a b m
  simp only [crossPhis, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at m
  obtain ⟨⟨iw, id, ie⟩, mi, ⟨jw, jd, je⟩, ⟨mj, ew, v⟩, rfl, rfl, rfl⟩ := m
  dsimp only at ew
  subst ew
  have x := transfer_get so ok.1.1 mi
  have y := transfer_get sn ok.1.2 mj
  dsimp only at x y ⊢
  rw [x, y]
  exact phiValue_spec h v

/-- The bytes that can differ, as complete stores, are allowed to differ at the next block. -/
def MemRel.leaves (J : MemRel) (lost : List Nat) : Bool :=
  J.lost.all (fun l => decide (l ∈ lost)) && J.dirty.all fun d => decide (d.store ∈ lost)

/-- At a return, no observed byte can differ. -/
def MemRel.closed (J : MemRel) (C : MemoryContract) : Bool :=
  J.lost.all (fun l => !C.observes l) && J.dirty.all fun d => !C.observes d.store

/-- `Γ` and `Λ` give the relation at the entry of each block. -/
def memoryTermOK (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → List Nat) (D : Rel) (J : MemRel) : Jump → Jump → Bool
  | .br t po, .br t' pn => t == t' && crossEdgeOK D po pn (Γ t) && J.leaves (Λ t)
  | .brcond c t tp f fp, .brcond c' t' tp' f' fp' =>
    D.related 1 c c' && t == t' && f == f' && crossEdgeOK D tp tp' (Γ t) && crossEdgeOK D fp fp' (Γ f) &&
      J.leaves (Λ t) && J.leaves (Λ f)
  | .ret tag obs, .ret tag' obs' => tag == tag' && seenOK D obs obs' && J.closed C
  | _, _ => false

def atEntry (lost : List Nat) : MemRel := { lost := lost }

theorem MemRel.Holds.leaves {J : MemRel} {so to : Regs} {mo mn : MemoryState} {lost : List Nat} (h : J.Holds so mo mn)
    (ok : J.leaves lost = true) : (atEntry lost).Holds to mo mn := by
  simp only [MemRel.leaves, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨h.access, fun _ m => (nomatch m), fun _ m => (nomatch m), fun st a no _ => ?_, fun _ m => (nomatch m),
    fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  exact h.bytes st a (fun m => no (ok.1 st m)) fun d m has => no (has.1 ▸ ok.2 d m)

def StepRelated (Γ : Nat → Rel) (Λ : Nat → List Nat) (c c' : MemoryConfig) : Prop :=
  c'.pc = c.pc ∧ (Γ c.pc).Holds c.world.regs c'.world.regs ∧
    (atEntry (Λ c.pc)).Holds c.world.regs c.world.mem c'.world.mem

def MemoryAnswer (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → List Nat) :
    Step MemoryConfig MemoryObs → Step MemoryConfig MemoryObs → Prop
  | .undef, _ => True
  | .done o, r => ∃ o', r = .done o' ∧ MemoryObsRefines C o o'
  | .next c, r => ∃ c', r = .next c' ∧ StepRelated Γ Λ c c'

theorem memoryTerm_sound {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → List Nat} {D : Rel} {J : MemRel} {xo xn : Jump}
    {x y : World} (h : D.Holds x.regs y.regs) (j : J.Holds x.regs x.mem y.mem)
    (ok : memoryTermOK C Γ Λ D J xo xn = true) : MemoryAnswer C Γ Λ (xo.close (some x)) (xn.close (some y)) := by
  cases xo <;> cases xn <;> simp only [memoryTermOK, Bool.false_eq_true] at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, e⟩, l⟩ := ok
    exact ⟨_, rfl, rfl, crossEdge_sound h e, j.leaves l⟩
  · rename_i c t tp f fp c' t' tp' f' fp'
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨rc, rfl⟩, rfl⟩, et⟩, ef⟩, lt⟩, lf⟩ := ok
    have r := h.related rc
    simp only [Jump.close, Jump.exec]
    cases v : x.regs 1 c with
    | poison => trivial
    | val b =>
      rw [v] at r
      rw [r.eq_of_val]
      dsimp only
      by_cases one : b = 1
      · simp only [one, ite_true]
        exact ⟨_, rfl, rfl, crossEdge_sound h et, j.leaves lt⟩
      · simp only [one, ite_false]
        exact ⟨_, rfl, rfl, crossEdge_sound h ef, j.leaves lf⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, s⟩, cl⟩ := ok
    simp only [MemRel.closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at cl
    refine ⟨_, rfl, ⟨rfl, seenAll_of h _ _ s⟩, fun st o i => ?_⟩
    refine j.bytes st i (fun m => ?_) fun d m has => ?_
    · rw [cl.1 st m] at o; cases o
    · have := cl.2 d m
      rw [← has.1, o] at this
      cases this

def MemoryBlockSim (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → List Nat) (D : Rel) (lost : List Nat)
    (bo bn : MemoryBlock) : Prop :=
  ∀ so sn mo mn, D.Holds so sn → (atEntry lost).Holds so mo mn → ∀ m, MemoryRuns bn.insts ⟨sn, mn⟩ m →
    MemoryRuns bo.insts ⟨so, mo⟩ none ∨ ∃ x y, MemoryRuns bo.insts ⟨so, mo⟩ (some x) ∧ m = some y ∧
      MemoryAnswer C Γ Λ (bo.term.close (some x)) (bn.term.close (some y))

theorem MemoryBlockSim.mk {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → List Nat} {D D' : Rel} {lost : List Nat}
    {J : MemRel} {io inw : List MemoryInst} {xo xn : Jump} (insts : MemorySim D (atEntry lost) io inw D' J)
    (term : memoryTermOK C Γ Λ D' J xo xn = true) : MemoryBlockSim C Γ Λ D lost ⟨io, xo⟩ ⟨inw, xn⟩ := by
  intro so sn mo mn h j m run
  rcases insts so sn mo mn h j m run with u | ⟨x, y, a, e, ht, jt⟩
  · exact .inl u
  · exact .inr ⟨x, y, a, e, memoryTerm_sound ht jt term⟩

inductive MemoryBlocksSim (C : MemoryContract) (Γ : Nat → Rel) (Λ : Nat → List Nat) :
    Nat → List MemoryBlock → List MemoryBlock → Prop where
  | nil (i : Nat) : MemoryBlocksSim C Γ Λ i [] []
  | cons {i : Nat} {bo bn : MemoryBlock} {os ns : List MemoryBlock} :
    MemoryBlockSim C Γ Λ (Γ i) (Λ i) bo bn → MemoryBlocksSim C Γ Λ (i+1) os ns →
      MemoryBlocksSim C Γ Λ i (bo :: os) (bn :: ns)

theorem MemoryBlocksSim.get {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → List Nat} {i : Nat} {os ns : List MemoryBlock}
    (h : MemoryBlocksSim C Γ Λ i os ns) :
    ∀ k bo, os[k]? = some bo → ∃ bn, ns[k]? = some bn ∧ MemoryBlockSim C Γ Λ (Γ (i+k)) (Λ (i+k)) bo bn := by
  induction h with
  | nil => intro k bo e; simp at e
  | @cons j _ _ _ _ b _ ih =>
    intro k bo e
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, b⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at e
      obtain ⟨bn, g, s⟩ := ih k bo e
      refine ⟨bn, by simpa using g, ?_⟩
      rw [show j + 1 + k = j + (k + 1) by omega] at s
      exact s

/-- **The composition theorem.** The registers and the memory of one execution are related at each block, so the
    observation at the return is joint. A loop needs no more: each execution of a block runs its accesses again. -/
theorem MemoryProgram.refines_of_blocks {C : MemoryContract} {old new : MemoryProgram} (Γ : Nat → Rel)
    (Λ : Nat → List Nat) (entry : (Γ 0).entryOK = true) (blocks : MemoryBlocksSim C Γ Λ 0 old.blocks new.blocks) :
    old.Refines C new := by
  refine TargetSim.behaviorRefines (Ms := old.machine) (Mt := new.machine) (R := MemoryObsRefines C)
    (is := init) (it := init) (A := fun z => C.Entry z.2)
    { V := StepRelated Γ Λ, rank := fun _ _ => 0, log := fun _ => rfl, answer := ?_ } fun z _ =>
      ⟨rfl, Rel.holds_entry entry z.1, rfl, fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ _ _ _ => .refl _,
        fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m)⟩
  intro c c' v
  obtain ⟨pc, hr, hm⟩ := v
  by_cases u : old.StepTo c .undef
  · exact .inl ⟨c, ⟨0, .refl _⟩, u, rfl⟩
  have key : ∀ r', new.StepTo c' r' → ∃ r, old.StepTo c r ∧ MemoryAnswer C Γ Λ r r' := by
    intro r' st
    cases eo : old.blocks[c.pc]? with
    | none => exact absurd (show old.StepTo c .undef from Or.inl ⟨eo, rfl⟩) u
    | some bo =>
      obtain ⟨bn, en, sim⟩ := blocks.get c.pc bo eo
      rw [Nat.zero_add] at sim
      rw [← pc] at en
      rcases st with ⟨g, _⟩ | ⟨b', m, g, run, z⟩
      · rw [en] at g; cases g
      · have same : bn = b' := Option.some.inj (en.symm.trans g)
        rw [← same] at run z
        rcases sim c.world.regs c'.world.regs c.world.mem c'.world.mem hr hm m run with u' | ⟨x, y, ro, e, a⟩
        · exact absurd (show old.StepTo c .undef from Or.inr ⟨bo, none, eo, u', rfl⟩) u
        · refine ⟨bo.term.close (some x), Or.inr ⟨bo, some x, eo, ro, rfl⟩, ?_⟩
          rw [z, e]
          exact a
  refine .inr ⟨fun st => ?_, fun o' st => ?_, fun t' st => ?_⟩
  · obtain ⟨r, hr, a⟩ := key .undef st
    cases r with
    | undef => exact u hr
    | done o => obtain ⟨_, e, _⟩ := a; cases e
    | next d => obtain ⟨_, e, _⟩ := a; cases e
  · obtain ⟨r, hr, a⟩ := key (.done o') st
    cases r with
    | undef => exact absurd hr u
    | done o =>
      obtain ⟨o1, e, rel⟩ := a
      cases e
      exact ⟨o, ⟨c, ⟨0, .refl _⟩, hr, rfl⟩, rel⟩
    | next d => obtain ⟨_, e, _⟩ := a; cases e
  · obtain ⟨r, hr, a⟩ := key (.next t') st
    cases r with
    | undef => exact absurd hr u
    | done o => obtain ⟨_, e, _⟩ := a; cases e
    | next d =>
      obtain ⟨d1, e, rel⟩ := a
      cases e
      exact ⟨1, d, .cons hr (.refl _), rel, .inl Nat.zero_lt_one⟩

end GMIR
