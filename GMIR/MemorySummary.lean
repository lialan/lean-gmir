import GMIR.MemoryResize

/-!
Summary of the memory effects of a region (Phase 2.8, C4). A region is a list of instructions that runs from its start to
its end: a block, or a part of a block.

**Contents.** `accesses` lists each access of the region in the order of the program. An `Access` has the position, the
complete `MemoryEffect`, the earlier loads that its address or its stored value needs (`deps`), and the range in the
registers at the entry of the region (`span`). `none` means that the range has no such form. Then the access stands for
the complete store, and never for no access. `MemoryProgram.summary` lists the regions of a function with their jumps. A
jump has the condition of each edge and the PHIs, so the guard of an access and an address from another region stay visible.

A summary is not one step for another agent: it keeps each access, its order and its condition. The claims here are about
one execution context (`GMIR/MemoryProgram.lean`).

**Theorems.** `Traced` is an execution with the list of its accesses and their addresses.

| Theorem | Statement |
|---|---|
| `accesses_shown` | An execution does exactly the accesses of the summary, in this order, and each one inside its range. |
| `region_frame` | A byte outside each written range keeps its value. A register that no instruction writes keeps its value. No permission changes. |
| `region_reads` | The result depends on the memory only through the ranges that the region reads. |
| `region_roots` | The roots in the summary give the values of the registers at the end of the region. |
| `reads_matter` | It does depend on them: one region with the same registers and two memories has two results. |
| `order_sound` | Two accesses can only change places without an effect if `Access.before` is false: then both read, or no byte is common. |
| `MemorySim.region` | The rule of the function theorem. Its statement about the memory comes only from the summary. |

A static set of ranges does not show that two regions are equivalent, so no rule compares two summaries.
-/

namespace GMIR
open Lean RegionCore

/-! ## Contents -/

structure Access where
  pos : Nat
  effect : MemoryEffect
  span : Option Span
  deps : List Nat

/-- The registers that the region wrote, each one with its root in the registers at the entry. -/
def entryRoot (E : List Fresh) (w q : Nat) : Option (Option Nat × Nat) :=
  match E.find? (Fresh.is w q) with
  | some k => k.root
  | none => some (some q, 0)

/-- The instruction reads the register. An expression without a rule reads each register. -/
def ChoiceInst.names (x : Nat × Nat) : ChoiceInst → Bool
  | .det i => !i.e.monoOn fun w r => (w, r) != x
  | .pick _ _ => false
  | .freeze w _ s => (w, s) == x
  | .anyext v _ _ s => (v, s) == x
  | .use w _ s g => (w, s) == x || (1, g) == x
  | .call _ v _ _ _ _ s => (v, s) == x
  | .call₂ _ v _ _ _ _ a b => (v, a) == x || (v, b) == x
  | .call₃ _ v _ _ _ _ a b d => (v, a) == x || (v, b) == x || (v, d) == x

def MemoryEffect.names (e : MemoryEffect) (x : Nat × Nat) : Bool :=
  (e.aw, e.addr) == x || (e.kind == .store && (e.w, e.reg) == x) ||
    match e.place with
    | .space _ => false
    | .frame _ b => (e.aw, b) == x

/-- For each register, the loads of the region that its value needs. -/
abbrev LoadNeeds := List ((Nat × Nat) × List Nat)

def LoadNeeds.of (T : LoadNeeds) (names : Nat × Nat → Bool) : List Nat := ((T.filter fun t => names t.1).flatMap Prod.snd).eraseDups

def LoadNeeds.set (T : LoadNeeds) (x : Nat × Nat) (l : List Nat) : LoadNeeds := (x, l) :: T.filter fun t => t.1 != x

def ChoiceInst.entryRoot (E : List Fresh) : ChoiceInst → Option (Option Nat × Nat)
  | .det i => i.e.root (GMIR.entryRoot E)
  | _ => none

def scan : Nat → List Fresh → LoadNeeds → List MemoryInst → List Access
  | _, _, _, [] => []
  | n, E, T, .pure i :: B => scan (n + 1) (⟨i.def.1, i.def.2, i.entryRoot E, none⟩ :: E) (T.set i.def (T.of fun x => i.names x)) B
  | n, E, T, .access e :: B => ⟨n, e, (e.spot (entryRoot E)).map Prod.snd, T.of e.names⟩ ::
      if e.kind = .load then scan (n + 1) (⟨e.w, e.reg, none, none⟩ :: E) (T.set (e.w, e.reg) [n]) B
      else scan (n + 1) E T B

def accesses (A : List MemoryInst) : List Access := scan 0 [] [] A

def MemoryInst.writes : MemoryInst → List (Nat × Nat)
  | .pure i => [i.def]
  | .access e => if e.kind = .load then [(e.w, e.reg)] else []

/-- What is known at the end of the region: the root of each written register, and the loads that its value needs. -/
def scanEnd : Nat → List Fresh → LoadNeeds → List MemoryInst → List Fresh × LoadNeeds
  | _, E, T, [] => (E, T)
  | n, E, T, .pure i :: B => scanEnd (n + 1) (⟨i.def.1, i.def.2, i.entryRoot E, none⟩ :: E) (T.set i.def (T.of fun x => i.names x)) B
  | n, E, T, .access e :: B => if e.kind = .load then scanEnd (n + 1) (⟨e.w, e.reg, none, none⟩ :: E) (T.set (e.w, e.reg) [n]) B
      else scanEnd (n + 1) E T B

/-- The registers that the region writes. -/
def outputs (A : List MemoryInst) : List (Nat × Nat) := A.flatMap MemoryInst.writes

/-! ## Executions with their accesses -/

inductive Traced : List MemoryInst → World → World → List (MemoryEffect × Nat) → Prop
  | nil (x : World) : Traced [] x x []
  | pure {i : ChoiceInst} {B : List MemoryInst} {x z : World} {s : Regs} {n : Nat} {t : List (MemoryEffect × Nat)} :
      i.run x.regs n = some s → Traced B ⟨s, x.mem⟩ z t → Traced (.pure i :: B) x z t
  | access {e : MemoryEffect} {B : List MemoryInst} {x y z : World} {a : Nat} {t : List (MemoryEffect × Nat)} :
      e.run x = some y → e.cell x.regs = some a → Traced B y z t → Traced (.access e :: B) x z ((e, a) :: t)

/-- Each normal execution has a trace. -/
theorem MemoryRuns.accessed : ∀ {A : List MemoryInst} {x z : World}, MemoryRuns A x (some z) → ∃ t, Traced A x z t
  | [], _, _, h => by cases h; exact ⟨_, .nil _⟩
  | .pure i :: B, x, z, h => by
    cases h with
    | @cons _ _ _ y n _ e rest =>
      obtain ⟨t, k⟩ := MemoryRuns.accessed rest
      simp only [MemoryInst.run, Option.map_eq_some_iff] at e
      obtain ⟨s, es, rfl⟩ := e
      exact ⟨t, .pure es k⟩
  | .access e :: B, x, z, h => by
    cases h with
    | @cons _ _ _ y n _ r rest =>
      obtain ⟨t, k⟩ := MemoryRuns.accessed rest
      have r : e.run x = some y := r
      have c : ∃ a, e.cell x.regs = some a := by
        unfold MemoryEffect.run at r
        cases c : e.cell x.regs with
        | none => rw [c] at r; cases r
        | some a => exact ⟨a, rfl⟩
      obtain ⟨a, c⟩ := c
      exact ⟨_, .access r c k⟩

theorem Traced.runs {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    MemoryRuns A x (some z) := by
  induction h with
  | nil x => exact .nil x
  | @pure i _ x _ s n _ e _ ih => exact .cons (n := n) (by simp [MemoryInst.run, e]) ih
  | access e _ _ ih => exact .cons (n := 0) e ih

/-- The access of the summary describes the access of the execution. `s` has the registers at the entry. -/
def Access.Shows (a : Access) (s : Regs) (p : MemoryEffect × Nat) : Prop :=
  p.1 = a.effect ∧ ∀ l, a.span = some l → l.store = a.effect.place.store ∧ l.size = a.effect.size ∧ p.2 = l.at s ∧
    l.Fits s ∧ ∀ w q, l.root = some (w, q) → s w q ≠ .poison

inductive Shown (s : Regs) : List Access → List (MemoryEffect × Nat) → Prop
  | nil : Shown s [] []
  | cons {a : Access} {p : MemoryEffect × Nat} {S : List Access} {t : List (MemoryEffect × Nat)} :
      a.Shows s p → Shown s S t → Shown s (a :: S) (p :: t)

/-- What is known in the middle of the region: `s` is the entry, and `t` the state now. -/
structure Rooted (E : List Fresh) (s t : Regs) : Prop where
  keep : ∀ w q, E.find? (Fresh.is w q) = none → t w q = s w q
  root : ∀ w q r, entryRoot E w q = some r → t w q = rootValue s w r

theorem Rooted.start (s : Regs) : Rooted [] s s :=
  ⟨fun _ _ _ => rfl, fun w q r e => by cases e; exact (plus_zero _).symm⟩

theorem Fresh.is_iff {w q : Nat} {k : Fresh} : k.is w q = true ↔ k.w = w ∧ k.q = q := by simp [Fresh.is]

theorem Rooted.push {E : List Fresh} {s t : Regs} (h : Rooted E s t) {w q : Nat} {x : Value w}
    {r : Option (Option Nat × Nat)} (hr : ∀ a, r = some a → x = rootValue s w a) :
    Rooted (⟨w, q, r, none⟩ :: E) s (t.set w q x) := by
  have other : ∀ v p, Fresh.is v p ⟨w, q, r, none⟩ = false → (t.set w q x) v p = t v p := fun v p e => by
    refine Regs.set_other _ _ _ _ _ _ fun ⟨a, b⟩ => ?_
    subst a b
    simp [Fresh.is] at e
  refine ⟨fun v p e => ?_, fun v p a e => ?_⟩
  · rw [List.find?_cons] at e
    split at e
    · cases e
    · rename_i c; rw [other v p c]; exact h.keep v p e
  · unfold entryRoot at e
    rw [List.find?_cons] at e
    split at e
    · rename_i k ek
      split at ek
      · rename_i c
        cases ek
        obtain ⟨rfl, rfl⟩ := Fresh.is_iff.1 c
        rw [Regs.set_same]
        exact hr a e
      · rename_i c
        rw [other v p c]
        exact h.root v p a (by unfold entryRoot; rw [ek]; exact e)
    · rename_i ek
      split at ek
      · cases ek
      · rename_i c
        rw [other v p c]
        exact h.root v p a (by unfold entryRoot; rw [ek]; exact e)

/-- The root and the constant give the value, also if it is poison. -/
theorem Expr.root_value {look : Nat → Nat → Option (Option Nat × Nat)} {s t : Regs}
    (ok : ∀ w q r, look w q = some r → t w q = rootValue s w r) {w : Nat} {e : Expr w} {r : Option Nat × Nat}
    (h : e.root look = some r) : e.eval t.env = rootValue s w r := by
  unfold Expr.root at h
  split at h
  · cases h
    simp only [rootValue, constVal, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · exact ok _ _ _ h
  · rename_i p x
    obtain ⟨a, ea, rfl⟩ := Option.map_eq_some_iff.1 h
    show Op.add.eval (t _ p) (.val x) = _
    have c : (Value.val x : Value _) = constVal _ x.toNat := by simp [constVal]
    rw [ok _ p a ea, c, add_const, rootValue_plus]
  · rename_i p c
    split at h
    · rename_i a k ea ec
      cases h
      show Op.add.eval (t _ p) (t _ c) = _
      rw [ok _ p a ea, ok _ c (none, k) ec]
      show Op.add.eval _ (constVal _ k) = _
      rw [add_const, rootValue_plus]
    · cases h
  · cases h

theorem MemoryEffect.spot_shows {e : MemoryEffect} {look : Nat → Nat → Option (Option Nat × Nat)} {s t : Regs}
    (ok : ∀ w q r, look w q = some r → t w q = rootValue s w r) {r : Option Nat × Nat} {l : Span}
    (h : e.spot look = some (r, l)) {a : Nat} (c : e.cell t = some a) :
    l.store = e.place.store ∧ l.size = e.size ∧ a = l.at s ∧ l.Fits s ∧ ∀ w q, l.root = some (w, q) → s w q ≠ .poison := by
  obtain ⟨v, ev, al, fit, _⟩ := e.cell_some c
  have er : look e.aw e.addr = some r := by
    unfold MemoryEffect.spot at h
    split at h
    · cases h
    · rename_i r' er
      split at h
      · cases h; exact er
      · split at h
        · cases h
        · split at h
          · cases h; exact er
          · cases h
  have hv := ok _ _ _ er
  rw [ev] at hv
  obtain ⟨c', st, sz, fits⟩ := MemoryEffect.spot_cell (fun w q r e v hv => (ok w q r e).trans hv) h hv.symm al fit
  rw [c] at c'
  cases c'
  refine ⟨st, sz, rfl, fits, fun w q e' bad => ?_⟩
  have rt : ∃ p, r.1 = some p ∧ (e.aw, p) = (w, q) := by
    unfold MemoryEffect.spot at h
    rw [er] at h
    dsimp only at h
    split at h
    · cases h; exact Option.map_eq_some_iff.1 e'
    · split at h
      · cases h
      · split at h
        · cases h; cases e'
        · cases h
  obtain ⟨p, ep, eq⟩ := rt
  cases eq
  have z : rootValue s e.aw r = .poison := by unfold rootValue; rw [ep]; simp only [bad]; rfl
  rw [z] at hv
  cases hv

/-! ## Soundness -/

theorem scan_shown {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    ∀ {n : Nat} {E : List Fresh} {T : LoadNeeds} {s : Regs}, Rooted E s x.regs → Shown s (scan n E T A) t := by
  induction h with
  | nil x => intro _ _ _ _ _; exact .nil
  | @pure i B x z s' n' t e _ ih =>
    intro n E T s k
    rw [scan]
    refine ih ?_
    cases i with
    | det i =>
      simp only [ChoiceInst.run, Inst.exec] at e
      split at e
      · cases e
      · cases e
        exact k.push fun a ea => Expr.root_value k.root ea
    | pick | freeze | anyext | use | call | call₂ | call₃ => cases e; exact k.push fun a ea => nomatch ea
  | @access e B x y z a t r c _ ih =>
    intro n E T s k
    rw [scan]
    refine .cons ⟨rfl, fun l el => ?_⟩ ?_
    · obtain ⟨⟨r', l'⟩, es, rfl⟩ := Option.map_eq_some_iff.1 el
      exact MemoryEffect.spot_shows k.root es c
    · split
      · rename_i kind
        obtain ⟨_, _, _, _, hr⟩ := e.run_load kind r
        refine ih ?_
        rw [hr]
        exact k.push fun _ e => nomatch e
      · rename_i kind
        refine ih ?_
        have hr : y.regs = x.regs := by
          cases k' : e.kind with
          | load => exact absurd k' kind
          | store => exact (e.run_store k' r).choose_spec.2.2.1
          | copy | move | fill =>
            unfold MemoryEffect.run at r
            rw [c] at r
            simp [k'] at r
        rw [hr]
        exact k

/-- **Completeness and order.** A normal execution of a region does exactly the accesses of its summary, in the order of the
    summary, and each one at its range. -/
theorem accesses_shown {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    Shown x.regs (accesses A) t := scan_shown h (.start _)

theorem scanEnd_rooted {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    ∀ {n : Nat} {E : List Fresh} {T : LoadNeeds} {s : Regs}, Rooted E s x.regs → Rooted (scanEnd n E T A).1 s z.regs := by
  induction h with
  | nil x => intro _ _ _ _ k; exact k
  | @pure i B x z s' n' t e _ ih =>
    intro n E T s k
    rw [scanEnd]
    refine ih ?_
    cases i with
    | det i =>
      simp only [ChoiceInst.run, Inst.exec] at e
      split at e
      · cases e
      · cases e
        exact k.push fun a ea => Expr.root_value k.root ea
    | pick | freeze | anyext | use | call | call₂ | call₃ => cases e; exact k.push fun a ea => nomatch ea
  | @access e B x y z a t r c _ ih =>
    intro n E T s k
    rw [scanEnd]
    split
    · rename_i kind
      obtain ⟨_, _, _, _, hr⟩ := e.run_load kind r
      refine ih ?_
      rw [hr]
      exact k.push fun _ e => nomatch e
    · rename_i kind
      refine ih ?_
      have hr : y.regs = x.regs := by
        cases k' : e.kind with
        | load => exact absurd k' kind
        | store => exact (e.run_store k' r).choose_spec.2.2.1
        | copy | move | fill =>
          unfold MemoryEffect.run at r
          rw [c] at r
          simp [k'] at r
      rw [hr]
      exact k

/-- **Addresses of the next region.** The root of a register in the summary gives its value at the end of the region. So the
    range of an access in a later region has a form in the registers of this one. -/
theorem region_roots {A : List MemoryInst} {x z : World} (h : MemoryRuns A x (some z)) {w q : Nat} {r : Option Nat × Nat}
    (e : entryRoot (scanEnd 0 [] [] A).1 w q = some r) : z.regs w q = rootValue x.regs w r := by
  obtain ⟨t, h⟩ := h.accessed
  exact (scanEnd_rooted h (.start _)).root w q r e

/-- The access can use the byte `b` of the store `st`. -/
def Access.MayUse (a : Access) (s : Regs) (st b : Nat) : Prop :=
  match a.span with
  | none => st = a.effect.place.store
  | some l => l.Has s st b

def Access.writes (a : Access) : Bool := a.effect.kind != .load

theorem Access.Shows.uses {a : Access} {s : Regs} {p : MemoryEffect × Nat} (h : a.Shows s p) {st b : Nat}
    (u : st = p.1.place.store ∧ p.2 ≤ b ∧ b < p.2 + p.1.size) : a.MayUse s st b := by
  obtain ⟨e, k⟩ := h
  rw [e] at u
  unfold Access.MayUse
  cases c : a.span with
  | none => exact u.1
  | some l =>
    obtain ⟨st', sz, at', _⟩ := k l c
    exact ⟨u.1.trans st'.symm, by rw [← at']; exact u.2.1, by rw [← at', sz]; exact u.2.2⟩

theorem traced_frame {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    z.mem.access = x.mem.access ∧ (∀ w q, (w, q) ∉ outputs A → z.regs w q = x.regs w q) ∧
      ∀ s S, Shown s S t → ∀ st b, (∀ a ∈ S, a.writes = true → ¬ a.MayUse s st b) → z.mem.bytes st b = x.mem.bytes st b := by
  induction h with
  | nil x => exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  | @pure i B x z s' n t e _ ih =>
    obtain ⟨p, q, r⟩ := ih
    refine ⟨p, fun w d no => ?_, r⟩
    simp only [outputs, List.flatMap_cons, MemoryInst.writes, List.mem_append, not_or] at no
    rw [q w d no.2]
    have ne : ¬ (w = i.def.1 ∧ d = i.def.2) := fun ⟨a, b⟩ => no.1 (by rw [a, b]; simp)
    cases i with
    | det i =>
      simp only [ChoiceInst.run, Inst.exec] at e
      split at e
      · cases e
      · cases e; exact Regs.set_other _ _ _ _ _ _ ne
    | pick | freeze | anyext | use | call | call₂ | call₃ => cases e; exact Regs.set_other _ _ _ _ _ _ ne
  | @access e B x y z a t r c _ ih =>
    obtain ⟨p, q, f⟩ := ih
    obtain ⟨wr, st', a', n', foot, acc, hr, hb⟩ := e.run_frame r
    simp only [MemoryEffect.footprint, c, Option.map_some, Option.some.injEq, Prod.mk.injEq] at foot
    obtain ⟨rfl, rfl, rfl, rfl⟩ := foot
    refine ⟨p.trans acc, fun w d no => ?_, fun s S sh st b no => ?_⟩
    · simp only [outputs, List.flatMap_cons, MemoryInst.writes, List.mem_append, not_or] at no
      rw [q w d no.2]
      refine hr w d fun ⟨k, u, v⟩ => no.1 ?_
      have : e.kind = .load := by simpa using k
      simp [this, u, v]
    · cases sh with
      | @cons a₀ _ S _ here rest =>
        rw [f s S rest st b fun a₁ m => no a₁ (.tail _ m)]
        refine hb st b fun ⟨k, u⟩ => no a₀ (.head _) ?_ (here.uses u)
        have := here.1
        dsimp only at this
        unfold Access.writes
        rw [← this]
        exact k

/-- **Frame condition.** -/
theorem region_frame {A : List MemoryInst} {x z : World} (h : MemoryRuns A x (some z)) :
    z.mem.access = x.mem.access ∧ (∀ w q, (w, q) ∉ outputs A → z.regs w q = x.regs w q) ∧
      ∀ st b, (∀ a ∈ accesses A, a.writes = true → ¬ a.MayUse x.regs st b) → z.mem.bytes st b = x.mem.bytes st b := by
  obtain ⟨t, h⟩ := h.accessed
  obtain ⟨p, q, r⟩ := traced_frame h
  exact ⟨p, q, r _ _ (accesses_shown h)⟩

theorem traced_reads {A : List MemoryInst} {x z : World} {t : List (MemoryEffect × Nat)} (h : Traced A x z t) :
    ∀ {m : MemoryState} {s : Regs} {S : List Access}, m.access = x.mem.access → Shown s S t →
      (∀ a ∈ S, a.writes = false → ∀ st b, a.MayUse s st b → x.mem.bytes st b = m.bytes st b) →
      ∃ m', Traced A ⟨x.regs, m⟩ ⟨z.regs, m'⟩ t ∧ ∀ st b, x.mem.bytes st b = m.bytes st b → z.mem.bytes st b = m'.bytes st b := by
  induction h with
  | nil x => intro m _ _ _ _ _; exact ⟨m, .nil _, fun _ _ e => e⟩
  | @pure i B x z s' n t e _ ih =>
    intro m s S acc sh same
    obtain ⟨m', k, r⟩ := ih acc sh same
    exact ⟨m', .pure (n := n) e k, r⟩
  | @access e B x y z a t r c _ ih =>
    intro m s S acc sh same
    cases sh with
    | @cons a₀ _ S _ here rest =>
      have al : ∀ l, m.allows l e.place.view a e.size = x.mem.allows l e.place.view a e.size := fun l => by
        unfold MemoryState.allows; rw [acc]
      have eff : e = a₀.effect := here.1
      cases k : e.kind with
      | load =>
        obtain ⟨a', c', perm, hm, hr⟩ := e.run_load k r
        rw [c] at c'
        cases c'
        have run : e.run ⟨x.regs, m⟩ = some ⟨y.regs, m⟩ := by
          have lv : e.level = 1 := by simp [MemoryEffect.level, k]
          have cong : x.mem.load e.place.store a e.size e.big e.w = m.load e.place.store a e.size e.big e.w :=
            MemoryState.load_congr fun i hi => same a₀ (.head _) (by simp [Access.writes, ← eff, k]) _ _
              (here.uses ⟨rfl, Nat.le_add_right _ _, by show a + i < a + e.size; omega⟩)
          simp only [MemoryEffect.run, c, lv, al, perm, k, ite_true, hr, cong]
        obtain ⟨m', tr, g⟩ := ih (m := m) (s := s) (S := S) (by rw [hm]; exact acc) rest
          fun a₁ mem w st b u => by rw [hm]; exact same a₁ (.tail _ mem) w st b u
        exact ⟨m', .access run c tr, fun st b e' => g st b (by rw [hm]; exact e')⟩
      | store =>
        obtain ⟨a', c', perm, hr, hm⟩ := e.run_store k r
        rw [c] at c'
        cases c'
        have run : e.run ⟨x.regs, m⟩ = some ⟨y.regs, m.store e.place.store a e.size e.big (x.regs e.w e.reg)⟩ := by
          have lv : e.level = 2 := by simp [MemoryEffect.level, k]
          simp only [MemoryEffect.run, c, lv, al, perm, k, ite_true, hr]
        have eq : ∀ st b, x.mem.bytes st b = m.bytes st b →
            y.mem.bytes st b = (m.store e.place.store a e.size e.big (x.regs e.w e.reg)).bytes st b := fun st b e' => by
          rw [hm]; simp only [MemoryState.store]; split <;> first | rfl | exact e'
        obtain ⟨m', tr, g⟩ := ih (m := m.store e.place.store a e.size e.big (x.regs e.w e.reg)) (s := s) (S := S)
          (by rw [hm]; exact acc) rest fun a₁ mem w st b u => eq st b (same a₁ (.tail _ mem) w st b u)
        exact ⟨m', .access run c tr, fun st b e' => g st b (eq st b e')⟩
      | copy | move | fill =>
        unfold MemoryEffect.run at r
        rw [c] at r
        simp [k] at r

/-- **Reads.** If two memories agree on each range that the region reads, each execution with the one is an execution with the
    other, with the same accesses and the same registers. A byte that was equal stays equal. -/
theorem region_reads {A : List MemoryInst} {x z : World} {m : MemoryState} (h : MemoryRuns A x (some z))
    (acc : m.access = x.mem.access)
    (same : ∀ a ∈ accesses A, a.writes = false → ∀ st b, a.MayUse x.regs st b → x.mem.bytes st b = m.bytes st b) :
    ∃ m', MemoryRuns A ⟨x.regs, m⟩ (some ⟨z.regs, m'⟩) ∧ ∀ st b, x.mem.bytes st b = m.bytes st b → z.mem.bytes st b = m'.bytes st b := by
  obtain ⟨t, h⟩ := h.accessed
  obtain ⟨m', k, g⟩ := traced_reads h acc (accesses_shown h) same
  exact ⟨m', k.runs, g⟩

/-! ## Order -/

/-- The first access must stay before the second one: one of them writes, and nothing shows that their ranges are apart. -/
def Access.before (a b : Access) : Bool := (a.writes || b.writes) &&
  match a.span, b.span with
  | some l, some d => !l.apart d
  | none, _ | _, none => a.effect.place.store == b.effect.place.store

/-- **Order.** Two accesses of one execution without this relation both read, or no byte is in both. -/
theorem order_sound {a b : Access} {s : Regs} {p q : MemoryEffect × Nat} (ha : a.Shows s p) (hb : b.Shows s q)
    (no : a.before b = false) : (a.writes = false ∧ b.writes = false) ∨
      ∀ st c, st = p.1.place.store ∧ p.2 ≤ c ∧ c < p.2 + p.1.size → st = q.1.place.store ∧ q.2 ≤ c ∧ c < q.2 + q.1.size → False := by
  simp only [Access.before, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at no
  rcases no with no | no
  · exact .inl no
  · refine .inr fun st c u v => ?_
    have x := ha.uses u
    have y := hb.uses v
    have store : a.effect.place.store = b.effect.place.store := by rw [← ha.1, ← hb.1]; exact u.1.symm.trans v.1
    unfold Access.MayUse at x y
    split at no
    · rename_i l d el ed
      rw [el] at x
      rw [ed] at y
      exact l.apart_sound (by simpa using no) s x y
    · simp [store] at no
    · simp [store] at no

/-! ## The rule -/

/-- No write of the region can use a byte of the range. -/
def untouched (S : List Access) (d : Span) : Bool := S.all fun a => !a.writes ||
  match a.span with
  | some l => l.apart d
  | none => a.effect.place.store != d.store

/-- The same range from the root of its root. The other rules name each range so. -/
def Span.through (fs : List RegFact) (l : Span) : Span :=
  match l.root with
  | none => l
  | some (w, q) =>
    match resolve fs w q with
    | (some p, k) => { l with root := some (w, p), off := k + l.off }
    | (none, k) => { l with root := none, off := (k + l.off) % 2 ^ w }

def Access.through (fs : List RegFact) (a : Access) : Access := { a with span := a.span.map (Span.through fs) }

theorem Access.Shows.through {fs : List RegFact} {s : Regs} (h : ∀ f ∈ fs, f.Holds s) {a : Access} {p : MemoryEffect × Nat}
    (k : a.Shows s p) : (a.through fs).Shows s p := by
  refine ⟨k.1, fun l e => ?_⟩
  obtain ⟨d, ed, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨st, sz, at', fits, good⟩ := k.2 d ed
  unfold Span.through
  cases r : d.root with
  | none => exact ⟨st, sz, at', fits, good⟩
  | some x =>
    obtain ⟨w, q⟩ := x
    have v := resolve_spec h w q
    have ne := good w q r
    have f := fits w q r
    dsimp only
    split
    · rename_i p' k' e'
      rw [e'] at v
      have v : s w q = plus (s w p') k' := v
      cases c : s w p' with
      | poison => rw [c] at v; exact absurd v ne
      | val b =>
        rw [c] at v
        have same : ({ d with root := some (w, p'), off := k' + d.off } : Span).at s = d.at s := by
          simp only [Span.at, r, v, c, plus, num, BitVec.toNat_add, BitVec.toNat_ofNat]
          simp [Nat.add_assoc]
        refine ⟨st, sz, at'.trans same.symm, fun w' q' e2 => ?_, fun w' q' e2 => ?_⟩
        · cases e2; rw [same]; exact f
        · cases e2; rw [c]; simp
    · rename_i k' e'
      rw [e'] at v
      have v : s w q = constVal w k' := v
      have same : ({ d with root := none, off := (k' + d.off) % 2 ^ w } : Span).at s = d.at s := by
        simp only [Span.at, r, v, constVal, num, BitVec.toNat_ofNat]
        simp
      exact ⟨st, sz, at'.trans same.symm, fun _ _ e2 => (nomatch e2), fun _ _ e2 => (nomatch e2)⟩

theorem Shown.through {fs : List RegFact} {s : Regs} (h : ∀ f ∈ fs, f.Holds s) {S : List Access} {t : List (MemoryEffect × Nat)}
    (k : Shown s S t) : Shown s (S.map (Access.through fs)) t := by
  induction k with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.through h) ih

/-- The relation of the memories after the region ran on the old side alone. Only the summary describes the region. -/
def MemRel.region (J : MemRel) (S : List Access) (xs : List (Nat × Nat)) : MemRel :=
  { J with
    held := J.held.filter fun h => untouched S h.span
    parts := J.parts.filter fun p => untouched S p.span
    dirty := (S.filter Access.writes).filterMap Access.span ++ J.dirty
    lost := ((S.filter fun a : Access => a.writes && a.span.isNone).map fun a : Access => a.effect.place.store) ++ J.lost }.leave xs

theorem untouched_sound {S : List Access} {d : Span} (h : untouched S d = true) {s : Regs} {b : Nat} (has : d.Has s d.store b) :
    ∀ a ∈ S, a.writes = true → ¬ a.MayUse s d.store b := by
  intro a m w u
  simp only [untouched, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h a m with k | k
  · rw [k] at w; cases w
  · unfold Access.MayUse at u
    split at k
    · rename_i l e
      rw [e] at u
      exact l.apart_sound k s u has
    · rename_i e
      rw [e] at u
      simp only [bne_iff_ne, ne_eq] at k
      exact k u.symm

theorem MemRel.Holds.region {J : MemRel} {x z : World} {mn : MemoryState} {A : List MemoryInst} (h : J.Holds x.regs x.mem mn)
    (run : MemoryRuns A x (some z)) :
    (J.region ((accesses A).map (Access.through J.facts)) (outputs A)).Holds z.regs z.mem mn := by
  obtain ⟨t, tr⟩ := run.accessed
  obtain ⟨acc, regs, frame⟩ := traced_frame tr
  have frame := frame _ _ ((accesses_shown tr).through h.facts)
  generalize (accesses A).map (Access.through J.facts) = S at *
  refine MemRel.Holds.leave (s := x.regs) ?_ (outputs A) regs
  have stays : ∀ (d : Span), untouched S d = true → ∀ i, i < d.size →
      z.mem.bytes d.store (d.at x.regs + i) = x.mem.bytes d.store (d.at x.regs + i) := fun d sp i hi =>
    frame _ _ (untouched_sound sp ⟨rfl, Nat.le_add_right _ _, by omega⟩)
  refine ⟨⟨h.access.1.trans acc.symm, acc ▸ h.access.2⟩, h.facts, fun k m => ?_, fun st b no clean => ?_, fun e m => ?_, h.defs, h.bits, fun p m => ?_,
    h.aparts⟩
  · obtain ⟨m, sp⟩ := List.mem_filter.1 m
    obtain ⟨l, e⟩ := h.held k m
    refine ⟨?_, fun ex i hi => (stays _ sp i hi).trans (e ex i hi)⟩
    rw [← l]
    exact MemoryState.load_congr (stays _ sp)
  · simp only [List.mem_append, List.mem_map, List.mem_filter, not_or, not_exists, not_and, Bool.and_eq_true, and_imp] at no
    rw [frame st b fun a m w u => ?_]
    · exact h.bytes st b no.2 fun d m => clean d (List.mem_append_right _ m)
    · unfold Access.MayUse at u
      cases c : a.span with
      | none => rw [c] at u; exact no.1 a m w (by simp [c]) u.symm
      | some l =>
        rw [c] at u
        exact clean l (List.mem_append_left _ (List.mem_filterMap.2 ⟨a, List.mem_filter.2 ⟨m, w⟩, c⟩)) u
  · obtain ⟨a, c, al⟩ := h.done e m
    exact ⟨a, c, by unfold MemoryState.allows at al ⊢; rw [acc]; exact al⟩
  · obtain ⟨m, sp⟩ := List.mem_filter.1 m
    obtain ⟨f, b⟩ := h.parts p m
    exact ⟨f, fun i ki hi => (stays _ sp i hi).trans (b i ki hi)⟩

/-- **Only the old side runs**, through a complete region. The effect on the memory comes from the summary, with each write
    and with a complete store for each unknown range. -/
theorem MemorySim.region {D D' : Rel} {J J' : MemRel} {A : List MemoryInst}
    (ok : (frameOK D (outputs A) [] [] [] [] D' &&
      (J.region ((accesses A).map (Access.through J.facts)) (outputs A)).implies J') = true) :
    MemorySim D J A [] D' J' := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨fo, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  obtain ⟨r, old⟩ := MemoryRuns.total A ⟨so, mo⟩
  cases r with
  | none => exact .inl old
  | some z =>
    refine .inr ⟨z, _, old, rfl, ?_, (hj.region old).weaken im⟩
    exact hd.frame fo (region_frame old).2.1 (fun _ _ _ => rfl) (by simp) (by simp) (by simp)

/-! ## The summary of a function -/

/-- The edges: `(target, condition, value, PHIs)`. A jump without a condition has `none`. -/
def Jump.guards : Jump → List (Nat × Option (Nat × Bool) × List Inst)
  | .br t p => [(t, none, p)]
  | .brcond c t p f p' => [(t, some (c, true), p), (f, some (c, false), p')]
  | .ret _ _ => []

/-- A register with its root. `null` means that no root is known. -/
def rootJson (w q : Nat) (r : Option (Option Nat × Nat)) : List (String × Json) := [("reg", toJson [w, q]), ("root", match r with
  | none => Json.null
  | some (p, k) => Json.mkObj [("base", match p with | none => Json.null | some p => toJson [w, p]), ("off", toJson k)])]

def Span.json (l : Span) : Json := Json.mkObj [("store", toJson l.store), ("root", match l.root with
  | none => Json.null
  | some (w, q) => toJson [w, q]), ("off", toJson l.off), ("size", toJson l.size)]

/-- The accesses with the positions that must stay before each one. `observed` says if the caller can see the store at the
    return (`MemoryContract.observes`), and `origin` is the number of the MIR instruction. -/
def orderedAccesses (C : MemoryContract) : List Access → List Access → List Json
  | _, [] => []
  | done, a :: S => Json.mkObj [("at", toJson a.pos), ("write", toJson a.writes), ("store", toJson a.effect.place.store),
      ("size", toJson a.effect.size), ("align", toJson a.effect.align), ("origin", toJson a.effect.origin),
      ("observed", toJson (C.observes a.effect.place.store)),
      ("range", match a.span with | none => Json.null | some l => l.json), ("needs", toJson a.deps),
      ("after", toJson ((done.filter fun d => d.before a).map Access.pos))] :: orderedAccesses C (done ++ [a]) S

def MemoryProgram.summary (p : MemoryProgram) (C : MemoryContract) : Json := toJson (p.blocks.map fun b =>
  let last := scanEnd 0 [] [] b.insts
  Json.mkObj [("accesses", toJson (orderedAccesses C [] (accesses b.insts))),
    ("outputs", toJson ((outputs b.insts).map fun x =>
      Json.mkObj (("needs", toJson (last.2.of (· == x))) :: rootJson x.1 x.2 (entryRoot last.1 x.1 x.2)))),
    ("edges", toJson (b.term.guards.map fun g => Json.mkObj [("to", toJson g.1),
      ("condition", toJson (g.2.1.map Prod.fst)), ("value", toJson (g.2.1.map Prod.snd)),
      ("moves", toJson (g.2.2.map fun i => Json.mkObj (rootJson i.w i.dst (i.e.root (entryRoot [])))))]))])

/-! ## A summary without a memory is not a result -/

/-- `%1 = load i8 %0`. -/
def oneLoad : List MemoryInst :=
  [.access { kind := .load, place := .space 0, aw := 64, addr := 0, size := 1, align := 1, w := 8, reg := 1 }]

/-- **The same registers give two results in two memories.** So no rule can use the result of a region again if only its
    registers are the same. The registers `s` have the address 16, which both memories allow. -/
theorem reads_matter : ∃ (s : Regs) (m m' : MemoryState) (z z' : World), m'.access = m.access ∧
    MemoryRuns oneLoad ⟨s, m⟩ (some z) ∧ MemoryRuns oneLoad ⟨s, m'⟩ (some z') ∧ z.regs 8 1 ≠ z'.regs 8 1 := by
  let s : Regs := fun w _ => .val (BitVec.ofNat w 16)
  let mem : BitVec 8 → MemoryState := fun b => { bytes := fun _ _ => .val b, access := fun _ _ => 2 }
  have run : ∀ b, MemoryRuns oneLoad ⟨s, mem b⟩ (some ⟨s.set 8 1 (.val b), mem b⟩) := by
    intro b
    refine .one (n := 0) ?_
    have l : (mem b).load 0 16 1 false 8 = .val b := by
      simp [MemoryState.load, joinBytes, mem]
    simp only [MemoryInst.run, MemoryEffect.run, MemoryEffect.cell, s]
    have c : (BitVec.ofNat 64 16).toNat = 16 := by decide
    simp only [c, MemoryEffect.level, MemoryState.allows, Place.view, Place.store]
    simp [l, mem]
  refine ⟨s, mem 0, mem 1, _, _, rfl, run 0, run 1, ?_⟩
  simp only [Regs.set_same]
  intro e
  cases e

end GMIR
