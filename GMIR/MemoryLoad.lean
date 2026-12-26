import GMIR.MemorySim

/-!
Loads that read fewer bits than their register, and the use of the bits that a load gives (Phase 2.8, B1 and B2).

**One semantics.** A load with an extension is `MemoryEffect.expand`: the load of the memory bytes into a new register,
which is an ordinary `MemoryEffect`, and then the extension of that register. `MemoryEffect.run` is the only definition that
reads memory. `expand_runs` states the complete meaning: the number of bytes is `size`, never the width of the
register, and for `Extension.any` each value of the high bits is a result.

**Rules.** The facts of `LoadFacts.lean` are facts about the value of one execution of a load. They hold as long as no
instruction writes the registers, and a store to the same address does not change them.

| Rule | Old | New | Use |
|---|---|---|---|
| `MemorySim.known` | nothing | operations | the new registers have the known bits of old registers |
| `MemorySim.narrow` | nothing | a load, operations | the old side has read more bytes at this address |
| `MemorySim.choose` | an extension without a rule | operations | the old side takes the high bits of the new value |

`choose` has no counterpart for the new side: a proof can not select high bits of the new side.
-/

namespace GMIR
open Lean RegionCore

/-! ## Extending loads -/

/-- The value of the register after the load of `x`. `c` gives the high bits if no rule fixes them. -/
def Extension.apply {v : Nat} (k : Extension) (w : Nat) (x : Value v) (c : BitVec w) : Value w :=
  match k with
  | .none => resizeVal false x
  | .any => anyext x c
  | .zero => resizeVal false x
  | .sign => resizeVal true x

/-- The two instructions of a load with an extension. `t` is a register that nothing else uses. -/
def MemoryEffect.expand (e : MemoryEffect) (t : Nat) : Option (List MemoryInst) :=
  let narrow := { e with w := 8 * e.size, reg := t, extend := .none }
  if e.kind = .load ∧ 8 * e.size < e.w ∧ narrow.supported = true then
    match e.extend with
    | .none => none
    | .any => some [.access narrow, .pure (.anyext (8 * e.size) e.w e.reg t)]
    | .zero => some [.access narrow, .pure (.det ⟨e.w, e.reg, .resize false (.input t : Expr (8 * e.size))⟩)]
    | .sign => some [.access narrow, .pure (.det ⟨e.w, e.reg, .resize true (.input t : Expr (8 * e.size))⟩)]
  else none

theorem MemoryEffect.cell_narrow (e : MemoryEffect) (w r : Nat) (k : Extension) (s : Regs) :
    ({ e with w := w, reg := r, extend := k } : MemoryEffect).cell s = e.cell s := by
  obtain ⟨_, p, aw, addr⟩ := e
  simp only [MemoryEffect.cell]
  cases s aw addr with
  | poison => rfl
  | val a =>
    cases p with
    | space n => rfl
    | frame k b =>
      dsimp only
      cases s aw b <;> rfl

/-- **The meaning of an extending load.** It has undefined behavior exactly if the load of `size` bytes has. Each other
    result has the extension of these bytes in the register, for some choice, and the same memory. Each choice is a result. -/
theorem MemoryEffect.expand_runs {e : MemoryEffect} {t : Nat} {A : List MemoryInst} (h : e.expand t = some A) (x : World)
    (r : Option World) :
    MemoryRuns A x r ↔
      match e.cell x.regs with
      | none => r = none
      | some a =>
        if x.mem.allows 1 e.place.view a e.size = true then
          ∃ n, r = some ⟨(x.regs.set (8 * e.size) t (x.mem.load e.place.store a e.size e.big (8 * e.size))).set e.w e.reg
            (e.extend.apply e.w (x.mem.load e.place.store a e.size e.big (8 * e.size)) (BitVec.ofNat e.w n)), x.mem⟩
        else r = none := by
  unfold MemoryEffect.expand at h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨kind, _, _⟩ := ok
    generalize en : ({ e with w := 8 * e.size, reg := t, extend := .none } : MemoryEffect) = narrow at h
    have rn : narrow.run x = match e.cell x.regs with
        | none => none
        | some a => if x.mem.allows 1 e.place.view a e.size = true then
            some ⟨x.regs.set (8 * e.size) t (x.mem.load e.place.store a e.size e.big (8 * e.size)), x.mem⟩ else none := by
      subst en
      unfold MemoryEffect.run
      rw [MemoryEffect.cell_narrow]
      cases e.cell x.regs with
      | none => rfl
      | some a => simp only [kind, MemoryEffect.level, ite_true]
    have two : ∀ (i : ChoiceInst), A = [.access narrow, .pure i] →
        (∀ s n, i.run s n = some (s.set e.w e.reg (e.extend.apply e.w (s (8 * e.size) t) (BitVec.ofNat e.w n)))) →
        (MemoryRuns A x r ↔ match narrow.run x with
          | none => r = none
          | some y => ∃ n, r = some ⟨y.regs.set e.w e.reg (e.extend.apply e.w (y.regs (8 * e.size) t) (BitVec.ofNat e.w n)), y.mem⟩) := by
      intro i ea run
      subst ea
      constructor
      · intro m
        cases m with
        | trap e' =>
          have e' : narrow.run x = none := e'
          rw [e']
        | @cons _ _ _ y _ _ e' rest =>
          have e' : narrow.run x = some y := e'
          rw [e']
          obtain ⟨n, g⟩ := rest.single
          have g : (i.run y.regs n).map (fun s => (⟨s, y.mem⟩ : World)) = r := g
          rw [run] at g
          exact ⟨n, g.symm⟩
      · intro m
        cases e' : narrow.run x with
        | none => rw [e'] at m; subst m; exact .trap (n := 0) e'
        | some y =>
          rw [e'] at m
          obtain ⟨n, rfl⟩ := m
          refine .cons (n := 0) (y := y) e' (MemoryRuns.one (n := n) ?_)
          show (i.run y.regs n).map _ = _
          rw [run]; rfl
    have main : MemoryRuns A x r ↔ match narrow.run x with
          | none => r = none
          | some y => ∃ n, r = some ⟨y.regs.set e.w e.reg (e.extend.apply e.w (y.regs (8 * e.size) t) (BitVec.ofNat e.w n)), y.mem⟩ := by
      cases k : e.extend with
      | none => rw [k] at h; cases h
      | any => rw [k] at h two; cases h; exact two _ rfl fun s n => rfl
      | zero | sign =>
        rw [k] at h two; cases h
        exact two _ rfl fun s n => by
          simp [ChoiceInst.run, Inst.exec, Expr.traps, Expr.eval, Regs.env, Extension.apply]
    rw [main, rn]
    cases e.cell x.regs with
    | none => exact Iff.rfl
    | some a =>
      dsimp only
      by_cases p : x.mem.allows 1 e.place.view a e.size = true
      · simp only [p, ite_true, Regs.set_same]
      · simp only [p, ite_false, Bool.false_eq_true]
  · cases h

/-! ## The accesses of a program

A program has the load of the memory bytes and the extension as two instructions. The evidence also lists each access as MIR
states it, with the register and the extension of the instruction. `MemoryProgram.states` compares the two: each access of the
program is a listed effect, or it is the load of `expand` and the next instruction is its extension. No access of the program is
outside the list, and no listed effect is outside the program. -/

/-- `n` and `i` are the two instructions of `e.expand t`. -/
def MemoryEffect.isExpand (e : MemoryEffect) (t : Nat) (n : MemoryEffect) (i : MemoryInst) : Bool :=
  match e.expand t, i with
  | some [.access n', .pure (.anyext v w d a)], .pure (.anyext v' w' d' a') => n' == n && (v, w, d, a) == (v', w', d', a')
  | some [.access n', .pure (.det j)], .pure (.det j') => n' == n && j == j'
  | _, _ => false

theorem MemoryEffect.isExpand_sound {e n : MemoryEffect} {t : Nat} {i : MemoryInst} (h : e.isExpand t n i = true) :
    e.expand t = some [.access n, i] := by
  unfold MemoryEffect.isExpand at h
  split at h
  · rename_i eq
    simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact eq
  · rename_i eq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact eq
  · cases h

/-- `l` has the accesses of the instructions `A` in their order, each with the register that its load of the bytes writes. -/
def statesList : List MemoryInst → List (MemoryEffect × Nat) → Bool
  | [], l => l.isEmpty
  | .pure _ :: A, l => statesList A l
  | .access _ :: _, [] => false
  | .access n :: A, x :: l =>
    (if x.1.extend = .none then x.1 == n else
      match A with
      | [] => false
      | i :: _ => x.1.isExpand x.2 n i) && statesList A l

/-- **Each access of the program is listed.** -/
theorem statesList_access : ∀ {A : List MemoryInst} {l : List (MemoryEffect × Nat)}, statesList A l = true →
    ∀ n, .access n ∈ A → ∃ x ∈ l, x.1 = n ∧ n.extend = .none ∨ ∃ i, x.1.expand x.2 = some [.access n, i]
  | [], _, _, n, m => by cases m
  | .pure i :: A, l, h, n, m => by
    rcases List.mem_cons.1 m with e | m
    · cases e
    · exact statesList_access (A := A) h n m
  | .access _ :: _, [], h, _, _ => by cases h
  | .access k :: A, x :: l, h, n, m => by
    simp only [statesList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with e | m
    · cases e
      refine ⟨x, .head _, ?_⟩
      have h := h.1
      split at h
      · rename_i plain
        have e := beq_iff_eq.1 h
        exact .inl ⟨e, e ▸ plain⟩
      · split at h
        · cases h
        · exact .inr ⟨_, MemoryEffect.isExpand_sound h⟩
    · obtain ⟨y, my, r⟩ := statesList_access h.2 n m
      exact ⟨y, .tail _ my, r⟩

/-- **Each listed effect is in the program**: as one instruction, or as the complete expansion. -/
theorem statesList_effect : ∀ {A : List MemoryInst} {l : List (MemoryEffect × Nat)}, statesList A l = true →
    ∀ x ∈ l, ∃ X B Y, A = X ++ B ++ Y ∧ (x.1.extend = .none ∧ B = [.access x.1] ∨ x.1.expand x.2 = some B)
  | [], l, h, x, m => by
    cases l with
    | nil => cases m
    | cons => cases h
  | .pure i :: A, l, h, x, m => by
    obtain ⟨X, B, Y, e, r⟩ := statesList_effect (A := A) h x m
    exact ⟨.pure i :: X, B, Y, by rw [e]; rfl, r⟩
  | .access _ :: _, [], h, _, _ => by cases h
  | .access k :: A, y :: l, h, x, m => by
    simp only [statesList, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with e | m
    · subst e
      have h := h.1
      split at h
      · rename_i plain
        cases beq_iff_eq.1 h
        exact ⟨[], [.access x.1], A, rfl, .inl ⟨plain, rfl⟩⟩
      · split at h
        · cases h
        · rename_i i rest _
          exact ⟨[], [.access k, i], rest, rfl, .inr (MemoryEffect.isExpand_sound h)⟩
    · obtain ⟨X, B, Y, e, r⟩ := statesList_effect h.2 x m
      exact ⟨.access k :: X, B, Y, by rw [e]; rfl, r⟩

def statesBlocks : List MemoryBlock → List (List (MemoryEffect × Nat)) → Bool
  | [], [] => true
  | b :: bs, l :: ls => statesList b.insts l && statesBlocks bs ls
  | _, _ => false

/-- The accesses of each block are the listed ones. -/
def MemoryProgram.states (p : MemoryProgram) (l : List (List (MemoryEffect × Nat))) : Bool := statesBlocks p.blocks l

/-- The listed effects for the report, without the added registers. -/
def statedJson (l : List (List (MemoryEffect × Nat))) : Json :=
  toJson (l.map fun b => b.map fun x => x.1.json)

/-! ## Facts of the new side -/

/-- The fact of a new register: the fact of an old register that it stands for. Only facts about the root `r` count. -/
def seed (D : Rel) (rows : List Row) (r : Option (Nat × Nat)) (w y : Nat) : Option Fact :=
  D.pairs.findSome? fun p =>
    if p.1 = w ∧ p.2.2 = y ∧ ((rowFact rows w p.2.1).root = none ∨ (rowFact rows w p.2.1).root = r) then
      some (rowFact rows w p.2.1) else none

theorem seed_sound {D : Rel} {rows : List Row} {so sn : Regs} (hd : D.Holds so sn) (hr : ∀ r ∈ rows, r.Holds so)
    {r : Option (Nat × Nat)} (live : (Fact.mk r []).source so ≠ none) {w y : Nat} {f : Fact}
    (e : seed D rows r w y = some f) : f.Of so (sn w y) := by
  obtain ⟨⟨v, a, b⟩, m, h⟩ := List.exists_of_findSome?_eq_some e
  dsimp only at h
  split at h
  · rename_i c
    cases h
    obtain ⟨rfl, rfl, root⟩ := c
    have o := rowFact_spec hr v a
    have rel := hd.pairs _ _ _ m
    have src : (rowFact rows v a).source so ≠ none := by
      rcases root with q | q
      · simp [Fact.source, q]
      · intro z
        refine live ?_
        rw [← z]
        simp only [Fact.source, q]
    have val : so v a ≠ .poison := by
      intro z
      unfold Fact.Of at o
      cases c : (rowFact rows v a).source so with
      | none => exact src c
      | some s =>
        rw [c] at o
        obtain ⟨b, eb, _⟩ := o
        rw [z] at eb
        cases eb
    rcases refines_iff.1 rel with p | p
    · exact absurd p val
    · rw [← p]; exact o
  · cases h

/-- The new register `o.2.2` has the known bits of the old register `o.2.1`. -/
def knownOut (J : MemRel) (look : Option (Nat × Nat) → Nat → Nat → Option Fact) (B : List ChoiceInst)
    (o : Nat × Nat × Nat) : Bool :=
  let f := rowFact J.bits o.1 o.2.1
  match factsAfter B (look f.root) o.1 o.2.2 with
  | none => false
  | some g => f.same g o.1

theorem Fact.Of.dead {f : Fact} {s : Regs} {w : Nat} {x : Value w} (h : f.Of s x)
    (z : (Fact.mk f.root []).source s = none) : x = .poison := by
  have e : f.source s = none := by rw [← z]; rfl
  unfold Fact.Of at h
  rw [e] at h
  exact h

theorem knownOut_sound {J : MemRel} {look : Option (Nat × Nat) → Nat → Nat → Option Fact} {B : List ChoiceInst}
    {o : Nat × Nat × Nat} (ok : knownOut J look B o = true) {so t u : Regs} (hr : ∀ r ∈ J.bits, r.Holds so)
    (sound : ∀ r, (Fact.mk r []).source so ≠ none → ∀ w q f, look r w q = some f → f.Of so (t w q))
    (run : GMIR.Runs B t (some u)) : GMIR.Refines (so o.1 o.2.1) (u o.1 o.2.2) := by
  unfold knownOut at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i g eg
    have f := rowFact_spec hr o.1 o.2.1
    by_cases z : (Fact.mk (rowFact J.bits o.1 o.2.1).root []).source so = none
    · rw [f.dead z]; exact True.intro
    · exact Fact.same_refines ok f (factsAfter_sound (sound _ z) run _ _ _ eg)

/-! ## Rules -/

/-- **Only the new side computes**, and the kernel compares known bits. The old registers of `outs` have these bits already.
    Without instructions, an old register that is equal to a related one becomes related. -/
theorem MemorySim.known {D D' : Rel} {J J' : MemRel} {B : List ChoiceInst} (outs : List (Nat × Nat × Nat))
    (ok : (totalList B && outs.all (knownOut J (seed D J.bits) B) && frameOK D [] (B.map ChoiceInst.def) outs [] [] D' &&
      J.implies J') = true) : MemorySim D J [] (B.map .pure) D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨safe, sums⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 run
  obtain ⟨tn, rfl⟩ := totalList_runs safe rb
  refine .inr ⟨⟨so, mo⟩, ⟨tn, mn⟩, .nil _, rfl, ?_, hj.weaken im⟩
  refine hd.frame fo (fun _ _ _ => rfl) (fun w i no => rb.keep no) (fun w a b mem => ?_) (by simp) (by simp)
  exact knownOut_sound (sums _ mem) hj.bits (fun r live w q f e => seed_sound hd hj.bits live e) rb

/-- The bits at the lowest addresses of an old value that the memory holds. -/
def narrowLook (D : Rel) (J : MemRel) (g en : MemoryEffect) (v : Nat) (r : Option (Nat × Nat)) (w q : Nat) : Option Fact :=
  if w = en.w ∧ q = en.reg then
    if (rowFact J.bits g.w v).root = none ∨ (rowFact J.bits g.w v).root = r then
      some (.make (rowFact J.bits g.w v).root w fun i => (rowFact J.bits g.w v).bit (i + if g.big then g.w - en.w else 0)) else none
  else seed D J.bits r w q

theorem joinBytes_prefix : ∀ {A B : List (Value 8)} {N : Nat}, joinBytes (A ++ B) = some N →
    joinBytes A = some (N % 256 ^ A.length)
  | [], _, N, _ => by simp [joinBytes, Nat.mod_one]
  | b :: A, B, N, h => by
    rw [List.cons_append, joinBytes] at h
    cases e : joinBytes (A ++ B) with
    | none => rw [e] at h; cases h
    | some M =>
      rw [e] at h
      have ih := joinBytes_prefix e
      cases b with
      | poison => cases h
      | val x =>
        simp only [Option.some.injEq] at h
        rw [joinBytes, ih]
        simp only [Option.some.injEq, List.length_cons]
        subst h
        have lt := x.isLt
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ A.length) 256, Nat.mod_mul]
        have a : (x.toNat + 256 * M) % 256 = x.toNat := by omega
        have b : (x.toNat + 256 * M) / 256 = M := by omega
        rw [a, b]

/-- A shorter little-endian load at the same address gives the low bits. -/
theorem MemoryState.load_prefix {m : MemoryState} {st a n k w u : Nat} {x : BitVec w} (h : m.load st a n false w = .val x)
    (le : k ≤ n) (hw : w = 8 * n) (hu : u = 8 * k) :
    ∃ y : BitVec u, m.load st a k false u = .val y ∧ ∀ i, i < u → y.getLsbD i = x.getLsbD i := by
  unfold MemoryState.load at h ⊢
  simp only [slot, Bool.false_eq_true, ite_false] at h ⊢
  have split' : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    rw [← List.range_add, show k + (n - k) = n by omega]
  rw [split', List.map_append] at h
  split at h
  · cases h
  · rename_i N e
    cases h
    have p := joinBytes_prefix e
    simp only [List.length_map, List.length_range] at p
    rw [p]
    refine ⟨_, rfl, fun i hi => ?_⟩
    have pw : (256 : Nat) ^ k = 2 ^ u := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, hu]
    simp only [BitVec.getLsbD_ofNat, pw, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
      show i < w by omega]

/-- Discarding a prefix of the significance-ordered bytes divides the value
    by the corresponding power of 256. -/
theorem joinBytes_suffix : ∀ {A B : List (Value 8)} {N : Nat}, joinBytes (A ++ B) = some N →
    joinBytes B = some (N / 256 ^ A.length)
  | [], _, _, h => by simpa using h
  | b :: A, B, N, h => by
    rw [List.cons_append, joinBytes] at h
    cases e : joinBytes (A ++ B) with
    | none => rw [e] at h; cases h
    | some M =>
      rw [e] at h
      cases b with
      | poison => cases h
      | val x =>
        simp only [Option.some.injEq] at h
        subst N
        have lt := x.isLt
        rw [List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
            show (x.toNat + 256 * M) / 256 = M by omega]
        exact joinBytes_suffix e

/-- At the same address a shorter big-endian load observes the high bits. -/
theorem MemoryState.load_prefix_order {m : MemoryState} {st a n k w u : Nat} {big : Bool} {x : BitVec w}
    (h : m.load st a n big w = .val x) (le : k ≤ n) (hw : w = 8 * n) (hu : u = 8 * k) :
    ∃ y : BitVec u, m.load st a k big u = .val y ∧
      ∀ i, i < u → y.getLsbD i = x.getLsbD (i + if big then w - u else 0) := by
  cases big
  · simpa using MemoryState.load_prefix h le hw hu
  unfold MemoryState.load at h ⊢
  have split' : List.range n = List.range (n - k) ++ (List.range k).map (n - k + ·) := by
    rw [← List.range_add, Nat.sub_add_cancel le]
  rw [split', List.map_append, List.map_map] at h
  have eq : (fun i => m.bytes st (a + slot true n (n - k + i))) =
      (fun i => m.bytes st (a + slot true k i)) := by
    funext i
    have e : slot true n (n - k + i) = slot true k i := by simp [slot]; omega
    rw [e]
  simp only [Function.comp_def, eq] at h
  split at h
  · cases h
  · rename_i N e
    cases h
    have p := joinBytes_suffix e
    simp only [List.length_map, List.length_range] at p
    rw [p]
    refine ⟨_, rfl, fun i hi => ?_⟩
    have pw : (256 : Nat) ^ (n - k) = 2 ^ (w - u) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_sub, hw, hu]
    simp only [BitVec.getLsbD_ofNat, pw, Nat.testBit_div_two_pow, hi, decide_true, Bool.true_and,
      ite_true, show i + (w - u) < w by omega]

/-- **Only the new side loads, and it reads fewer bytes** than the load `g` of the old side, which has the same address.
    The old memory still holds the register `v` there. The narrow value has the corresponding bits of `v`, and it can be
    defined although `v` is poison. The new side does not read a byte that the old side has not read. -/
theorem MemorySim.narrow {D D' : Rel} {J J' : MemRel} {g en : MemoryEffect} {v : Nat} {B : List ChoiceInst}
    (outs : List (Nat × Nat × Nat))
    (ok : (en.kind == .load && decide (g ∈ J.done) && g.aw == en.aw && D.related g.aw g.addr en.addr &&
      g.align % en.align == 0 && decide (en.size ≤ g.size) && g.big == en.big && g.w == 8 * g.size && en.w == 8 * en.size &&
      (match g.place, en.place with
        | .space n, .space m => n == m
        | .frame k b, .frame j c => k == j && D.related g.aw b c
        | _, _ => false) &&
      J.clean g &&
      (J.held.any fun h => some h.span == g.locate J.facts && h.big == g.big && h.w == g.w && h.v == v) &&
      totalList B && outs.all (knownOut J (narrowLook D J g en v) B) &&
      frameOK D [] ((en.w, en.reg) :: B.map ChoiceInst.def) outs [] [] D' && J.implies J') = true) :
    MemorySim D J [] (.access en :: B.map .pure) D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨kn, gm⟩, ea⟩, ra⟩, al⟩, le⟩, bg⟩, wg⟩, wn⟩, pl⟩, cl⟩, ⟨hs, hb, hw, hv, hx⟩, hm, ⟨⟨e1, e2⟩, e3⟩, e4⟩,
    safe⟩, sums⟩, fo⟩, im⟩ := ok
  dsimp only at e1 e2 e3 e4
  intro so sn mo mn hd hj r run
  obtain ⟨a, c, perm⟩ := hj.done g gm
  -- The new access has the address of the old one.
  have cn : en.cell sn = some a ∧ en.place.store = g.place.store ∧ en.place.view = g.place.view := by
    have t : twin D g { en with size := g.size, w := g.w } = true := by
      simp only [twin, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨⟨ea, trivial⟩, bg⟩, trivial⟩, ra⟩, al⟩, pl⟩
    obtain ⟨c', s1, s2, _⟩ := twin_cell t hd c
    refine ⟨?_, s1, s2⟩
    obtain ⟨x, ex, ax, fx, px⟩ := MemoryEffect.cell_some c'
    dsimp only at ex ax fx px
    unfold MemoryEffect.cell
    rw [ex]
    have fits : x.toNat % en.align = 0 ∧ x.toNat + en.size ≤ 2 ^ en.aw := ⟨ax, by omega⟩
    simp only [fits, and_self, ite_true]
    cases p : en.place with
    | space n => rw [p] at px; exact congrArg some px.symm
    | frame k b =>
      rw [p] at px
      obtain ⟨z, ez, rfl⟩ := px
      simp only [ez]
  obtain ⟨cell, st, vw⟩ := cn
  have ln : en.level = 1 := by simp [MemoryEffect.level, kn]
  have lg : 1 ≤ g.level := by unfold MemoryEffect.level; split <;> omega
  have perm' : mn.allows en.level en.place.view a en.size = true := by
    rw [ln, vw, allows_access hj.access.1]
    have p := allows_less lg perm
    simp only [MemoryState.allows, List.all_eq_true, List.mem_range] at p ⊢
    exact fun i hi => p i (by omega)
  have rn : en.run ⟨sn, mn⟩ = some ⟨sn.set en.w en.reg (mn.load en.place.store a en.size en.big en.w), mn⟩ := by
    simp only [MemoryEffect.run, cell, perm', kn, ite_true]
  cases run with
  | trap e =>
    have e : en.run ⟨sn, mn⟩ = none := e
    rw [rn] at e; cases e
  | @cons _ _ _ y _ _ e rest =>
    have e : en.run ⟨sn, mn⟩ = some y := e
    rw [rn] at e
    cases e
    obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 rest
    dsimp only at rb ⊢
    obtain ⟨tn, rfl⟩ := totalList_runs safe rb
    refine .inr ⟨⟨so, mo⟩, ⟨tn, mn⟩, .nil _, rfl, ?_, hj.weaken im⟩
    have keep : ∀ w i, (w, i) ∉ (en.w, en.reg) :: B.map ChoiceInst.def → tn w i = sn w i := by
      intro w i no
      simp only [List.mem_cons, not_or] at no
      rw [rb.keep no.2]
      exact Regs.set_other _ _ _ _ _ _ fun ⟨p, q⟩ => no.1 (by rw [p, q])
    refine hd.frame fo (fun _ _ _ => rfl) keep (fun w p q mem => ?_) (by simp) (by simp)
    refine knownOut_sound (sums _ mem) hj.bits (fun r live w q f ef => ?_) rb
    unfold narrowLook at ef
    split at ef
    · rename_i own
      obtain ⟨rfl, rfl⟩ := own
      split at ef
      · rename_i root
        cases ef
        -- The wide value is not poison, because its root is not.
        have fv := rowFact_spec hj.bits g.w v
        have src : ∃ src, (rowFact J.bits g.w v).source so = some src := by
          cases z : (rowFact J.bits g.w v).source so with
          | some src => exact ⟨src, rfl⟩
          | none =>
            rcases root with q | q
            · simp [Fact.source, q] at z
            · exact absurd (by rw [← z]; simp only [Fact.source, q]) live
        obtain ⟨src, es⟩ := src
        have es' : (Fact.make (rowFact J.bits g.w v).root en.w fun i => (rowFact J.bits g.w v).bit (i + if g.big then g.w - en.w else 0)).source so = some src := by
          rw [← es]; rfl
        unfold Fact.Of at fv ⊢
        rw [es] at fv
        rw [es']
        obtain ⟨x, ex, hx⟩ := fv
        have val := (hj.held _ hm).1
        obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec e1.symm hj.facts c
        dsimp only at val
        subst e2 e3 e4
        rw [s1, s2, s3, ex] at val
        have wide : GMIR.Refines (mo.load g.place.store a g.size g.big g.w) (mn.load g.place.store a g.size g.big g.w) :=
          MemoryState.load_mono fun i hi => hj.clean c perm cl hi
        rw [val] at wide
        obtain ⟨y, ey, bits⟩ := MemoryState.load_prefix_order wide.eq_of_val le wg wn
        refine ⟨y, ?_, fun i hi => ?_⟩
        · rw [Regs.set_same, st, ← bg]; exact ey
        · rw [Fact.bit_make hi, bits i hi]
          exact hx _ (by split <;> omega)
      · cases ef
    · rename_i other
      rw [Regs.set_other _ _ _ _ _ _ other]
      exact seed_sound hd hj.bits live ef

/-- The new register `b` has the low bits of the operand of the extension. -/
def chosenOut (D : Rel) (J : MemRel) (B : List ChoiceInst) (v w a b : Nat) : Bool :=
  let f := rowFact J.bits v a
  match factsAfter B (seed D J.bits f.root) w b with
  | none => false
  | some g => f.same g v

/-- After the choice, the old register has the bits of the new register `b`, the high bits included. -/
def MemRel.chosen (J : MemRel) (D : Rel) (B : List ChoiceInst) (v w d a b : Nat) : MemRel :=
  let J' := J.forget (w, d)
  { J' with
    bits := (match factsAfter B (seed D J.bits (rowFact J.bits v a).root) w b with
      | some g => if g.root = (rowFact J.bits v a).root ∧ g.root ≠ some (w, d) then [⟨w, d, g⟩] else []
      | none => []) ++ J'.bits }

/-- **The old side extends without a rule.** Its high bits can be those of the new register `b`, because each value of them is
    a result of the old side. The low bits must agree. -/
theorem MemorySim.choose {D D' : Rel} {J J' : MemRel} {v w d a : Nat} {B : List ChoiceInst} (b : Nat)
    (outs : List (Nat × Nat × Nat))
    (ok : (totalList B && decide (v ≤ w) && chosenOut D J B v w a b && outs.all (fun o => knownOut J (seed D J.bits) B o &&
        !decide ((o.1, o.2.1) = (w, d))) &&
      frameOK D [(w, d)] (B.map ChoiceInst.def) ((w, d, b) :: outs) [] [] D' && J.free (w, d) &&
      (J.chosen D B v w d a b).implies J') = true) :
    MemorySim D J [.pure (.anyext v w d a)] (B.map .pure) D' J' := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨⟨⟨safe, vw⟩, low⟩, sums⟩, fo⟩, free⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  obtain ⟨m, rb, rfl⟩ := memoryRuns_pure.1 run
  obtain ⟨tn, rfl⟩ := totalList_runs safe rb
  have fa := rowFact_spec hj.bits v a
  have pick : ∃ n, GMIR.Refines (GMIR.anyext (so v a) (BitVec.ofNat w n)) (tn w b) ∧
      ∀ g, factsAfter B (seed D J.bits (rowFact J.bits v a).root) w b = some g → g.root = (rowFact J.bits v a).root →
        g.Of so (GMIR.anyext (so v a) (BitVec.ofNat w n)) := by
    unfold chosenOut at low
    dsimp only at low
    split at low
    · cases low
    · rename_i g eg
      by_cases z : (Fact.mk (rowFact J.bits v a).root []).source so = none
      · refine ⟨0, by rw [fa.dead z]; exact True.intro, fun g' _ r => ?_⟩
        have none' : g'.source so = none := by rw [← z]; simp only [Fact.source, r]
        unfold Fact.Of
        rw [none', fa.dead z]
        rfl
      · have k := factsAfter_sound (fun w q f e => seed_sound hd hj.bits z e) rb w b g eg
        rcases Fact.same_spec low (Nat.le_refl v) vw fa k with p | ⟨x, y, ex, ey, eq⟩
        · unfold Fact.Of at fa
          cases c : (rowFact J.bits v a).source so with
          | none => exact absurd (by rw [← c]; rfl) z
          | some src =>
            rw [c] at fa
            obtain ⟨x, ex, _⟩ := fa
            rw [p] at ex
            cases ex
        · have same : GMIR.anyext (so v a) (BitVec.ofNat w y.toNat) = tn w b := by
            rw [ex, ey, BitVec.ofNat_toNat, BitVec.setWidth_eq, anyext_choice fun i _ hi => eq i hi]
          refine ⟨y.toNat, by rw [same]; exact .refl _, fun g' e' _ => ?_⟩
          rw [eg] at e'
          cases e'
          rw [same]
          exact k
  obtain ⟨n, pick, full⟩ := pick
  have step : (ChoiceInst.anyext v w d a).run so n = some (so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n))) := rfl
  refine .inr ⟨⟨so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n)), mo⟩, ⟨tn, mn⟩,
    MemoryRuns.one (i := .pure (.anyext v w d a)) (n := n) (by simp only [MemoryInst.run, step]; rfl),
    rfl, ?_, MemRel.Holds.weaken ?_ im⟩
  case refine_2 =>
    have keep : ∀ w' r, (w', r) ≠ (w, d) → (so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n))) w' r = so w' r :=
      fun w' r no => ChoiceInst.run_keep step no
    have base := hj.forget keep free
    refine ⟨base.access, base.facts, base.held, base.bytes, base.done, base.defs, fun r m => ?_, base.parts, base.aparts⟩
    rcases List.mem_append.1 m with m | m
    · split at m
      · rename_i g eg
        split at m
        · rename_i c
          simp only [List.mem_singleton] at m
          subst m
          show Fact.Of _ _ (Regs.set so w d _ w d)
          rw [Regs.set_same]
          exact (full g eg c.1).keep keep c.2
        · cases m
      · cases m
    · exact base.bits r m
  refine hd.frame fo (Regs.keep_one so w d _) (fun w i no => rb.keep no) (fun w' p q mem => ?_) (by simp) (by simp)
  rcases List.mem_cons.1 mem with mem | mem
  · simp only [Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl, rfl⟩ := mem
    show GMIR.Refines ((so.set _ _ (GMIR.anyext (so v a) (BitVec.ofNat _ n))) _ _) _
    rw [Regs.set_same]
    exact pick
  · obtain ⟨k, other⟩ := sums _ mem
    dsimp only at other
    show GMIR.Refines ((so.set w d (GMIR.anyext (so v a) (BitVec.ofNat w n))) w' p) _
    rw [Regs.set_other _ _ _ _ _ _ fun ⟨x, y⟩ => other (by rw [x, y])]
    exact knownOut_sound k hj.bits (fun r live w q f e => seed_sound hd hj.bits live e) rb

/-- An extension without a rule that no related register needs. Its low bits stay known, and its high bits are unknown. -/
theorem MemorySim.forgetSite {D D' : Rel} {J J' : MemRel} {v w d a : Nat}
    (ok : (frameOK D [(w, d)] [] [] [] [] D' && J.free (w, d) && (J.after (.anyext v w d a)).implies J') = true) :
    MemorySim D J [.pure (.anyext v w d a)] [] D' J' := by
  simp only [Bool.and_eq_true] at ok
  refine MemorySim.pure (A := [.anyext v w d a]) (B := [])
    (ChoicesSim.oldOnly (f := fun s n => GMIR.anyext (s v a) (BitVec.ofNat w n)) (fun _ _ => rfl) ok.1.1) ?_
  simp only [MemRel.freeAll, MemRel.afterAll, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨ok.1.2, ok.2⟩

end GMIR
