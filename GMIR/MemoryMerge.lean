import GMIR.MemorySim

/-!
Known bits of a value that comes from one of two values (Phase 2.8, B3).

A `Fact` has one root. The minimum of two loads and the result of a select have two, and the value can also be
poison although one operand is not. So such a value is its own root: the fact says which bits are constants and which
bits repeat another bit of the same value. If the value is poison, the root is poison, and the fact says nothing.

* The minimum of two extensions with zeros has the same high zeros. The bits below them are its own bits.
* A select of two extensions of the sign has the same repeated sign bits.
* A PHI has the statements that hold on each edge (`MemoryFlow.lean`).

`Fact.own` checks such a statement against the fact of one value. `Expr.own` checks it for an operation, and
`MemorySim.merge` adds it to the relation. No rule here trusts the statement: the kernel derives it again.
-/

namespace GMIR
open RegionCore

/-- Each statement of `g` about the register `x`, with `x` as the root, follows from the fact `f` of its value. -/
def Fact.own (f g : Fact) (x : Nat × Nat) : Bool :=
  g.root == some x && (List.range x.1).all fun i => match g.bit i with
    | .zero => f.bit i == .zero
    | .one => f.bit i == .one
    | .src k => k == i || (decide (k < x.1) && f.bit i == f.bit k && f.bit i != .any)
    | .any => true

/-- What a fact with the value as its own root says about the bits. -/
def Fact.Self (g : Fact) {w : Nat} (b : BitVec w) : Prop := g.Bits b.getLsbD b

theorem Fact.Self.of {g : Fact} {t : Regs} {w d : Nat} (root : g.root = some (w, d))
    (h : ∀ b, t w d = .val b → g.Self b) : g.Of t (t w d) := by
  unfold Fact.Of Fact.source
  rw [root]
  dsimp only
  cases e : t w d with
  | poison => rfl
  | val b => exact ⟨b, rfl, h b e⟩

theorem Bit.Is.same {p : Bit} {x y : Bool} {src : Nat → Bool} (known : p ≠ .any) (h : p.Is x src) (g : p.Is y src) :
    x = y := by
  cases p with
  | any => exact absurd rfl known
  | zero | one | src => exact Eq.trans h (Eq.symm g)

/-- The value of a fact, if the value is not poison. -/
theorem Fact.Of.bits {f : Fact} {s : Regs} {w : Nat} {b : BitVec w} (h : f.Of s (.val b)) : ∃ src, f.Bits src b := by
  unfold Fact.Of at h
  cases c : f.source s with
  | none => rw [c] at h; cases h
  | some src =>
    rw [c] at h
    obtain ⟨a, e, ha⟩ := h
    cases e
    exact ⟨src, ha⟩

theorem Fact.own_self {f g : Fact} {w d : Nat} (e : f.own g (w, d) = true) {src : Nat → Bool} {b : BitVec w}
    (h : f.Bits src b) : g.Self b := by
  simp only [Fact.own, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at e
  intro i hi
  have k := e.2 i hi
  have p := h i hi
  cases c : g.bit i with
  | any => trivial
  | zero => rw [c] at k; rw [beq_iff_eq.1 k] at p; exact p
  | one => rw [c] at k; rw [beq_iff_eq.1 k] at p; exact p
  | src j =>
    rw [c] at k
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at k
    rcases k with rfl | ⟨⟨lt, same⟩, known⟩
    · rfl
    · have q := h j lt
      rw [← same] at q
      exact Bit.Is.same known p q

theorem Fact.own_root {f g : Fact} {x : Nat × Nat} (e : f.own g x = true) : g.root = some x := by
  simp only [Fact.own, Bool.and_eq_true, beq_iff_eq] at e
  exact e.1

/-- A register with the value of the fact `f` has the statement `g`. The fact is about the state `s`, the register is in `t`. -/
theorem Fact.own_spec {f g : Fact} {s t : Regs} {w d : Nat} (e : f.own g (w, d) = true) (h : f.Of s (t w d)) :
    g.Of t (t w d) := by
  refine Fact.Self.of (Fact.own_root e) fun b v => ?_
  rw [v] at h
  obtain ⟨src, hb⟩ := h.bits
  exact Fact.own_self e hb

/-- A bit of a root says nothing next to a bit of another root. -/
def Bit.drop : Bit → Bit
  | .src _ => .any
  | b => b

theorem Bit.Is.drop {p : Bit} {x : Bool} {src src' : Nat → Bool} (h : p.Is x src) : p.drop.Is x src' := by
  cases p with
  | src | any => trivial
  | zero | one => exact h

/-- As `Fact.own`, for `and`, `or` and `xor` of values with the facts `f` and `f'`. `k` is the operation on bits. -/
def Fact.ownBits (k : Bit → Bit → Bit) (f f' g : Fact) (x : Nat × Nat) : Bool :=
  g.root == some x && (List.range x.1).all fun i => match g.bit i with
    | .zero => k (f.bit i).drop (f'.bit i).drop == .zero
    | .one => k (f.bit i).drop (f'.bit i).drop == .one
    | .src j => j == i || (decide (j < x.1) && f.bit i == f.bit j && f.bit i != .any && f'.bit i == f'.bit j && f'.bit i != .any)
    | .any => true

/-- The operations that give one of their operands. -/
def Op.picks : Op → Bool
  | .smin | .smax | .umin | .umax => true
  | _ => false

theorem Op.picks_eval {op : Op} (h : op.picks = true) {w : Nat} (x y : Value w) :
    op.eval x y = .poison ∨ op.eval x y = x ∨ op.eval x y = y := by
  cases x with
  | poison => left; cases op <;> first | rfl | cases h
  | val a =>
    cases y with
    | poison => left; cases op <;> first | rfl | cases h
    | val b =>
      right
      cases op <;> first
        | exact absurd h Bool.false_ne_true
        | (simp only [Op.eval, strict]; split <;> simp)

/-- The statement `g` about the result of the operation in the register `x` follows from the facts of the operands. -/
def Expr.own (look : Nat → Nat → Option Fact) (g : Fact) (x : Nat × Nat) : {w : Nat} → Expr w → Bool
  | _, .select _ a b =>
    match a.fact look, b.fact look with
    | some f, some f' => f.own g x && f'.own g x
    | _, _ => false
  | _, .bin op a b =>
    match a.fact look, b.fact look with
    | some f, some f' =>
      match op.bit with
      | some k => Fact.ownBits k f f' g x
      | none => op.picks && f.own g x && f'.own g x
    | _, _ => false
  | _, _ => false

/-- **Soundness.** The register has the value of the operation, and each register of `look` has its fact. -/
theorem Expr.own_sound {look : Nat → Nat → Option Fact} {g : Fact} {s : Regs}
    (ok : ∀ w r f, look w r = some f → f.Of s (s w r)) {w d : Nat} {e : Expr w} (h : e.own look g (w, d) = true)
    (v : s w d = e.eval s.env) : g.Of s (s w d) := by
  -- One value of two: each of them has the statement.
  have either : ∀ {f f' : Fact} {x y : Value w}, f.Of s x → f'.Of s y → f.own g (w, d) = true → f'.own g (w, d) = true →
      (s w d = .poison ∨ s w d = x ∨ s w d = y) → g.Of s (s w d) := by
    intro f f' x y hx hy o o' c
    rcases c with c | c | c
    · exact Fact.Self.of (Fact.own_root o) fun b e => by rw [c] at e; cases e
    · exact Fact.own_spec o (by rw [c]; exact hx)
    · exact Fact.own_spec o' (by rw [c]; exact hy)
  cases e <;> first
    | (simp only [Expr.own, Bool.false_eq_true] at h; done)
    | skip
  case select c a b =>
    simp only [Expr.own] at h
    split at h
    · rename_i f f' ea eb
      simp only [Bool.and_eq_true] at h
      refine either (Expr.fact_sound ok a f ea) (Expr.fact_sound ok b f' eb) h.1 h.2 ?_
      rw [v]
      simp only [Expr.eval, GMIR.choose]
      cases c.eval s.env with
      | poison => exact .inl rfl
      | val c => dsimp only; split <;> simp
    · cases h
  case bin op a b =>
    simp only [Expr.own] at h
    split at h
    · rename_i f f' ea eb
      have ha := Expr.fact_sound ok a f ea
      have hb := Expr.fact_sound ok b f' eb
      split at h
      · rename_i k ek
        simp only [Fact.ownBits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
        obtain ⟨root, h⟩ := h
        refine Fact.Self.of root fun z ez => ?_
        rw [v] at ez
        simp only [Expr.eval] at ez
        obtain ⟨op', eq, bits⟩ := Op.bit_sound ek (a.eval s.env) (b.eval s.env)
        rw [eq] at ez
        cases xa : a.eval s.env with
        | poison => rw [xa] at ez; cases ez
        | val p =>
          cases xb : b.eval s.env with
          | poison => rw [xa, xb] at ez; cases ez
          | val q =>
            rw [xa, xb] at ez
            simp only [strict2, Value.val.injEq] at ez
            rw [xa] at ha
            rw [xb] at hb
            obtain ⟨sp, hp⟩ := ha.bits
            obtain ⟨sq, hq⟩ := hb.bits
            intro i hi
            have c := h i hi
            have r := bits p q i _ _ (fun _ => false) (Bit.Is.drop (hp i hi)) (Bit.Is.drop (hq i hi))
            rw [ez] at r
            cases gi : g.bit i with
            | any => trivial
            | zero => rw [gi] at c; rw [beq_iff_eq.1 c] at r; exact r
            | one => rw [gi] at c; rw [beq_iff_eq.1 c] at r; exact r
            | src j =>
              rw [gi] at c
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at c
              rcases c with rfl | ⟨⟨⟨⟨lt, s1⟩, k1⟩, s2⟩, k2⟩
              · rfl
              · have pj := hp j lt
                have qj := hq j lt
                rw [← s1] at pj
                rw [← s2] at qj
                have e1 := Bit.Is.same k1 (hp i hi) pj
                have e2 := Bit.Is.same k2 (hq i hi) qj
                -- An operation on bits gives equal results for equal bits.
                have same : z.getLsbD i = z.getLsbD j := by
                  rw [xa, xb] at eq
                  have ev : op.eval (.val p) (.val q) = .val z := by rw [eq]; simp only [strict2, ez]
                  cases op <;> simp only [Op.bit, reduceCtorEq] at ek <;>
                    (cases ev; simp [e1, e2])
                exact same
      · rename_i none'
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨pick, o⟩, o'⟩ := h
        refine either ha hb o o' ?_
        rw [v]
        exact Op.picks_eval pick _ _
    · cases h

/-- **Two sources of one value.** The old instruction `i` ran, and its operands and its result did not change. Each new row
    of `J'` is a statement about its result. No side runs an instruction. -/
theorem MemorySim.merge {D : Rel} {J J' : MemRel} {i : Inst}
    (ok : (decide (i ∈ J.defs) && J'.bits.all (fun r => decide (r ∈ J.bits) ||
        (r.w == i.w && r.q == i.dst && i.e.own (fun w q => some (rowFact J.bits w q)) r.f (i.w, i.dst))) &&
      ({ J with bits := J'.bits } : MemRel).implies J') = true) : MemorySim D J [] [] D J' := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨mem, rows⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  refine .inr ⟨_, _, .nil _, rfl, hd, MemRel.Holds.weaken ?_ im⟩
  refine ⟨hj.access, hj.facts, hj.held, hj.bytes, hj.done, hj.defs, fun r m => ?_, hj.parts, hj.aparts⟩
  rcases rows r m with old | ⟨⟨ew, eq⟩, own⟩
  · exact hj.bits r old
  · obtain ⟨w, q, f⟩ := r
    dsimp only at ew eq own
    subst ew eq
    exact Expr.own_sound (fun w q f h => by cases h; exact rowFact_spec hj.bits w q) own (hj.defs i mem)

end GMIR
