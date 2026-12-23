import GMIR.MemoryFlow
import GMIR.MemoryResize

/-!
Proof rules for bulk operations of fixed length (Phase 2.8, D1).

`integration/region_bulk.py` writes a copy as one load and one store of the complete range, and a fill as one store.
`MemoryBulkSpec.lean` states what the operations mean and proves that these instructions compute it. So a bulk operation has
no second semantics of memory.

A `memcpy` whose ranges have some but not all bytes in common is undefined. The importer writes this as a test and a
division by its result, because a division by 0 is undefined. With `n` bytes, the destination `d` and the source `s`:

    t = d - s      u = t + (2^w - n)      a = u <u 2^w - 2n + 1      e = (d = s)      k = e | a      1 / k

`a` says that the ranges have no common byte (`CopyTest.far_sound`), and `e` that they are the same range.

| Rule | Old | New | Use |
|---|---|---|---|
| `MemorySim.passed` | the division | nothing | the test is true, or else the old side is undefined |
| `MemorySim.safe` | nothing | the division | the old side has passed the same test |
| `MemoryBlockSim.cases` | the rest of the block | the rest | one proof for equal ranges and one for ranges without a common byte |
| `MemorySim.distant` | nothing | nothing | the ranges of a passed test, and their parts, have no common byte |
| `MemorySim.rewrite` | store | nothing | the store writes the value that a load of the same bytes gave |
| `MemorySim.between` | store | accesses, operations | some new loads run before the old store, and the other instructions after it |

Without `cases`, no rule could use the test: a copy to the same address is permitted, and there the ranges are not apart.
-/

namespace GMIR
open RegionCore

/-- The bit `k` of the old side is 1. -/
def Row.yes (k : Nat) : Row := ⟨1, k, ⟨none, [.one]⟩⟩

theorem Row.yes_holds {k : Nat} {s : Regs} (h : s 1 k = .val 1) : (Row.yes k).Holds s := by
  unfold Row.Holds Row.yes Fact.Of
  simp only [Fact.source]
  refine ⟨1, h, fun i hi => ?_⟩
  have z : i = 0 := by omega
  subst z
  show (1 : BitVec 1).getLsbD 0 = true
  decide

/-! ## The test -/

/-- The division of the importer: undefined exactly if the register `k` is not 1. -/
def testDivision (z o k : Nat) : Inst := ⟨1, z, .division false false false (.input o) (.input k)⟩

theorem testDivision_safe {z o k : Nat} {s : Regs} (h : s 1 k = .val 1) : (testDivision z o k).e.traps s.env = false := by
  simp only [testDivision, Expr.traps, Expr.eval, Regs.env, h]
  rfl

theorem testDivision_one {z o k : Nat} {s : Regs} (h : (testDivision z o k).e.traps s.env = false) : s 1 k = .val 1 := by
  simp only [testDivision, Expr.traps, Expr.eval, Regs.env] at h
  cases e : s 1 k with
  | poison => rw [e] at h; cases h
  | val y =>
    rw [e] at h
    simp only [Bool.false_and, Bool.or_false, beq_eq_false_iff_ne, ne_eq] at h
    have : ∀ y : BitVec 1, y ≠ 0 → y = 1 := by decide
    rw [this y h]

/-- **The old side has passed the test.** -/
theorem MemorySim.passed {D D' : Rel} {J J' : MemRel} (z o k : Nat)
    (ok : (oldOnlyOK D (testDivision z o k) D' && J.free (1, z) && z != k &&
      ({ J.after (.det (testDivision z o k)) with
          bits := .yes k :: (J.after (.det (testDivision z o k))).bits }).implies J') = true) :
    MemorySim D J [.pure (.det (testDivision z o k))] [] D' J' := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
  obtain ⟨⟨⟨fo, free⟩, other⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  by_cases t : (testDivision z o k).e.traps so.env = true
  · exact .inl (.trap (n := 0) (by simp [MemoryInst.run, ChoiceInst.run, Inst.exec, t]))
  · have t : (testDivision z o k).e.traps so.env = false := by simpa using t
    let to := so.set 1 z ((testDivision z o k).e.eval so.env)
    have e : (ChoiceInst.det (testDivision z o k)).run so 0 = some to := by
      simp only [ChoiceInst.run, Inst.exec, t, Bool.false_eq_true, ite_false]; rfl
    refine .inr ⟨⟨to, mo⟩, _, MemoryRuns.one (n := 0) (by simp [MemoryInst.run, e]), rfl, ?_, ?_⟩
    · refine hd.frame fo (Inst.keep _ so _) (fun _ _ _ => rfl) (by simp) (Inst.lit_spec _ so _) (by simp)
    · have h := hj.after e free
      refine MemRel.Holds.weaken (J := { J.after (.det (testDivision z o k)) with
          bits := .yes k :: (J.after (.det (testDivision z o k))).bits })
        ⟨h.access, h.facts, h.held, h.bytes, h.done, h.defs, fun r m => ?_, h.parts, h.aparts⟩ im
      rcases List.mem_cons.1 m with rfl | m
      · refine Row.yes_holds ?_
        show to 1 k = _
        rw [show to 1 k = so 1 k from Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => other e.symm]
        exact testDivision_one t
      · exact h.bits r m

/-- **The new side passes the test**, because a related register of the old side is 1. -/
theorem MemorySim.safe {D D' : Rel} {J J' : MemRel} (z o k a : Nat)
    (ok : (D.related 1 a k && J.truth a == some true && frameOK D [] [(1, z)] [] [] [] D' && J.implies J') = true) :
    MemorySim D J [] [.pure (.det (testDivision z o k))] D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨rel, yes⟩, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  have one : sn 1 k = .val 1 := by
    have g := hd.related rel
    rw [J.truth_sound hj.bits yes] at g
    rcases refines_iff.1 g with e | e
    · cases e
    · exact e.symm
  have t := testDivision_safe (z := z) (o := o) one
  obtain ⟨n, e⟩ := run.single
  have e : some (⟨sn.set 1 z ((testDivision z o k).e.eval sn.env), mn⟩ : World) = r := by
    rw [← e]
    simp only [MemoryInst.run, ChoiceInst.run, Inst.exec, t, Bool.false_eq_true, ite_false]; rfl
  subst e
  exact .inr ⟨⟨so, mo⟩, _, .nil _, rfl, hd.frame fo (fun _ _ _ => rfl) (Inst.keep (testDivision z o k) sn _) (by simp) (by simp) (by simp),
    hj.weaken im⟩

/-! ## Equal or apart -/

/-- The registers of one test. `c` and `m` hold the two constants. -/
structure CopyTest where
  w : Nat
  n : Nat
  d : Nat
  s : Nat
  t : Nat
  u : Nat
  a : Nat
  e : Nat
  k : Nat
  c : Nat
  m : Nat
  deriving DecidableEq, Repr

/-- The test is true, so one of its two parts is. -/
def CopyTest.stands (x : CopyTest) (J : MemRel) : Bool :=
  decide (⟨1, x.e, .cmp (n := x.w) .eq (.input x.d) (.input x.s)⟩ ∈ J.defs) &&
  decide (⟨1, x.k, .bin .or (.input x.e) (.input x.a)⟩ ∈ J.defs) && J.truth x.k == some true

/-- What is known if both addresses are equal: the address `d` has the root of the address `s`. -/
def CopyTest.equal (x : CopyTest) (J : MemRel) : MemRel :=
  { J with facts := ⟨x.w, x.d, (resolve J.facts x.w x.s).1, (resolve J.facts x.w x.s).2⟩ :: J.facts }

/-- What is known if they are not: the ranges have no common byte. -/
def CopyTest.apart (x : CopyTest) (J : MemRel) : MemRel := { J with bits := .yes x.a :: J.bits }

/-- One of the two cases is true. -/
theorem CopyTest.split {J J₁ J₂ : MemRel} {so : Regs} {mo mn : MemoryState} (x : CopyTest) (hj : J.Holds so mo mn)
    (ok : (x.stands J && (x.equal J).implies J₁ && (x.apart J).implies J₂) = true) : J₁.Holds so mo mn ∨ J₂.Holds so mo mn := by
  simp only [CopyTest.stands, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨me, mk⟩, yes⟩, i₁⟩, i₂⟩ := ok
  have ve : so 1 x.e = compareVal .eq (so x.w x.d) (so x.w x.s) := hj.defs _ me
  have vk : so 1 x.k = Op.or.eval (so 1 x.e) (so 1 x.a) := hj.defs _ mk
  rw [J.truth_sound hj.bits yes] at vk
  cases ed : so x.w x.d with
  | poison => rw [ed] at ve; rw [show so 1 x.e = .poison from ve] at vk; cases vk
  | val p =>
    cases es : so x.w x.s with
    | poison => rw [ed, es] at ve; rw [show so 1 x.e = .poison from ve] at vk; cases vk
    | val q =>
      rw [ed, es] at ve
      by_cases c : p = q
      · refine .inl (MemRel.Holds.weaken (J := x.equal J) ⟨hj.access, fun f m => ?_, hj.held, hj.bytes, hj.done, hj.defs, hj.bits,
          hj.parts, hj.aparts⟩ i₁)
        rcases List.mem_cons.1 m with rfl | m
        · show so x.w x.d = rootValue so x.w (resolve J.facts x.w x.s)
          rw [← resolve_spec hj.facts, ed, es, c]
        · exact hj.facts f m
      · refine .inr (MemRel.Holds.weaken (J := x.apart J) ⟨hj.access, hj.facts, hj.held, hj.bytes, hj.done, hj.defs,
          fun r m => ?_, hj.parts, hj.aparts⟩ i₂)
        rcases List.mem_cons.1 m with rfl | m
        · refine Row.yes_holds ?_
          have z : so 1 x.e = .val 0 := by
            rw [ve]
            have b : (p == q) = false := by simpa using c
            simp only [compareVal, b]
            rfl
          rw [z] at vk
          cases ea : so 1 x.a with
          | poison => rw [ea] at vk; cases vk
          | val b =>
            rw [ea] at vk
            have vk : (Value.val 1 : Value 1) = .val (0 ||| b) := vk
            have one : ∀ b : BitVec 1, (Value.val 1 : Value 1) = .val (0 ||| b) → b = 1 := by
              intro b h
              have h := Value.val.inj h
              revert h
              revert b
              decide
            rw [one b vk]
        · exact hj.bits r m

/-- **Two proofs for the rest of the block.** -/
theorem MemoryBlockSim.cases {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J J₁ J₂ : MemRel}
    {bo bn : MemoryBlock} (x : CopyTest) (ok : (x.stands J && (x.equal J).implies J₁ && (x.apart J).implies J₂) = true)
    (same : MemoryBlockSim C Γ Λ D J₁ bo bn) (far : MemoryBlockSim C Γ Λ D J₂ bo bn) : MemoryBlockSim C Γ Λ D J bo bn :=
  fun so sn mo mn hd hj => (x.split hj ok).elim (same so sn mo mn hd) (far so sn mo mn hd)

/-- The first instructions of a block, and then the rest. -/
theorem MemoryBlockSim.after {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D D' : Rel} {J J' : MemRel}
    {A A' B B' : List MemoryInst} {xo xn : Jump} (head : MemorySim D J A B D' J')
    (rest : MemoryBlockSim C Γ Λ D' J' ⟨A', xo⟩ ⟨B', xn⟩) : MemoryBlockSim C Γ Λ D J ⟨A ++ A', xo⟩ ⟨B ++ B', xn⟩ := by
  intro so sn mo mn hd hj r run
  rcases run.append_split with ⟨b, _⟩ | ⟨y, b, b'⟩
  · rcases head so sn mo mn hd hj none b with u | ⟨_, _, _, e, _⟩
    · exact .inl (u.append_none A')
    · cases e
  · rcases head so sn mo mn hd hj (some y) b with u | ⟨x, y', a, e, d, j⟩
    · exact .inl (u.append_none A')
    · cases e
      rcases rest x.regs y.regs x.mem y.mem d j r b' with u | ⟨x', y', a', e', t⟩
      · exact .inl (a.append u)
      · exact .inr ⟨x', y', a.append a', e', t⟩

/-! ## Ranges without a common byte -/

/-- The first part of the test is true, and the operations compute it from the addresses. -/
def CopyTest.far (x : CopyTest) (J : MemRel) : Bool :=
  decide (⟨x.w, x.t, .bin .sub (.input x.d) (.input x.s)⟩ ∈ J.defs) &&
  decide (⟨x.w, x.u, .bin .add (.input x.t) (.input x.c)⟩ ∈ J.defs) &&
  decide (⟨1, x.a, .cmp (n := x.w) .ult (.input x.u) (.input x.m)⟩ ∈ J.defs) &&
  resolve J.facts x.w x.c == (none, 2 ^ x.w - x.n) && resolve J.facts x.w x.m == (none, 2 ^ x.w - 2 * x.n + 1) &&
  J.truth x.a == some true && decide (0 < x.n ∧ 2 * x.n ≤ 2 ^ x.w)

/-- The distance between the addresses is at least `n` in both directions, around the address space. -/
theorem CopyTest.far_sound {x : CopyTest} {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn)
    (ok : x.far J = true) : ∃ p q : BitVec x.w, so x.w x.d = .val p ∧ so x.w x.s = .val q ∧
      x.n ≤ (p - q).toNat ∧ (p - q).toNat + x.n ≤ 2 ^ x.w := by
  simp only [CopyTest.far, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨mt, mu⟩, ma⟩, rc⟩, rm⟩, yes⟩, pos, small⟩ := ok
  have vt : so x.w x.t = Op.sub.eval (so x.w x.d) (so x.w x.s) := h.defs _ mt
  have vu : so x.w x.u = Op.add.eval (so x.w x.t) (so x.w x.c) := h.defs _ mu
  have va : so 1 x.a = compareVal .ult (so x.w x.u) (so x.w x.m) := h.defs _ ma
  have vc := resolve_spec h.facts x.w x.c
  have vm := resolve_spec h.facts x.w x.m
  rw [rc] at vc
  rw [rm] at vm
  have vc : so x.w x.c = .val (BitVec.ofNat x.w (2 ^ x.w - x.n)) := vc
  have vm : so x.w x.m = .val (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)) := vm
  rw [J.truth_sound h.bits yes, vm] at va
  cases ed : so x.w x.d with
  | poison => rw [ed] at vt; rw [show so x.w x.t = .poison from vt] at vu; rw [show so x.w x.u = .poison from vu] at va; cases va
  | val p =>
    cases es : so x.w x.s with
    | poison =>
      rw [ed, es] at vt; rw [show so x.w x.t = .poison from vt] at vu; rw [show so x.w x.u = .poison from vu] at va; cases va
    | val q =>
      refine ⟨p, q, rfl, rfl, ?_⟩
      rw [ed, es] at vt
      have vt : so x.w x.t = .val (p - q) := vt
      rw [vt, vc] at vu
      have vu : so x.w x.u = .val (p - q + BitVec.ofNat x.w (2 ^ x.w - x.n)) := vu
      rw [vu] at va
      simp only [compareVal, Value.val.injEq] at va
      have inj : ∀ a b : Bool, BitVec.ofBool a = BitVec.ofBool b → a = b := by decide
      have va := (inj _ _ va).symm
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at va
      have lt := (p - q).isLt
      generalize (p - q).toNat = T at *
      generalize 2 ^ x.w = M at *
      rw [Nat.mod_eq_of_lt (a := M - x.n) (by omega), Nat.mod_eq_of_lt (a := M - 2 * x.n + 1) (by omega)] at va
      by_cases c : T + (M - x.n) < M
      · rw [Nat.mod_eq_of_lt c] at va; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at va; omega

/-- The range is a part of the `n` bytes at the address in the register `r`. -/
def Span.partOf (l : Span) (J : MemRel) (w r n : Nat) : Bool :=
  match resolve J.facts w r with
  | (some p, k) => l.root == some (w, p) && decide ((l.off + (2 ^ w - k % 2 ^ w)) % 2 ^ w + l.size ≤ n)
  | _ => false

theorem Span.partOf_sound {l : Span} {J : MemRel} {s : Regs} (hf : ∀ f ∈ J.facts, f.Holds s) {w r n : Nat}
    (ok : l.partOf J w r n = true) (fits : l.Fits s) {v : BitVec w} (hv : s w r = .val v) {st a : Nat} (has : l.Has s st a) :
    ∃ j, j < n ∧ a = (v.toNat + j) % 2 ^ w := by
  unfold Span.partOf at ok
  split at ok
  · rename_i p k er
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨root, le⟩ := ok
    have rv := resolve_spec hf w r
    rw [er, hv] at rv
    have nv := plus_num (show plus (s w p) k = .val v from rv.symm)
    obtain ⟨_, lo, up⟩ := has
    have f := fits w p root
    have at' : l.at s = (num (s w p) + l.off) % 2 ^ w := by unfold Span.at; rw [root]
    have pos := Nat.two_pow_pos w
    have g := gap_at (num (s w p)) k l.off (2 ^ w) pos
    rw [← at', ← nv] at g
    refine ⟨(l.off + (2 ^ w - k % 2 ^ w)) % 2 ^ w + (a - l.at s), by omega, ?_⟩
    rw [← Nat.add_assoc, Nat.add_mod, ← g, Nat.mod_eq_of_lt (a := a - l.at s) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · cases ok

/-- The ranges of `y` are parts of the two ranges of the test. -/
def CopyTest.shows (x : CopyTest) (J : MemRel) (y : Apart) : Bool :=
  x.far J && (y.l.partOf J x.w x.d x.n && y.d.partOf J x.w x.s x.n || y.l.partOf J x.w x.s x.n && y.d.partOf J x.w x.d x.n)

theorem CopyTest.shows_sound {x : CopyTest} {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn) {y : Apart}
    (ok : x.shows J y = true) : y.Holds so := by
  simp only [CopyTest.shows, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨far, parts⟩ := ok
  obtain ⟨p, q, hp, hq, lo, up⟩ := x.far_sound h far
  intro hl hd st a xl xd
  have both : ∃ i j, i < x.n ∧ j < x.n ∧ a = (p.toNat + i) % 2 ^ x.w ∧ a = (q.toNat + j) % 2 ^ x.w := by
    rcases parts with ⟨l, d⟩ | ⟨l, d⟩
    · obtain ⟨i, hi, ei⟩ := y.l.partOf_sound h.facts l hl.1 hp xl
      obtain ⟨j, hj, ej⟩ := y.d.partOf_sound h.facts d hd.1 hq xd
      exact ⟨i, j, hi, hj, ei, ej⟩
    · obtain ⟨j, hj, ej⟩ := y.l.partOf_sound h.facts l hl.1 hq xl
      obtain ⟨i, hi, ei⟩ := y.d.partOf_sound h.facts d hd.1 hp xd
      exact ⟨i, j, hi, hj, ei, ej⟩
  obtain ⟨i, j, hi, hj, ei, ej⟩ := both
  rw [ei] at ej
  rw [BitVec.toNat_sub] at lo up
  have lp := p.isLt
  have lq := q.isLt
  generalize p.toNat = P at *
  generalize q.toNat = Q at *
  generalize 2 ^ x.w = M at *
  have wrap : ∀ n, n < 2 * M → n % M = n ∧ n < M ∨ n % M = n - M ∧ M ≤ n := by
    intro n hn
    by_cases c : n < M
    · exact .inl ⟨Nat.mod_eq_of_lt c, c⟩
    · exact .inr ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)], by omega⟩
  have m1 := wrap (P + i) (by omega)
  have m2 := wrap (Q + j) (by omega)
  have m3 := wrap (M - Q + P) (by omega)
  omega

/-- **No instruction runs.** The new alias facts follow from a passed test. -/
theorem MemorySim.distant {D : Rel} {J J' : MemRel} (x : CopyTest)
    (ok : (J.implies { J' with aparts := [] } && J'.aparts.all fun y => decide (y ∈ J.aparts) || x.shows J y) = true) :
    MemorySim D J [] [] D J' := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  obtain ⟨im, far⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  have base := hj.weaken im
  refine .inr ⟨⟨so, mo⟩, _, .nil _, rfl, hd, base.access, base.facts, base.held, base.bytes, base.done, base.defs, base.bits,
    base.parts, fun y m => ?_⟩
  rcases far y m with g | g
  · exact hj.aparts y g
  · exact x.shows_sound hj g

/-! ## A store of the value that is already there -/

/-- **The old side writes a value back.** Each byte keeps its value, or the value is poison and each byte of the range becomes
    poison. So no byte of the new side becomes a different one. -/
theorem MemorySim.rewrite {D : Rel} {J J' : MemRel} {eo : MemoryEffect}
    (ok : (eo.kind == .store && eo.supported && !eo.big &&
      (match eo.locate J.facts with
        | some l => J.held.any (fun h => h.span == l && !h.big && h.w == eo.w && h.v == eo.reg) &&
            (J.stored eo J.dirty J.lost).implies J'
        | none => false)) = true) :
    MemorySim D J [.access eo] [] D J' := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨ko, sup⟩, little⟩, ok⟩ := ok
  split at ok
  case h_2 => cases ok
  rename_i l el
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨hs, hb, hw, hv, hx⟩, m, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  cases run
  cases eo' : eo.run ⟨so, mo⟩ with
  | none => exact .inl (.trap (n := 0) eo')
  | some x =>
    obtain ⟨a, c, perm, xr, xm⟩ := MemoryEffect.run_store ko eo'
    dsimp only at c perm xm xr
    have lo : eo.level = 2 := by simp [MemoryEffect.level, ko]
    have size : eo.w = 8 * eo.size := by
      simp only [MemoryEffect.supported, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at sup
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, w⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := sup
      exact w
    obtain ⟨s1, s2, s3, _⟩ := MemoryEffect.locate_spec el hj.facts c
    have g := (hj.held _ m).1
    dsimp only at g
    rw [s1, s2, s3] at g
    refine .inr ⟨x, _, MemoryRuns.one (n := 0) eo', rfl, by rw [xr]; exact hd, ?_⟩
    rw [xr, xm]
    obtain ⟨hh, dn, pt⟩ := hj.stored_old c sup (by rw [lo]; exact perm)
    refine MemRel.Holds.weaken (J := J.stored eo J.dirty J.lost) ⟨hj.access, hj.facts, hh, fun st b no clean => ?_, dn, hj.defs, hj.bits, pt, hj.aparts⟩ im
    by_cases inside : st = eo.place.store ∧ a ≤ b ∧ b < a + eo.size
    · obtain ⟨rfl, low, high⟩ := inside
      have here := mo.store_byte (st := eo.place.store) (at' := a) (n := eo.size) eo.big (so eo.w eo.reg) (i := b - a) (by omega)
      rw [show a + (b - a) = b by omega] at here
      rw [here, little]
      cases ev : so eo.w eo.reg with
      | poison => trivial
      | val v =>
        rw [ev] at g
        obtain ⟨y, ey, bits⟩ := MemoryState.load_byte g size (k := b - a) (by omega)
        rw [show a + (b - a) = b by omega] at ey
        have eq : byteOf (.val v) (slot false eo.size (b - a)) = mo.bytes eo.place.store b := by
          rw [ey]
          show Value.val _ = .val y
          congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro t ht
          rw [show slot false eo.size (b - a) = b - a from rfl, byteOf_bits v _ t ht, bits t ht]
        rw [eq]
        exact hj.bytes _ _ no clean
    · rw [mo.store_other _ _ inside]
      exact hj.bytes _ _ no clean

/-! ## New loads before an old store -/

theorem MemRel.implies_refl (J : MemRel) : J.implies J = true := by
  simp only [MemRel.implies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨fun _ m => m, fun _ m => m⟩, fun _ m => .inl m⟩, fun _ m => m⟩, fun _ m => m⟩, fun _ m => m⟩, fun _ m => m⟩,
    fun p m => ⟨p, m, ?_⟩⟩, fun _ m => m⟩
  simp [Part.within]

/-- A dirty range as its bytes, if the range does not go around the end of the address space (`MemorySim.split`). -/
def MemRel.bytewise (J : MemRel) (l : Span) : MemRel :=
  if J.whole l = true then { J with dirty := (List.range l.size).map l.byte ++ J.dirty.filter fun x => x != l } else J

/-- What is known after the old store `eo`. The bytes of its range can differ. -/
def MemRel.behind (J : MemRel) (eo : MemoryEffect) : MemRel :=
  match eo.locate J.facts with
  | some l => (J.stored eo (l :: J.dirty) J.lost).bytewise l
  | none => J.stored eo J.dirty (eo.place.store :: J.lost)

theorem MemorySim.behind {D : Rel} {J : MemRel} {eo : MemoryEffect} (ko : eo.kind = .store) (sup : eo.supported = true) :
    MemorySim D J [.access eo] [] D (J.behind eo) := by
  unfold MemRel.behind
  split
  · rename_i l el
    have first : MemorySim D J [.access eo] [] D (J.stored eo (l :: J.dirty) J.lost) := .oldStore (by
      simp only [ko, sup, el, beq_self_eq_true, Bool.true_and]
      exact MemRel.implies_refl _)
    unfold MemRel.bytewise
    split
    · rename_i whole
      exact first.append (.split l (by rw [whole, Bool.true_and]; exact MemRel.implies_refl _))
    · exact first
  · rename_i el
    exact .oldStore (by
      simp only [ko, sup, el, beq_self_eq_true, Bool.true_and]
      exact MemRel.implies_refl _)

/-- **An old store between new instructions.** The instructions `B₁` run on the memory before the store, and `B₂` on the
    memory after it. This is the expansion of a move: each load reads before the first store, also if the ranges overlap. The
    values of `B₁` stay known, because a store changes no register. -/
theorem MemorySim.between {D D' : Rel} {J J' : MemRel} {eo : MemoryEffect} {B₁ B₂ : List MemoryInst} (n : Nat)
    (outs : List (Nat × Nat × Nat))
    (ok : (eo.kind == .store && eo.supported && match fuse D n B₁ [] J with
      | none => false
      | some (E₁, J₁) => match fuse D n B₂ E₁ (J₁.behind eo) with
        | none => false
        | some (E, J₂) => outs.all (fun o => match bitsAt D J n E o.1 o.2.2 with
            | some f => (J.weave n o.1 o.2.1).same f o.1
            | none => false) && frameOK D [] (E.map fun k => (k.w, k.q)) outs [] [] D' && J₂.implies J') = true) :
    MemorySim D J [.access eo] (B₁ ++ B₂) D' J' := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨ko, sup⟩, ok⟩ := ok
  split at ok
  · cases ok
  rename_i E₁ J₁ e₁
  split at ok
  · cases ok
  rename_i E J₂ e₂
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨sums, fo⟩, im⟩ := ok
  intro so sn mo mn hd hj r run
  have first : ∀ {r₁}, MemoryRuns B₁ ⟨sn, mn⟩ r₁ → ∃ y, r₁ = some y ∧ Known E₁ so sn y.regs ∧ J₁.Holds so mo y.mem :=
    fun b => fuse_sound hd hj (.start so sn) e₁ b
  rcases run.append_split with ⟨b, _⟩ | ⟨y₁, b, b'⟩
  · obtain ⟨_, e, _⟩ := first b
    cases e
  obtain ⟨y, e, k₁, h₁⟩ := first b
  cases e
  rcases MemorySim.behind (D := D) (J := J₁) ko sup so sn mo y₁.mem hd h₁ _ (.nil _) with u | ⟨x, _, ran, e, _, h₂⟩
  · exact .inl u
  cases e
  obtain ⟨m, one⟩ := ran.single
  have regs : x.regs = so := by
    obtain ⟨_, _, _, r, _⟩ := MemoryEffect.run_store ko (show eo.run ⟨so, mo⟩ = some x from one)
    exact r
  rw [regs] at h₂
  obtain ⟨y, rfl, hk, hj'⟩ := fuse_sound hd h₂ k₁ e₂ b'
  refine .inr ⟨x, y, ran, rfl, ?_, by rw [regs]; exact hj'.weaken im⟩
  rw [regs]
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

end GMIR
