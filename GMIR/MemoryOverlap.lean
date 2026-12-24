import GMIR.MemoryBulkSpec

/-!
A copy whose ranges always have a part in common (Phase 2.8, F28-067).

Both addresses are the same register plus a constant, and the distance is not 0 and less than the length. Then the test of the
copy is false for each address, so the old side is undefined there, and each new side refines it.

| Rule | Old | New | Condition |
|---|---|---|---|
| `MemoryBlockSim.overlap` | the division of the test, and the rest of the block | the rest | the distance gives a part in common |
-/

namespace GMIR
open RegionCore

/-- The distance of the two addresses is known, and the ranges have some but not all bytes in common. -/
def CopyTest.near (x : CopyTest) (J : MemRel) : Bool :=
  let d := resolve J.facts x.w x.d
  let s := resolve J.facts x.w x.s
  let gap := (BitVec.ofNat x.w d.2 - BitVec.ofNat x.w s.2).toNat
  decide (⟨x.w, x.t, .bin .sub (.input x.d) (.input x.s)⟩ ∈ J.defs) &&
  decide (⟨x.w, x.u, .bin .add (.input x.t) (.input x.c)⟩ ∈ J.defs) &&
  decide (⟨1, x.a, .cmp (n := x.w) .ult (.input x.u) (.input x.m)⟩ ∈ J.defs) &&
  decide (⟨1, x.e, .cmp (n := x.w) .eq (.input x.d) (.input x.s)⟩ ∈ J.defs) &&
  decide (⟨1, x.k, .bin .or (.input x.e) (.input x.a)⟩ ∈ J.defs) &&
  resolve J.facts x.w x.c == (none, 2 ^ x.w - x.n) && resolve J.facts x.w x.m == (none, 2 ^ x.w - 2 * x.n + 1) &&
  decide (0 < x.n ∧ 2 * x.n ≤ 2 ^ x.w) && d.1 == s.1 &&
  decide (gap ≠ 0 ∧ ¬ (x.n ≤ gap ∧ gap + x.n ≤ 2 ^ x.w))

/-- Two values with one root are both poison, or their distance is the one of the offsets. -/
theorem rootValue_gap (s : Regs) (w : Nat) (r : Option Nat) (i j : Nat) :
    (rootValue s w (r, i) = .poison) ∨ ∃ p q : BitVec w, rootValue s w (r, i) = .val p ∧ rootValue s w (r, j) = .val q ∧
      p - q = BitVec.ofNat w i - BitVec.ofNat w j := by
  cases r with
  | none => exact .inr ⟨_, _, rfl, rfl, rfl⟩
  | some k =>
    simp only [rootValue]
    cases s w k with
    | poison => exact .inl rfl
    | val v =>
      refine .inr ⟨_, _, rfl, rfl, ?_⟩
      generalize BitVec.ofNat w i = a
      generalize BitVec.ofNat w j = b
      apply BitVec.eq_of_toNat_eq
      have lv := v.isLt
      have la := a.isLt
      have lb := b.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add]
      generalize v.toNat = V at *
      generalize a.toNat = A at *
      generalize b.toNat = B at *
      generalize 2 ^ w = M at *
      have wrap : ∀ n, n < 2 * M → n % M = n ∧ n < M ∨ n % M = n - M ∧ M ≤ n := by
        intro n hn
        by_cases c : n < M
        · exact .inl ⟨Nat.mod_eq_of_lt c, c⟩
        · exact .inr ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)], by omega⟩
      have h1 := wrap (V + A) (by omega)
      have h2 := wrap (V + B) (by omega)
      have h3 := wrap (M - B + A) (by omega)
      have h4 := wrap (M - (V + B) % M + (V + A) % M) (by omega)
      omega

theorem CopyTest.near_sound {x : CopyTest} {J : MemRel} {so : Regs} {mo mn : MemoryState} (h : J.Holds so mo mn)
    (ok : x.near J = true) : so 1 x.k ≠ .val 1 := by
  simp only [CopyTest.near, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨mt, mu⟩, ma⟩, me⟩, mk⟩, rc⟩, rm⟩, pos, small⟩, root⟩, gap⟩ := ok
  have vt : so x.w x.t = Op.sub.eval (so x.w x.d) (so x.w x.s) := h.defs _ mt
  have vu : so x.w x.u = Op.add.eval (so x.w x.t) (so x.w x.c) := h.defs _ mu
  have va : so 1 x.a = compareVal .ult (so x.w x.u) (so x.w x.m) := h.defs _ ma
  have ve : so 1 x.e = compareVal .eq (so x.w x.d) (so x.w x.s) := h.defs _ me
  have vk : so 1 x.k = Op.or.eval (so 1 x.e) (so 1 x.a) := h.defs _ mk
  have vc : so x.w x.c = .val (BitVec.ofNat x.w (2 ^ x.w - x.n)) := by
    have v := resolve_spec h.facts x.w x.c; rw [rc] at v; exact v
  have vm : so x.w x.m = .val (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)) := by
    have v := resolve_spec h.facts x.w x.m; rw [rm] at v; exact v
  have vd := resolve_spec h.facts x.w x.d
  have vs := resolve_spec h.facts x.w x.s
  generalize resolve J.facts x.w x.d = rd at *
  generalize resolve J.facts x.w x.s = rs at *
  obtain ⟨r, i⟩ := rd
  obtain ⟨r', j⟩ := rs
  dsimp only at root gap
  subst root
  rcases rootValue_gap so x.w r i j with e | ⟨p, q, ep, eq, dist⟩
  · rw [vd, e] at ve
    rw [vk, show so 1 x.e = .poison from ve]
    exact fun h => by cases h
  · rw [vd, vs, ep, eq] at ve vt
    have vt : so x.w x.t = .val (p - q) := vt
    rw [← dist] at gap
    rw [vt, vc] at vu
    have vu : so x.w x.u = .val (p - q + BitVec.ofNat x.w (2 ^ x.w - x.n)) := vu
    rw [vu, vm] at va
    have far : (p - q + BitVec.ofNat x.w (2 ^ x.w - x.n)).ult (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)) = false := by
      rw [Bool.eq_false_iff]
      exact fun t => gap.2 ((CopyTest.below (p - q) pos small).1 t)
    have same : (p == q) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact gap.1 (by simp)
    have ve : so 1 x.e = .val 0 := by rw [ve]; simp only [compareVal, same]; rfl
    have va : so 1 x.a = .val 0 := by rw [va]; simp only [compareVal, far]; rfl
    rw [vk, ve, va]
    exact fun h => by
      have h := Value.val.inj h
      revert h
      decide

/-- **The old side is undefined at the test**, so each rest of the new block refines it. -/
theorem MemoryBlockSim.overlap {C : MemoryContract} {Γ : Nat → Rel} {Λ : Nat → MemRel} {D : Rel} {J : MemRel}
    {A : List MemoryInst} {xo : Jump} {bn : MemoryBlock} (x : CopyTest) (z o : Nat) (ok : x.near J = true) :
    MemoryBlockSim C Γ Λ D J ⟨.pure (.det (testDivision z o x.k)) :: A, xo⟩ bn := by
  intro so sn mo mn _ hj m _
  have traps : (testDivision z o x.k).e.traps so.env = true := by
    cases t : (testDivision z o x.k).e.traps so.env with
    | true => rfl
    | false => exact absurd (testDivision_one t) (x.near_sound hj ok)
  have one : MemoryRuns [.pure (.det (testDivision z o x.k))] ⟨so, mo⟩ none :=
    .trap (n := 0) (by simp [MemoryInst.run, ChoiceInst.run, Inst.exec, traps])
  exact .inl (one.append_none A)

end GMIR
