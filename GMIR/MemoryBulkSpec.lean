import GMIR.MemoryBulk
import GMIR.MemoryForms
import GMIR.MemoryStore

/-!
What the bulk operations of a fixed length mean, and that the instructions of the importer compute it (Phase 2.8, D1).

`integration/region_bulk.py` writes G_MEMCPY, G_MEMMOVE and G_MEMSET as ordinary instructions. This file states the
operations on bytes, without a load or a store of a wide value:

* `MemoryState.moved`: each byte of the destination gets the byte at the same place of the source, as it was before the
  operation. So the ranges can overlap. If a byte of the source is poison, the complete destination is poison (the entry
  `copies` of the contract).
* `MemoryState.filled`: each byte of the destination gets the byte.
* `CopyTest.program`: undefined exactly if an address is poison, or if the ranges of a `memcpy` have some but not all bytes in
  common (`apart_iff` gives the words of LangRef: "must either be equal or non-overlapping").

| Theorem | Instructions | Meaning |
|---|---|---|
| `move_runs` | load, store | `moved`, or undefined behavior by an address or a permission |
| `CopyTest.program_runs` | the test | no change of the memory or of an old register, or undefined behavior |
| `fill_runs` | multiplication, store | `filled`, or undefined behavior by the address or a permission |

Nothing uses these theorems in a proof about a pair. They are for the reader of the importer.
-/

namespace GMIR
open RegionCore

/-! ## Meaning -/

def Value.isDefined {w : Nat} : Value w → Bool
  | .poison => false
  | .val _ => true

/-- No byte of the range is poison. -/
def MemoryState.defined (m : MemoryState) (st a n : Nat) : Bool := (List.range n).all fun i => (m.bytes st (a + i)).isDefined

/-- `n` bytes move from the address `a` of the store `st` to the address `b` of the store `st'`. -/
def MemoryState.moved (m : MemoryState) (st' b st a n : Nat) : MemoryState where
  bytes t c := if t = st' ∧ b ≤ c ∧ c < b + n then (if m.defined st a n = true then m.bytes st (a + (c - b)) else .poison)
    else m.bytes t c
  access := m.access

/-- `n` bytes at the address `b` of the store `st` become `x`. -/
def MemoryState.filled (m : MemoryState) (st b n : Nat) (x : Value 8) : MemoryState where
  bytes t c := if t = st ∧ b ≤ c ∧ c < b + n then x else m.bytes t c
  access := m.access

/-! ## Moves -/

theorem joinBytes_poison : ∀ {bs : List (Value 8)}, joinBytes bs = none → Value.poison ∈ bs
  | b :: bs, h => by
    rw [joinBytes] at h
    split at h
    · rename_i e
      exact .tail _ (joinBytes_poison e)
    · split at h
      · exact .head _
      · cases h

theorem MemoryState.load_bytes (m : MemoryState) (big : Bool) (st a n i : Nat) (hi : i < n) :
    byteOf (m.load st a n big (8 * n)) (slot big n i) = if m.defined st a n = true then m.bytes st (a + i) else .poison := by
  cases e : m.load st a n big (8 * n) with
  | poison =>
    have bad : m.defined st a n = false := by
      unfold MemoryState.load at e
      split at e
      · rename_i j
        obtain ⟨k, hk, ek⟩ := List.mem_map.1 (joinBytes_poison j)
        refine Bool.eq_false_iff.2 fun all => ?_
        have g := List.all_eq_true.1 all (slot big n k) (List.mem_range.2 (slot_lt (List.mem_range.1 hk)))
        rw [ek] at g
        cases g
      · cases e
    rw [bad]
    rfl
  | val v =>
    have good : m.defined st a n = true := by
      refine List.all_eq_true.2 fun k hk => ?_
      obtain ⟨y, ey, _⟩ := MemoryState.load_byte_order e rfl (List.mem_range.1 hk)
      rw [ey]
      rfl
    obtain ⟨y, ey, bits⟩ := MemoryState.load_byte_order e rfl hi
    rw [good, ey]
    show Value.val _ = .val y
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    rw [byteOf_bits v _ t ht, bits t ht]

/-- A load of the complete range and a store of its value. -/
theorem MemoryState.moved_spec (m : MemoryState) (big : Bool) (st' b st a n : Nat) :
    m.store st' b n big (m.load st a n big (8 * n)) = m.moved st' b st a n := by
  refine MemoryState.same rfl fun t c => ?_
  simp only [MemoryState.store, MemoryState.moved]
  split
  · rename_i k
    exact m.load_bytes big st a n (c - b) (by omega)
  · rfl

/-- The store of a copy, with the load `e` of the source. -/
def MemoryEffect.target (e : MemoryEffect) (dst : Place) (aw addr align : Nat) : MemoryEffect :=
  { e with kind := .store, place := dst, aw := aw, addr := addr, align := align }

/-- **G_MEMMOVE.** The result is undefined exactly if one of the two ranges has a wrong address or a byte without its
    permission. Otherwise the bytes move, and no other byte changes. -/
theorem move_runs {n : Nat} (e : MemoryEffect) (he : e.kind = .load) (hs : e.size = n) (dst : Place)
    (aw addr align : Nat) (x : World) (hw : e.w = 8 * n)
    (keep : ∀ v, (e.target dst aw addr align).cell (x.regs.set e.w e.reg v) = (e.target dst aw addr align).cell x.regs) :
    runFixed [.access e, .access (e.target dst aw addr align)] x =
      match e.cell x.regs, (e.target dst aw addr align).cell x.regs with
      | some a, some b => if x.mem.allows 1 e.place.view a n = true ∧ x.mem.allows 2 dst.view b n = true then
          some ⟨x.regs.set e.w e.reg (x.mem.load e.place.store a n e.big e.w), x.mem.moved dst.store b e.place.store a n⟩ else none
      | _, _ => none := by
  subst hs
  simp only [runFixed, MemoryInst.run]
  cases c : e.cell x.regs with
  | none => simp [MemoryEffect.run, c]
  | some a =>
    by_cases p : x.mem.allows 1 e.place.view a e.size = true
    · have one : e.run x = some ⟨x.regs.set e.w e.reg (x.mem.load e.place.store a e.size e.big e.w), x.mem⟩ := by
        simp [MemoryEffect.run, c, he, MemoryEffect.level, p]
      rw [one, Option.bind_some]
      unfold MemoryEffect.run
      rw [keep]
      cases d : (e.target dst aw addr align).cell x.regs with
      | none => rfl
      | some b =>
        have same : x.mem.store dst.store b e.size e.big (x.mem.load e.place.store a e.size e.big e.w) =
            x.mem.moved dst.store b e.place.store a e.size := by rw [hw]; exact x.mem.moved_spec e.big _ _ _ _ _
        by_cases q : x.mem.allows 2 dst.view b e.size = true
        · simp [MemoryEffect.target, MemoryEffect.level, p, q, Regs.set_same, same]
        · simp [MemoryEffect.target, MemoryEffect.level, q]
    · have none' : e.run x = none := by simp [MemoryEffect.run, c, he, MemoryEffect.level, p]
      rw [none', Option.bind_none]
      cases d : (e.target dst aw addr align).cell x.regs with
      | none => rfl
      | some b => simp [p]

/-! ## The test of a copy -/

/-- The registers that the importer adds. -/
def CopyTest.fresh (x : CopyTest) (o z : Nat) : List Nat := [x.t, x.c, x.u, x.m, x.a, x.e, x.k, o, z]

/-- The instructions of the importer. With `strict`, the test has no case of equal ranges (`region_bulk.reading`): LangRef has
    two answers for equal ranges of an inline copy, so the side that would profit does not get them. -/
def CopyTest.program (x : CopyTest) (strict : Bool) (o z : Nat) : List MemoryInst :=
  [⟨x.w, x.t, .bin .sub (.input x.d) (.input x.s)⟩, ⟨x.w, x.c, .lit (BitVec.ofNat x.w (2 ^ x.w - x.n))⟩,
   ⟨x.w, x.u, .bin .add (.input x.t) (.input x.c)⟩, ⟨x.w, x.m, .lit (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1))⟩,
   ⟨1, x.a, .cmp (n := x.w) .ult (.input x.u) (.input x.m)⟩, ⟨1, x.e, .cmp (n := x.w) .eq (.input x.d) (.input x.s)⟩,
   ⟨1, x.k, .bin .or (.input (if strict then x.a else x.e)) (.input x.a)⟩, ⟨1, o, .lit 1⟩, testDivision z o x.k].map fun i => .pure (.det i)

/-- The ranges of `n` bytes at `p` and at `q` have no common byte, or they are equal and this is permitted. -/
def CopyTest.permits {w : Nat} (strict : Bool) (n : Nat) (p q : BitVec w) : Prop :=
  strict = false ∧ p = q ∨ n ≤ (p - q).toNat ∧ (p - q).toNat + n ≤ 2 ^ w

/-- The words of LangRef, for two ranges that do not go around the end of the address space. -/
theorem CopyTest.permits_iff {w n : Nat} (strict : Bool) (p q : BitVec w) (pos : 0 < n) (hp : p.toNat + n ≤ 2 ^ w) (hq : q.toNat + n ≤ 2 ^ w) :
    CopyTest.permits strict n p q ↔ strict = false ∧ p = q ∨ p.toNat + n ≤ q.toNat ∨ q.toNat + n ≤ p.toNat := by
  unfold CopyTest.permits
  refine or_congr_right ?_
  rw [BitVec.toNat_sub]
  have lp := p.isLt
  have lq := q.isLt
  by_cases c : q.toNat ≤ p.toNat
  · rw [show 2 ^ w - q.toNat + p.toNat = p.toNat - q.toNat + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem CopyTest.below {w n : Nat} (d : BitVec w) (pos : 0 < n) (small : 2 * n ≤ 2 ^ w) :
    (d + BitVec.ofNat w (2 ^ w - n)).ult (BitVec.ofNat w (2 ^ w - 2 * n + 1)) = true ↔ n ≤ d.toNat ∧ d.toNat + n ≤ 2 ^ w := by
  have lt := d.isLt
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize d.toNat = T at *
  generalize 2 ^ w = M at *
  rw [Nat.mod_eq_of_lt (a := M - n) (by omega), Nat.mod_eq_of_lt (a := M - 2 * n + 1) (by omega)]
  by_cases c : T + (M - n) < M
  · rw [Nat.mod_eq_of_lt c]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **The test.** It is undefined exactly if an address is poison or if the ranges have some but not all bytes in common. With
    `strict` it is also undefined for equal ranges.
    Otherwise it changes only its own registers. -/
theorem CopyTest.program_runs (x : CopyTest) (strict : Bool) (o z : Nat) (pos : 0 < x.n) (small : 2 * x.n ≤ 2 ^ x.w)
    (new : (x.fresh o z).Nodup) (hd : x.d ∉ x.fresh o z) (hs : x.s ∉ x.fresh o z) (y : World) :
    match y.regs x.w x.d, y.regs x.w x.s with
    | .val p, .val q =>
      (CopyTest.permits strict x.n p q → ∃ r, runFixed (x.program strict o z) y = some ⟨r, y.mem⟩ ∧ ∀ w i, i ∉ x.fresh o z → r w i = y.regs w i) ∧
      (¬ CopyTest.permits strict x.n p q → runFixed (x.program strict o z) y = none)
    | _, _ => runFixed (x.program strict o z) y = none := by
  simp only [CopyTest.fresh, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at new hd hs
  obtain ⟨⟨tc, tu, tm, ta, te, tk, to, tz⟩, ⟨cu, cm, ca, ce, ck, co, cz⟩, ⟨um, ua, ue, uk, uo, uz⟩, ⟨ma, me, mk, mo, mz⟩,
    ⟨ae, ak, ao, az⟩, ⟨ek, eo, ez⟩, ⟨ko, kz⟩, oz⟩ := new
  obtain ⟨dt, dc, du, dm, da, de, dk, d_o, dz⟩ := hd
  obtain ⟨st, sc, su, sm, sa, se, sk, so, sz⟩ := hs
  let r₁ := y.regs.set x.w x.t (Op.sub.eval (y.regs x.w x.d) (y.regs x.w x.s))
  let r₂ := r₁.set x.w x.c (.val (BitVec.ofNat x.w (2 ^ x.w - x.n)))
  let r₃ := r₂.set x.w x.u (Op.add.eval (r₂ x.w x.t) (r₂ x.w x.c))
  let r₄ := r₃.set x.w x.m (.val (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)))
  let r₅ := r₄.set 1 x.a (compareVal .ult (r₄ x.w x.u) (r₄ x.w x.m))
  let r₆ := r₅.set 1 x.e (compareVal .eq (r₅ x.w x.d) (r₅ x.w x.s))
  let r₇ := r₆.set 1 x.k (Op.or.eval (r₆ 1 (if strict then x.a else x.e)) (r₆ 1 x.a))
  let r₈ := r₇.set 1 o (.val 1)
  let r₉ := r₈.set 1 z ((testDivision z o x.k).e.eval r₈.env)
  have run : runFixed (x.program strict o z) y = if (testDivision z o x.k).e.traps r₈.env = true then none else some ⟨r₉, y.mem⟩ := by
    have div : (testDivision z o x.k).exec r₈ = if (testDivision z o x.k).e.traps r₈.env = true then none else some r₉ := rfl
    show (((testDivision z o x.k).exec r₈).map (World.mk · y.mem)).bind (runFixed []) = _
    rw [div]
    split <;> rfl
  have keep : ∀ w i, i ∉ x.fresh o z → r₉ w i = y.regs w i := by
    intro w i no
    simp only [CopyTest.fresh, List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := no
    have o1 : ∀ (s : Regs) (v j : Nat) (a : Value v), i ≠ j → (s.set v j a) w i = s w i := fun s v j a ne =>
      Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => ne e
    exact (o1 _ _ _ _ n9).trans <| (o1 _ _ _ _ n8).trans <| (o1 _ _ _ _ n7).trans <| (o1 _ _ _ _ n6).trans <|
      (o1 _ _ _ _ n5).trans <| (o1 _ _ _ _ n4).trans <| (o1 _ _ _ _ n3).trans <| (o1 _ _ _ _ n2).trans (o1 _ _ _ _ n1)
  let far := compareVal .ult
      (Op.add.eval (Op.sub.eval (y.regs x.w x.d) (y.regs x.w x.s)) (.val (BitVec.ofNat x.w (2 ^ x.w - x.n))))
      (.val (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)))
  have good : r₈ 1 x.k = Op.or.eval (if strict then far else compareVal .eq (y.regs x.w x.d) (y.regs x.w x.s)) far := by
    have o1 : ∀ (s : Regs) (w i v j : Nat) (a : Value v), i ≠ j → (s.set v j a) w i = s w i := fun s w i v j a ne =>
      Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => ne e
    have ca' : r₄ x.w x.u = r₃ x.w x.u := o1 _ _ _ _ _ _ um
    have t' : r₂ x.w x.t = Op.sub.eval (y.regs x.w x.d) (y.regs x.w x.s) := (o1 _ _ _ _ _ _ tc).trans (Regs.set_same ..)
    have c' : r₂ x.w x.c = .val (BitVec.ofNat x.w (2 ^ x.w - x.n)) := Regs.set_same ..
    have u' : r₃ x.w x.u = Op.add.eval (r₂ x.w x.t) (r₂ x.w x.c) := Regs.set_same ..
    have m' : r₄ x.w x.m = .val (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)) := Regs.set_same ..
    have a' : r₆ 1 x.a = compareVal .ult (r₄ x.w x.u) (r₄ x.w x.m) := (o1 _ _ _ _ _ _ ae).trans (Regs.set_same ..)
    have d' : r₅ x.w x.d = y.regs x.w x.d :=
      (o1 _ _ _ _ _ _ da).trans ((o1 _ _ _ _ _ _ dm).trans ((o1 _ _ _ _ _ _ du).trans ((o1 _ _ _ _ _ _ dc).trans (o1 _ _ _ _ _ _ dt))))
    have s' : r₅ x.w x.s = y.regs x.w x.s :=
      (o1 _ _ _ _ _ _ sa).trans ((o1 _ _ _ _ _ _ sm).trans ((o1 _ _ _ _ _ _ su).trans ((o1 _ _ _ _ _ _ sc).trans (o1 _ _ _ _ _ _ st))))
    have e' : r₆ 1 x.e = compareVal .eq (r₅ x.w x.d) (r₅ x.w x.s) := Regs.set_same ..
    have k' : r₈ 1 x.k = Op.or.eval (r₆ 1 (if strict then x.a else x.e)) (r₆ 1 x.a) := (o1 _ _ _ _ _ _ ko).trans (Regs.set_same ..)
    have far' : r₆ 1 x.a = far := by rw [a', ca', m', u', t', c']
    rw [k']
    cases strict
    · simp only [Bool.false_eq_true, ite_false]; rw [e', far', d', s']
    · simp only [ite_true]; rw [far']
  rw [run]
  cases ed : y.regs x.w x.d with
  | poison =>
    have bad : (testDivision z o x.k).e.traps r₈.env = true := by
      by_cases c : (testDivision z o x.k).e.traps r₈.env = true
      · exact c
      · have h := testDivision_one (s := r₈) (z := z) (o := o) (by simpa using c)
        rw [good] at h
        simp only [far, ed] at h
        cases strict <;> cases h
    simp [bad]
  | val p =>
    cases es : y.regs x.w x.s with
    | poison =>
      have bad : (testDivision z o x.k).e.traps r₈.env = true := by
        by_cases c : (testDivision z o x.k).e.traps r₈.env = true
        · exact c
        · have h := testDivision_one (s := r₈) (z := z) (o := o) (by simpa using c)
          rw [good] at h
          simp only [far, ed, es] at h
          cases strict <;> cases h
      simp [bad]
    | val q =>
      have value : r₈ 1 x.k = .val (BitVec.ofBool (if strict then
          (p - q + BitVec.ofNat x.w (2 ^ x.w - x.n)).ult (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)) else p == q) ||| BitVec.ofBool
          ((p - q + BitVec.ofNat x.w (2 ^ x.w - x.n)).ult (BitVec.ofNat x.w (2 ^ x.w - 2 * x.n + 1)))) := by
        rw [good]
        simp only [far, ed, es]
        cases strict <;> rfl
      have small' := CopyTest.below (p - q) pos small
      have one : r₈ 1 x.k = .val 1 ↔ CopyTest.permits strict x.n p q := by
        rw [value]
        unfold CopyTest.permits
        rw [← small']
        have bit : ∀ a b : Bool, (Value.val (BitVec.ofBool a ||| BitVec.ofBool b) : Value 1) = .val 1 ↔ a = true ∨ b = true := by
          intro a b
          rw [Value.val.injEq]
          revert a b
          decide
        rw [bit]
        cases strict <;> simp
      constructor
      · intro ok
        have safe := testDivision_safe (z := z) (o := o) (one.2 ok)
        exact ⟨r₉, by simp [safe], keep⟩
      · intro no
        have bad : (testDivision z o x.k).e.traps r₈.env = true := by
          by_cases c : (testDivision z o x.k).e.traps r₈.env = true
          · exact c
          · exact absurd (one.1 (testDivision_one (z := z) (o := o) (by simpa using c))) no
        simp [bad]

/-! ## Fills -/

/-- The number with `n` bytes 1. -/
def ones : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 256 * ones n

theorem ones_top : ∀ n, 255 * ones n + 1 = 256 ^ n
  | 0 => rfl
  | n+1 => by have := ones_top n; rw [ones, Nat.pow_succ]; omega

theorem ones_digit {x : Nat} (hx : x < 256) : ∀ {n i : Nat}, i < n → x * ones n / 256 ^ i % 256 = x
  | n+1, 0, _ => by
    rw [ones, Nat.pow_zero, Nat.div_one, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x 256, Nat.mul_assoc]
    omega
  | n+1, i+1, h => by
    have e : x * ones (n + 1) / 256 = x * ones n := by
      rw [ones, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x 256, Nat.mul_assoc]
      omega
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul, e]
    exact ones_digit hx (by omega)

/-- The value that the importer stores. A constant byte gives the same number at once. -/
def fillValue (n : Nat) (x : Value 8) : Value (8 * n) :=
  match x with
  | .poison => .poison
  | .val v => .val (BitVec.ofNat (8 * n) v.toNat * BitVec.ofNat (8 * n) (ones n))

theorem fillValue_byte {n i : Nat} (x : Value 8) (hi : i < n) : byteOf (fillValue n x) i = x := by
  cases x with
  | poison => rfl
  | val v =>
    have lt := v.isLt
    have top := ones_top n
    have bound : v.toNat * ones n < 256 ^ n := by
      have := Nat.mul_le_mul_right (ones n) (show v.toNat ≤ 255 by omega)
      omega
    have wide : (256 : Nat) ^ n = 2 ^ (8 * n) := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    have big : 256 ≤ 256 ^ n := Nat.le_self_pow (by omega) 256
    show Value.val (BitVec.ofNat 8 ((BitVec.ofNat (8 * n) v.toNat * BitVec.ofNat (8 * n) (ones n)).toNat / 256 ^ i)) = .val v
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← wide, Nat.mod_eq_of_lt (a := v.toNat) (by omega),
      Nat.mod_eq_of_lt (a := ones n) (by omega), Nat.mod_eq_of_lt bound]
    exact ones_digit lt hi

theorem MemoryState.filled_spec (m : MemoryState) (big : Bool) (st b n : Nat) (x : Value 8) :
    m.store st b n big (fillValue n x) = m.filled st b n x := by
  refine MemoryState.same rfl fun t c => ?_
  simp only [MemoryState.store, MemoryState.filled]
  split
  · rename_i k
    exact fillValue_byte (i := slot big n (c - b)) x (slot_lt (by omega))
  · rfl

/-- The instructions of the importer before the store give this value. -/
theorem fillValue_eval (n b i k : Nat) (s : Regs) (h : s (8 * n) i = .val (BitVec.ofNat (8 * n) (ones n)))
    (hb : s (8 * n) b = (Expr.resize (n := 8 * n) (m := 8) false (.input k)).eval s.env) :
    (Expr.bin .mul (.input b) (.input i)).eval s.env = fillValue n (s 8 k) := by
  simp only [Expr.eval, Regs.env] at hb ⊢
  rw [hb, h]
  cases s 8 k with
  | poison => rfl
  | val v => simp [resizeVal, fillValue, Op.eval, strict, BitVec.ofNat_toNat]

/-- **G_MEMSET.** The result is undefined exactly if the range has a wrong address or a byte without a permission. Otherwise
    each byte of the range gets the byte, and no other byte changes. -/
theorem fill_runs {n : Nat} (e : MemoryEffect) (he : e.kind = .store) (hs : e.size = n) (hw : e.w = 8 * n)
    (b : Value 8) (x : World) (hv : ∀ i, i < n → byteOf (x.regs e.w e.reg) i = b) :
    e.run x = match e.cell x.regs with
      | some a => if x.mem.allows 2 e.place.view a n = true then some ⟨x.regs, x.mem.filled e.place.store a n b⟩ else none
      | none => none := by
  subst hs
  unfold MemoryEffect.run
  cases c : e.cell x.regs with
  | none => rfl
  | some a =>
    have same : x.mem.store e.place.store a e.size e.big (x.regs e.w e.reg) = x.mem.filled e.place.store a e.size b := by
      refine MemoryState.same rfl fun t c => ?_
      simp only [MemoryState.store, MemoryState.filled]
      split
      · exact hv (slot e.big e.size (c - a)) (slot_lt (by omega))
      · rfl
    simp only [he, MemoryEffect.level, reduceCtorEq, ite_false, same]

end GMIR
