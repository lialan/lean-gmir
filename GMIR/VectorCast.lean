import GMIR.Vector

/-!
Bit conversions of fixed-length vectors (Phase 2.7, C6).

`G_BITCAST` between a vector and an integer, or between two vectors, puts the same
bits in lanes of another width. `G_UNMERGE_VALUES` of a vector does the same with
one result for each part. This file states them for a little-endian layout: lane 0
has the lowest bits. GMIR.Endian adapts this tree to either lane order.

`Lanes.regroup` is the typed operation. A lane of the result is poison if one of
its bits comes from a poison lane, and else it has exactly the bits at its place.
`Cast.lower_sound` proves that the instructions of the importer
(`integration/region_vector_ops.py`) compute it, for each number of lanes, each
width and each poison lane: a split of each lane into equal pieces with
`G_LSHR` and `G_TRUNC`, and then levels of `G_MERGE_VALUES`.

The laws at the end say when a round trip gives the vector back. It does for
defined lanes. It does not for a vector with a poison lane, if a wider lane
joins that lane with another one.
-/

namespace GMIR
open VectorOp (number number_sound number_length upFrom Outside Same run_append)

namespace Lanes
variable {v w u : Nat}

/-- Bit `i` of one value. A poison value has no bits. -/
def valueBit (x : Value v) (i : Nat) : Option Bool :=
  match x with
  | .poison => none
  | .val x => some (x.getLsbD i)

/-- Bit `i` of all lanes together. Lane 0 has the lowest bits. -/
def bit (xs : Lanes v) (i : Nat) : Option Bool := valueBit (xs.lane (i / v)) (i % v)

/-- The value with the bits `f 0`, `f 1` and so on. It is poison if one of them is missing. -/
def gather (w : Nat) (f : Nat → Option Bool) : Value w :=
  if ∀ i, i < w → (f i).isSome then
    .val ((BitVec.ofBoolListLE ((List.range w).map fun i => (f i).getD false)).setWidth w)
  else .poison

/-- `m` lanes of width `w` with the same bits. -/
def regroup (w m : Nat) (xs : Lanes v) : Lanes w :=
  (List.range m).map fun k => gather w fun i => xs.bit (k * w + i)

/-- The meaning of `gather`, without a list of bits. -/
def Holds (y : Value w) (f : Nat → Option Bool) : Prop :=
  match y with
  | .poison => ∃ i, i < w ∧ f i = none
  | .val z => ∀ i, i < w → f i = some (z.getLsbD i)

theorem gather_holds (w : Nat) (f : Nat → Option Bool) : Holds (gather w f) f := by
  unfold gather
  split
  · rename_i all
    intro i hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (all i hi)
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD, hi, hb]
  · rename_i some
    obtain ⟨i, h⟩ := Classical.not_forall.1 some
    obtain ⟨hi, h⟩ := Classical.not_imp.1 h
    exact ⟨i, hi, by simpa using h⟩

theorem Holds.unique {f : Nat → Option Bool} {x y : Value w} (h : Holds x f) (g : Holds y f) : x = y := by
  cases x with
  | poison =>
    obtain ⟨i, hi, e⟩ := h
    cases y with
    | poison => rfl
    | val y => rw [g i hi] at e; exact absurd e (by simp)
  | val x =>
    cases y with
    | poison =>
      obtain ⟨i, hi, e⟩ := g
      rw [h i hi] at e
      exact absurd e (by simp)
    | val y =>
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have := (h i hi).symm.trans (g i hi)
      simpa using this

theorem Holds.eq {f : Nat → Option Bool} {x : Value w} (h : Holds x f) : x = gather w f :=
  h.unique (gather_holds w f)

theorem gather_congr {f g : Nat → Option Bool} (h : ∀ i, i < w → f i = g i) : gather w f = gather w g := by
  apply Holds.eq
  have := gather_holds w f
  revert this
  cases gather w f with
  | poison => rintro ⟨i, hi, e⟩; exact ⟨i, hi, (h i hi) ▸ e⟩
  | val z => intro all i hi; rw [← h i hi]; exact all i hi

theorem value_holds (x : Value v) (pos : 0 < v) : Holds x (valueBit x) := by
  cases x with
  | poison => exact ⟨0, pos, rfl⟩
  | val x => intro i _; rfl

theorem bit_lane (xs : Lanes v) (k i : Nat) (h : i < v) : xs.bit (k * v + i) = valueBit (xs.lane k) i := by
  have pos : 0 < v := by omega
  unfold bit
  rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.add_zero]

theorem regroup_length (w m : Nat) (xs : Lanes v) : (regroup w m xs).length = m := by simp [regroup]

theorem regroup_lane (w m : Nat) (xs : Lanes v) (k : Nat) (h : k < m) :
    (regroup w m xs).lane k = gather w fun i => xs.bit (k * w + i) := by
  simp [regroup, lane, List.getD, h]

/-- Lanes with the same width do not change. -/
theorem regroup_self (xs : Lanes v) (pos : 0 < v) : regroup v xs.length xs = xs := by
  apply List.ext_getElem?
  intro k
  by_cases h : k < xs.length
  · have e : xs[k] = gather v fun i => xs.bit (k * v + i) := by
      rw [gather_congr fun i hi => bit_lane xs k i hi]
      have : xs.lane k = xs[k] := by simp [lane, List.getD, h]
      rw [this]
      exact (value_holds _ pos).eq
    simp [regroup, h, ← e]
  · simp [regroup, h]

/-- A detour over lanes of the width `u` changes nothing if `u` divides `w`. In general it does: a wide lane
    joins poison with bits that are not poison. -/
theorem regroup_regroup (xs : Lanes v) (c m N : Nat) (pos : 0 < u) (enough : m * c ≤ N) :
    regroup (c * u) m (regroup u N xs) = regroup (c * u) m xs := by
  unfold regroup
  apply List.map_congr_left
  intro k hk
  have hk : k < m := List.mem_range.1 hk
  change gather (c * u) (fun i => (regroup u N xs).bit (k * (c * u) + i)) = _
  -- The block of the bit `i` of the wide lane.
  have block : ∀ i, i < c * u → ∃ b r, b < c ∧ r < u ∧ i = b * u + r := fun i hi =>
    ⟨i / u, i % u, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ pos, by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod i u).symm⟩
  have index : ∀ b r, k * (c * u) + (b * u + r) = (k * c + b) * u + r := fun b r => by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have mid : ∀ b r, b < c → r < u → (regroup u N xs).bit (k * (c * u) + (b * u + r)) =
      valueBit (gather u fun j => xs.bit ((k * c + b) * u + j)) r := fun b r hb hr => by
    have lt : k * c + b < N := by
      have : (k + 1) * c ≤ m * c := Nat.mul_le_mul_right c hk
      rw [Nat.add_mul] at this
      omega
    rw [index, bit_lane _ _ _ hr, regroup_lane _ _ _ _ lt]
  apply Holds.eq
  have all := gather_holds (c * u) fun i => (regroup u N xs).bit (k * (c * u) + i)
  revert all
  cases gather (c * u) fun i => (regroup u N xs).bit (k * (c * u) + i) with
  | poison =>
    rintro ⟨i, hi, e⟩
    obtain ⟨b, r, hb, hr, rfl⟩ := block i hi
    simp only [mid b r hb hr] at e
    have inner := gather_holds u fun j => xs.bit ((k * c + b) * u + j)
    revert e inner
    cases gather u fun j => xs.bit ((k * c + b) * u + j) with
    | val z => intro e; exact absurd e (by simp [valueBit])
    | poison =>
      rintro _ ⟨j, hj, none⟩
      refine ⟨b * u + j, ?_, by simpa only [index] using none⟩
      have : (b + 1) * u ≤ c * u := Nat.mul_le_mul_right u hb
      rw [Nat.add_mul] at this
      omega
  | val z =>
    intro all i hi
    have e := all i hi
    obtain ⟨b, r, hb, hr, rfl⟩ := block i hi
    simp only [mid b r hb hr] at e
    have inner := gather_holds u fun j => xs.bit ((k * c + b) * u + j)
    revert e inner
    cases gather u fun j => xs.bit ((k * c + b) * u + j) with
    | poison => intro e; exact absurd e (by simp [valueBit])
    | val y =>
      intro e inner
      simp only [index]
      exact (inner r hr).trans e

end Lanes

/-! ## Instructions -/

/-- The lanes `src` of width `v`. Each lane has `q` pieces. `fans` are the levels of `G_MERGE_VALUES`:
    each level joins that many neighbors. -/
structure Cast where
  v : Nat
  q : Nat
  fans : List Nat
  src : List Nat

namespace Cast
open Lanes

/-- The operands of `G_MERGE_VALUES`, lowest first. -/
def pieces (u : Nat) : List Nat → Pieces u
  | [] => .last (.lit 0#u)
  | [x] => .last (.input x)
  | x :: y :: rest => .more (.input x) (pieces u (y :: rest))

/-- The constants, then the shifts of all lanes, then the pieces of all lanes. The lowest piece needs no shift. -/
def split (v q : Nat) (src : List Nat) (b : Nat) : List Inst :=
  number (v.log2 + 1) ((List.range (q - 1)).map fun j => .lit (BitVec.ofNat (v.log2 + 1) ((j + 1) * (v / q)))) b ++
  number v ((List.range (src.length * (q - 1))).map fun t =>
    .lshr (.input (src.getD (t / (q - 1)) 0)) (.input (b + t % (q - 1)) : Expr (v.log2 + 1))) (b + (q - 1)) ++
  number (v / q) ((List.range (src.length * q)).map fun t => .resize false (.input (if t % q = 0 then src.getD (t / q) 0
    else b + (q - 1) + (t / q * (q - 1) + (t % q - 1))) : Expr v)) (b + (q - 1) + src.length * (q - 1))

/-- The number of instructions of `split` before the pieces. -/
def before (q n : Nat) : Nat := (q - 1) + n * (q - 1)

def join (u p : Nat) (src : List Nat) (b : Nat) : List Inst :=
  number (p * u) ((List.range (src.length / p)).map fun k =>
    .merge (pieces u ((List.range p).map fun j => src.getD (k * p + j) 0))) b

/-- The levels from the width `u`. -/
def joins : List Nat → Nat → List Nat → Nat → List Inst
  | [], _, _, _ => []
  | p :: rest, u, src, b => join u p src b ++ joins rest (p * u) (upFrom (src.length / p) b) (b + src.length / p)

/-- The registers after the levels. -/
def joined : List Nat → List Nat → Nat → List Nat
  | [], src, _ => src
  | p :: rest, src, b => joined rest (upFrom (src.length / p) b) (b + src.length / p)

/-- The width of a lane after the levels. -/
def joinedWidth : List Nat → Nat → Nat
  | [], u => u
  | p :: rest, u => joinedWidth rest (p * u)

def width (c : Cast) : Nat := joinedWidth c.fans (c.v / c.q)

def lower (b : Nat) (c : Cast) : List Inst :=
  if c.q = 1 then joins c.fans c.v c.src b
  else
    let next := b + before c.q c.src.length
    split c.v c.q c.src b ++
      joins c.fans (c.v / c.q) (upFrom (c.src.length * c.q) next) (next + c.src.length * c.q)

def results (b : Nat) (c : Cast) : List Nat :=
  if c.q = 1 then joined c.fans c.src b
  else
    let next := b + before c.q c.src.length
    joined c.fans (upFrom (c.src.length * c.q) next) (next + c.src.length * c.q)

/-- Each level joins complete groups. -/
def Levels : List Nat → Nat → Prop
  | [], _ => True
  | p :: rest, n => 0 < p ∧ p ∣ n ∧ Levels rest (n / p)

/-- The pieces of a lane are equal, and the last level has complete lanes. -/
def Formed (c : Cast) : Prop := 0 < c.q ∧ c.q ∣ c.v ∧ 0 < c.v / c.q ∧ Levels c.fans (c.src.length * c.q)

/-! ## The instructions compute the operation -/

/-- `number_sound` for a list that a position gives. -/
theorem range_sound {w : Nat} (n : Nat) (f : Nat → Expr w) (x : Nat → Value w) (b : Nat) (s : Regs)
    (ok : ∀ j, j < n → ∀ t : Regs, Same b n s t → (f j).traps t.env = false ∧ (f j).eval t.env = x j) :
    ∃ t, execInsts (number w ((List.range n).map f) b) s = some t ∧ (∀ j, j < n → t w (b + j) = x j) ∧
      Same b n s t := by
  obtain ⟨t, run, values, same⟩ := number_sound ((List.range n).map f) ((List.range n).map x) b s (by simp) (by
    intro k e y he hy t st
    simp only [List.getElem?_map, Option.map_eq_some_iff] at he hy
    obtain ⟨j, hj, rfl⟩ := he
    obtain ⟨j', hj', rfl⟩ := hy
    obtain rfl : j = j' := by rw [hj] at hj'; exact Option.some.inj hj'
    exact ok j (List.mem_range.1 (List.mem_of_getElem? hj)) t (by simpa using st))
  refine ⟨t, run, fun j hj => ?_, by simpa using same⟩
  have := congrArg (·[j]?) values
  simpa [upFrom, hj] using this

theorem lane_map {u : Nat} (s : Regs) (src : List Nat) (k : Nat) (h : k < src.length) :
    Lanes.lane (src.map (s u)) k = s u (src.getD k 0) := by
  simp [Lanes.lane, List.getD, h]

/-- One piece of a lane. -/
theorem piece_holds {v g : Nat} (x : Value v) (j : Nat) (pos : 0 < g) (fits : (j + 1) * g ≤ v) :
    Holds (resizeVal (w := g) false (shift (· >>> ·) x (.val (BitVec.ofNat (v.log2 + 1) (j * g)))))
      fun i => valueBit x (j * g + i) := by
  rw [Nat.add_mul] at fits
  cases x with
  | poison => exact ⟨0, pos, rfl⟩
  | val x =>
    have small : (BitVec.ofNat (v.log2 + 1) (j * g)).toNat = j * g := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (by omega) Nat.lt_log2_self)
    have lt : j * g < v := by omega
    simp only [shift, small, lt, ite_true, resizeVal]
    intro i hi
    simp [valueBit, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi]

theorem low_holds {v g : Nat} (x : Value v) (pos : 0 < g) : Holds (resizeVal (w := g) false x) (valueBit x) := by
  cases x with
  | poison => exact ⟨0, pos, rfl⟩
  | val x => intro i hi; simp [valueBit, BitVec.getLsbD_setWidth, hi]

theorem split_length (v q : Nat) (src : List Nat) (b : Nat) :
    (split v q src b).length = before q src.length + src.length * q := by
  simp [split, before, number_length, Nat.add_assoc]

theorem split_sound (v q : Nat) (src : List Nat) (b : Nat) (s : Regs) (two : 2 ≤ q) (div : q ∣ v) (pos : 0 < v / q)
    (fresh : ∀ r ∈ src, r < b) :
    ∃ t, execInsts (split v q src b) s = some t ∧
      (upFrom (src.length * q) (b + before q src.length)).map (t (v / q)) =
        regroup (v / q) (src.length * q) (src.map (s v)) ∧
      Same b (before q src.length + src.length * q) s t := by
  obtain ⟨g, hv⟩ := div
  have hg : v / q = g := by rw [hv]; exact Nat.mul_div_cancel_left g (by omega)
  rw [hg] at pos ⊢
  have low : ∀ i, i < src.length → src.getD i 0 < b := fun i hi => fresh _ (VectorOp.getD_mem hi)
  obtain ⟨t1, r1, v1, s1⟩ := range_sound (q - 1)
    (fun j => (.lit (BitVec.ofNat (v.log2 + 1) ((j + 1) * g)) : Expr (v.log2 + 1)))
    (fun j => .val (BitVec.ofNat (v.log2 + 1) ((j + 1) * g))) b s (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have q1 : 0 < q - 1 := by omega
  obtain ⟨t2, r2, v2, s2⟩ := range_sound (src.length * (q - 1))
    (fun t => (.lshr (.input (src.getD (t / (q - 1)) 0)) (.input (b + t % (q - 1)) : Expr (v.log2 + 1)) : Expr v))
    (fun t => shift (· >>> ·) (s v (src.getD (t / (q - 1)) 0))
      (.val (BitVec.ofNat (v.log2 + 1) ((t % (q - 1) + 1) * g)))) (b + (q - 1)) t1 (by
    intro j hj t st
    have lane : j / (q - 1) < src.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have rest : j % (q - 1) < q - 1 := Nat.mod_lt _ q1
    refine ⟨rfl, ?_⟩
    show shift _ (t v (src.getD (j / (q - 1)) 0)) (t (v.log2 + 1) (b + j % (q - 1))) = _
    rw [st _ _ (Or.inl (by have := low _ lane; omega)), st _ _ (Or.inl (by omega)), v1 _ rest,
      s1 _ _ (Or.inl (low _ lane))])
  have s12 : Same b (before q src.length) s t2 := s1.trans s2 (Nat.le_refl _)
  obtain ⟨t3, r3, v3, s3⟩ := range_sound (src.length * q)
    (fun t => (.resize false (.input (if t % q = 0 then src.getD (t / q) 0
      else b + (q - 1) + (t / q * (q - 1) + (t % q - 1))) : Expr v) : Expr g))
    (fun t => gather g fun i => bit (src.map (s v)) (t * g + i)) (b + (q - 1) + src.length * (q - 1)) t2 (by
    intro j hj t st
    have lane : j / q < src.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have rest : j % q < q := Nat.mod_lt _ (by omega)
    refine ⟨rfl, Holds.eq ?_⟩
    have fits : (j % q + 1) * g ≤ v := by rw [hv]; exact Nat.mul_le_mul_right g rest
    -- The bits of the piece are bits of one lane.
    have place : ∀ i, i < g → bit (src.map (s v)) (j * g + i) = valueBit (s v (src.getD (j / q) 0)) (j % q * g + i) := by
      intro i hi
      have e : j * g + i = j / q * v + (j % q * g + i) := by
        have := congrArg (· * g) (Nat.div_add_mod j q)
        simp only [Nat.add_mul] at this
        rw [← Nat.add_assoc, hv, ← this]
        congr 2
        rw [Nat.mul_comm q, Nat.mul_assoc]
      rw [e, bit_lane _ _ _ (by rw [Nat.add_mul] at fits; omega), lane_map _ _ _ lane]
    have holds : Holds (resizeVal (w := g) false (t v (if j % q = 0 then src.getD (j / q) 0
        else b + (q - 1) + (j / q * (q - 1) + (j % q - 1))))) fun i => valueBit (s v (src.getD (j / q) 0)) (j % q * g + i) := by
      by_cases z : j % q = 0
      · simp only [z, ite_true, Nat.zero_mul, Nat.zero_add]
        rw [st _ _ (Or.inl (by have := low _ lane; omega)), s12 _ _ (Or.inl (low _ lane))]
        exact low_holds _ pos
      · simp only [z, ite_false]
        have small : j / q * (q - 1) + (j % q - 1) < src.length * (q - 1) := by
          have : (j / q + 1) * (q - 1) ≤ src.length * (q - 1) := Nat.mul_le_mul_right _ lane
          rw [Nat.add_mul] at this
          omega
        rw [st _ _ (Or.inl (by omega)), v2 _ small]
        have less : j % q - 1 < q - 1 := by omega
        have d : (j / q * (q - 1) + (j % q - 1)) / (q - 1) = j / q := by
          rw [Nat.mul_comm, Nat.mul_add_div q1, Nat.div_eq_of_lt less, Nat.add_zero]
        have m : (j / q * (q - 1) + (j % q - 1)) % (q - 1) + 1 = j % q := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
          omega
        rw [d, m]
        exact piece_holds _ _ pos fits
    revert holds
    show Holds (resizeVal false (t v _)) _ → Holds (resizeVal false (t v _)) _
    generalize resizeVal (w := g) false (t v (if j % q = 0 then src.getD (j / q) 0
        else b + (q - 1) + (j / q * (q - 1) + (j % q - 1)))) = y
    cases y with
    | poison => rintro ⟨i, hi, e⟩; exact ⟨i, hi, (place i hi).trans e⟩
    | val y => intro all i hi; exact (place i hi).trans (all i hi))
  have s3' : Same (b + before q src.length) (src.length * q) t2 t3 := by
    rw [before, ← Nat.add_assoc]; exact s3
  refine ⟨t3, ?_, ?_, s12.trans s3' (Nat.le_refl _)⟩
  · unfold split
    rw [hg, run_append ((run_append r1).trans r2)]
    exact r3
  · simp only [upFrom, List.map_map, regroup]
    apply List.map_congr_left
    intro j hj
    have := v3 j (List.mem_range.1 hj)
    simpa [before, Nat.add_assoc] using this

/-- `G_MERGE_VALUES`: the lowest operand first. -/
theorem pieces_holds (u w : Nat) (t : Regs) (pos : 0 < u) : ∀ xs : List Nat, xs ≠ [] →
    (Value.poison ∈ xs.map (t u) → (pieces u xs).eval (w := w) t.env = .poison) ∧
    (Value.poison ∉ xs.map (t u) → ∃ z : BitVec w, (pieces u xs).eval t.env = .val z ∧
      ∀ i, i < w → z.getLsbD i = ((bit (xs.map (t u)) i).getD false))
  | [], ne => absurd rfl ne
  | [x], _ => by
    have e : (pieces u [x]).eval (w := w) t.env = resizeVal false (t u x) := rfl
    rw [e]
    cases h : t u x with
    | poison => exact ⟨fun _ => rfl, fun no => absurd (by simp [h]) no⟩
    | val y =>
      refine ⟨fun yes => absurd yes (by simp [h]), fun _ => ⟨y.setWidth w, rfl, fun i hi => ?_⟩⟩
      rw [BitVec.getLsbD_setWidth]
      simp only [hi, decide_true, Bool.true_and, bit, List.map_cons, List.map_nil, h]
      by_cases lt : i < u
      · simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, lane, valueBit]
      · have : 0 < i / u := Nat.div_pos (Nat.le_of_not_lt lt) pos
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 this)
        rw [hk]
        simp [lane, valueBit, BitVec.getLsbD_of_ge y i (Nat.le_of_not_lt lt)]
  | x :: y :: rest, _ => by
    obtain ⟨bad, good⟩ := pieces_holds u w t pos (y :: rest) (by simp)
    have e : (pieces u (x :: y :: rest)).eval (w := w) t.env =
        match t u x, (pieces u (y :: rest)).eval (w := w) t.env with
        | .val a, .val b => .val (a.setWidth w ||| (b <<< u))
        | _, _ => .poison := rfl
    rw [e]
    cases h : t u x with
    | poison => exact ⟨fun _ => rfl, fun no => absurd (by simp [h]) no⟩
    | val a =>
      constructor
      · intro yes
        rw [List.map_cons, h] at yes
        rw [bad (by simpa using yes)]
      · intro no
        rw [List.map_cons, h] at no
        obtain ⟨z, hz, bits⟩ := good (by simpa using no)
        rw [hz]
        refine ⟨_, rfl, fun i hi => ?_⟩
        rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
        simp only [hi, decide_true, Bool.true_and, bit, List.map_cons, h]
        by_cases lt : i < u
        · simp [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, lane, valueBit, lt]
        · have ge := Nat.le_of_not_lt lt
          have d : i / u = (i - u) / u + 1 := by
            rw [← Nat.add_div_right _ pos, Nat.sub_add_cancel ge]
          have m : i % u = (i - u) % u := (Nat.mod_eq_sub_mod ge)
          rw [d, m, BitVec.getLsbD_of_ge a i ge]
          simp only [lt, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
          rw [bits (i - u) (by omega)]
          simp [bit, lane, List.getD]

theorem join_sound (u p : Nat) (src : List Nat) (b : Nat) (s : Regs) (pos : 0 < u) (hp : 0 < p) (div : p ∣ src.length)
    (fresh : ∀ r ∈ src, r < b) :
    ∃ t, execInsts (join u p src b) s = some t ∧
      (upFrom (src.length / p) b).map (t (p * u)) = regroup (p * u) (src.length / p) (src.map (s u)) ∧
      Same b (src.length / p) s t := by
  obtain ⟨m, hm⟩ := div
  have hn : src.length / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp
  rw [hn]
  obtain ⟨t, run, values, same⟩ := range_sound m
    (fun k => (.merge (pieces u ((List.range p).map fun j => src.getD (k * p + j) 0)) : Expr (p * u)))
    (fun k => gather (p * u) fun i => bit (src.map (s u)) (k * (p * u) + i)) b s (by
    intro k hk t st
    refine ⟨rfl, Holds.eq ?_⟩
    have inside : ∀ j, j < p → k * p + j < src.length := fun j hj => by
      have : (k + 1) * p ≤ m * p := Nat.mul_le_mul_right p hk
      rw [Nat.add_mul] at this
      rw [hm, Nat.mul_comm p]
      omega
    have regs : ((List.range p).map fun j => src.getD (k * p + j) 0).map (t u) =
        (List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      have lt := inside j (List.mem_range.1 hj)
      rw [lane_map _ _ _ lt]
      exact st _ _ (Or.inl (fresh _ (VectorOp.getD_mem lt)))
    have place : ∀ i, i < p * u → bit (src.map (s u)) (k * (p * u) + i) =
        bit ((List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)) i := by
      intro i hi
      have hj : i / u < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have e : k * (p * u) + i = (k * p + i / u) * u + i % u := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        congr 1
        rw [Nat.mul_comm]
        exact (Nat.div_add_mod i u).symm
      rw [e, bit_lane _ _ _ (Nat.mod_lt _ pos)]
      show _ = valueBit (Lanes.lane ((List.range p).map _) (i / u)) (i % u)
      congr 1
      simp [Lanes.lane, List.getD, hj]
    obtain ⟨bad, good⟩ := pieces_holds u (p * u) t pos ((List.range p).map fun j => src.getD (k * p + j) 0)
      (by simp; omega)
    rw [regs] at bad good
    show Holds ((pieces u _).eval t.env) _
    by_cases yes : Value.poison ∈ (List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)
    · rw [bad yes]
      obtain ⟨j, hj, e⟩ := List.mem_map.1 yes
      have hj := List.mem_range.1 hj
      have lt : j * u + 0 < p * u := by
        have : (j + 1) * u ≤ p * u := Nat.mul_le_mul_right u hj
        rw [Nat.add_mul] at this
        omega
      refine ⟨j * u + 0, lt, ?_⟩
      show bit (src.map (s u)) (k * (p * u) + (j * u + 0)) = none
      rw [place _ lt, bit_lane _ _ _ pos]
      have : Lanes.lane ((List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)) j = .poison := by
        rw [← e]; simp [Lanes.lane, List.getD, hj]
      rw [this]
      rfl
    · obtain ⟨z, hz, bits⟩ := good yes
      rw [hz]
      intro i hi
      show bit (src.map (s u)) (k * (p * u) + i) = some (z.getLsbD i)
      rw [place i hi, bits i hi]
      have hj : i / u < p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have lane : Lanes.lane ((List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)) (i / u) ≠ .poison := by
        intro e
        apply yes
        rw [← e]
        have : i / u < ((List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)).length := by simpa using hj
        rw [Lanes.lane, List.getD, List.getElem?_eq_getElem this]
        exact List.getElem_mem this
      unfold bit
      revert lane
      generalize Lanes.lane ((List.range p).map fun j => Lanes.lane (src.map (s u)) (k * p + j)) (i / u) = y
      cases y with
      | poison => intro no; exact absurd rfl no
      | val y => intro _; rfl)
  refine ⟨t, by unfold join; rw [hn]; exact run, ?_, same⟩
  simp only [upFrom, List.map_map, regroup]
  apply List.map_congr_left
  intro j hj
  exact values j (List.mem_range.1 hj)

theorem join_length (u p : Nat) (src : List Nat) (b : Nat) : (join u p src b).length = src.length / p := by
  simp [join, number_length]

theorem joinedWidth_dvd : ∀ (fans : List Nat) (u : Nat), ∃ c, joinedWidth fans u = c * u
  | [], u => ⟨1, by simp [joinedWidth]⟩
  | p :: rest, u => by
    obtain ⟨c, h⟩ := joinedWidth_dvd rest (p * u)
    exact ⟨c * p, by rw [joinedWidth, h, Nat.mul_assoc]⟩

theorem joined_total : ∀ (fans src : List Nat) (u b : Nat), Levels fans src.length →
    (joined fans src b).length * joinedWidth fans u = src.length * u
  | [], _, _, _, _ => rfl
  | p :: rest, src, u, b, ok => by
    obtain ⟨hp, ⟨m, hm⟩, ok⟩ := ok
    have hn : src.length / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp
    have len : (upFrom (src.length / p) b).length = src.length / p := by simp [upFrom]
    have := joined_total rest (upFrom (src.length / p) b) (p * u) (b + src.length / p) (by rw [len]; exact ok)
    rw [joined, joinedWidth, this, len, hn, hm, Nat.mul_comm p m, Nat.mul_assoc]

/-- All levels together are one regrouping. -/
theorem joins_sound : ∀ (fans src : List Nat) (u b : Nat) (s : Regs), 0 < u → Levels fans src.length →
    (∀ r ∈ src, r < b) →
    ∃ t, execInsts (joins fans u src b) s = some t ∧
      (joined fans src b).map (t (joinedWidth fans u)) =
        regroup (joinedWidth fans u) (joined fans src b).length (src.map (s u)) ∧
      Same b (joins fans u src b).length s t
  | [], src, u, b, s, pos, _, _ => by
    refine ⟨s, rfl, ?_, fun _ _ _ => rfl⟩
    have := regroup_self (src.map (s u)) pos
    rw [List.length_map] at this
    exact this.symm
  | p :: rest, src, u, b, s, pos, ok, fresh => by
    obtain ⟨hp, div, ok⟩ := ok
    obtain ⟨m, run, values, same⟩ := join_sound u p src b s pos hp div fresh
    have len : (upFrom (src.length / p) b).length = src.length / p := by simp [upFrom]
    have pos' : 0 < p * u := Nat.mul_pos hp pos
    have ok' : Levels rest (upFrom (src.length / p) b).length := by rw [len]; exact ok
    obtain ⟨t, run', values', same'⟩ := joins_sound rest (upFrom (src.length / p) b) (p * u) (b + src.length / p) m pos'
      ok' (by
        intro r hr
        simp only [upFrom, List.mem_map, List.mem_range] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        omega)
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [joins, run_append run]; exact run'
    · show (joined rest _ _).map (t (joinedWidth rest (p * u))) = _
      rw [values', values]
      have total := joined_total rest (upFrom (src.length / p) b) (p * u) (b + src.length / p) ok'
      obtain ⟨c, hc⟩ := joinedWidth_dvd rest (p * u)
      show regroup (joinedWidth rest (p * u)) _ _ = regroup (joinedWidth rest (p * u)) _ _
      rw [hc] at total ⊢
      refine regroup_regroup _ c _ _ pos' (Nat.le_of_mul_le_mul_right (Nat.le_of_eq ?_) pos')
      rw [Nat.mul_assoc, total, len]
    · refine same.trans same' ?_
      rw [joins, List.length_append, join_length]
      exact Nat.le_refl _

/-- **The instructions of a bit conversion compute it**, and change no other register. -/
theorem lower_sound (c : Cast) (b : Nat) (s : Regs) (formed : c.Formed) (fresh : ∀ r ∈ c.src, r < b) :
    ∃ t, execInsts (c.lower b) s = some t ∧
      (c.results b).map (t c.width) = regroup c.width (c.results b).length (c.src.map (s c.v)) ∧
      Same b (c.lower b).length s t := by
  obtain ⟨v, q, fans, src⟩ := c
  obtain ⟨hq, div, pos, ok⟩ := formed
  simp only at hq div pos ok fresh
  by_cases one : q = 1
  · subst one
    simp only [Nat.div_one, Nat.mul_one] at pos ok
    have all : ∀ g, g = v → ∃ t, execInsts (joins fans v src b) s = some t ∧
        (joined fans src b).map (t (joinedWidth fans g)) =
          regroup (joinedWidth fans g) (joined fans src b).length (src.map (s v)) ∧
        Same b (joins fans v src b).length s t := by
      rintro _ rfl
      exact joins_sound fans src _ b s pos ok fresh
    exact all (v / 1) (Nat.div_one v)
  · simp only [lower, results, width, one, ite_false]
    obtain ⟨m, run, values, same⟩ := split_sound v q src b s (by omega) div pos fresh
    have len : (upFrom (src.length * q) (b + before q src.length)).length = src.length * q := by simp [upFrom]
    have ok' : Levels fans (upFrom (src.length * q) (b + before q src.length)).length := by rw [len]; exact ok
    obtain ⟨t, run', values', same'⟩ := joins_sound fans (upFrom (src.length * q) (b + before q src.length)) (v / q)
      (b + before q src.length + src.length * q) m pos ok' (by
        intro r hr
        simp only [upFrom, List.mem_map, List.mem_range] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        omega)
    refine ⟨t, (run_append run).trans run', ?_, ?_⟩
    · rw [values', values]
      have total := joined_total fans (upFrom (src.length * q) (b + before q src.length)) (v / q)
        (b + before q src.length + src.length * q) ok'
      obtain ⟨c, hc⟩ := joinedWidth_dvd fans (v / q)
      rw [hc] at total ⊢
      refine regroup_regroup _ c _ _ pos (Nat.le_of_mul_le_mul_right (Nat.le_of_eq ?_) pos)
      rw [Nat.mul_assoc, total, len]
    · refine same.trans (m := (joins fans (v / q) (upFrom (src.length * q) (b + before q src.length))
        (b + before q src.length + src.length * q)).length) ?_ (by rw [List.length_append, split_length]; exact Nat.le_refl _)
      rw [← Nat.add_assoc]
      exact same'

end Cast

/-! ## Round trips -/

namespace Lanes
variable {v : Nat}

/-- 27C15: a detour over `m` wider lanes gives a vector without poison back. `c * v` is the width of a wide lane. -/
theorem round_trip (xs : Lanes v) (c m : Nat) (pos : 0 < v) (total : xs.length = m * c)
    (defined : ∀ x ∈ xs, x ≠ .poison) : regroup v xs.length (regroup (c * v) m xs) = xs := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < xs.length
  · have hc : 0 < c := Nat.pos_of_ne_zero fun e => by subst e; omega
    have some_bit : ∀ j, j < xs.length → ∀ i, i < v → (xs.bit (j * v + i)).isSome := by
      intro j hj i hi
      rw [bit_lane _ _ _ hi]
      have : xs.lane j = xs[j] := by simp [lane, List.getD, hj]
      rw [this]
      have ne := defined _ (List.getElem_mem hj)
      revert ne
      cases xs[j] with
      | poison => intro ne; exact absurd rfl ne
      | val x => intro _; rfl
    have big : k / c < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have rest : k % c < c := Nat.mod_lt _ hc
    have e : gather v (fun i => (regroup (c * v) m xs).bit (k * v + i)) = xs[k] := by
      have own : xs[k] = gather v fun i => xs.bit (k * v + i) := by
        rw [gather_congr fun i hi => bit_lane xs k i hi]
        have : xs.lane k = xs[k] := by simp [lane, List.getD, hk]
        rw [this]
        exact (value_holds _ pos).eq
      rw [own]
      apply gather_congr
      intro i hi
      have inner : k % c * v + i < c * v := by
        have : (k % c + 1) * v ≤ c * v := Nat.mul_le_mul_right v rest
        rw [Nat.add_mul] at this
        omega
      have split : k * v + i = k / c * (c * v) + (k % c * v + i) := by
        have := congrArg (· * v) (Nat.div_add_mod k c)
        simp only [Nat.add_mul] at this
        rw [← Nat.add_assoc, ← this]
        congr 2
        rw [Nat.mul_comm c, Nat.mul_assoc]
      rw [split, bit_lane _ _ _ inner, regroup_lane _ _ _ _ big]
      have holds := gather_holds (c * v) fun i => xs.bit (k / c * (c * v) + i)
      revert holds
      cases gather (c * v) fun i => xs.bit (k / c * (c * v) + i) with
      | val z => intro all; exact (all _ inner).symm
      | poison =>
        rintro ⟨j, hj, none⟩
        have none : xs.bit (k / c * (c * v) + j) = Option.none := none
        exfalso
        have jb : j / v < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have at' : k / c * (c * v) + j = (k / c * c + j / v) * v + j % v := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          congr 1
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod j v).symm
        have inside : k / c * c + j / v < xs.length := by
          have : (k / c + 1) * c ≤ m * c := Nat.mul_le_mul_right c big
          rw [Nat.add_mul] at this
          omega
        have := some_bit _ inside _ (Nat.mod_lt j pos)
        rw [← at', none] at this
        exact absurd this (by simp)
    simp [regroup, hk] at e ⊢
    exact e
  · simp [regroup, hk]

/-- 27C15: the same detour with a poison lane. The wide lane is poison, so the neighbor is lost: the vector is
    not the result of its round trip, and the round trip must not replace it. -/
theorem round_trip_poison : ∃ xs : Lanes 8, regroup 8 2 (regroup 16 1 xs) = [.poison, .poison] ∧
    xs = [.val 1#8, .poison] :=
  ⟨[.val 1#8, .poison], by decide, rfl⟩

/-- 27C16: the four bytes of the assignment. Lane 0 has the lowest bits. -/
example : regroup 32 1 ([.val 0x01#8, .val 0x23#8, .val 0x45#8, .val 0x67#8] : Lanes 8) = [.val 0x67452301#32] := by
  decide

/-- Another lane structure of the same total width, with one poison lane. -/
example : regroup 16 2 ([.val 0x01#8, .val 0x23#8, .poison, .val 0x67#8] : Lanes 8) = [.val 0x2301#16, .poison] := by
  decide

end Lanes

end GMIR
