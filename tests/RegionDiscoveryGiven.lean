import RegionCore.Simulation
import RegionCore.Relation
import RegionCore.Loop
import RegionCore.Alignment

/-!
RD01–RD08 of plan 02, section 3.9: "given relations can be checked".

This file is the hand-written Lean half of the acceptance. The relations are
given, not discovered. The discovered half is `tests/RegionDiscovery.lean`,
which `region-core/python/region_core/discovery/relfind.py` generates, and
`tests/test_region_discovery.py`. Each section below proves the given
relation for all inputs and refutes the wrong variants that the row names.

All machines are abstract `RegionCore` machines. Nothing here imports GMIR.
Some machines repeat models of `tests/RegionRelation.lean` and
`tests/RegionLoop.lean`, because test files cannot import each other. The
theorems here cover the variants that those files do not cover.

* RD01: one producer, two consumers with different demands.
* RD02: `k + i = n` for any block order, any slot names and both
  decrement forms.
* RD03: the per-lane conditional mapping, both write orders, non-contiguous
  masks, the wrong `u` and the dropped unwritten part.
* RD04: the Phase 1 two-phase shape with events, with phases and with a
  `stopHit` path, and four rejected variants.
* RD05: the slot override with fallback, both edges.
* RD06, RD08: no Lean content (see the comment there).
* RD07: mutated candidate relations are rejected.
-/

namespace RegionDiscoveryTest

open RegionCore RegionCore.Machine

abbrev W := BitVec 32

/-! ## Shared lemmas -/

/-- A concrete return of the old side and a different concrete return of the
    new side refute `FunctionRefines`. -/
theorem not_refines_of_runs {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {z : I} (az : A z) {o : Mo.Obs} {o' : Mn.Obs}
    {R : Mo.Obs → Mn.Obs → Prop} (ro : Mo.Returns (io z) o) (rn : Mn.Returns (inw z) o')
    (bad : ¬ R o o') : ¬ FunctionRefines Mo Mn io inw A R := by
  intro h
  obtain ⟨o'', rn', r⟩ := h z az o ro
  rw [Returns.unique rn' rn] at r
  exact bad r

/-- A concrete return of the old side and a diverging new side refute
    `FunctionRefines`. -/
theorem not_refines_of_diverges {I : Type} {Mo Mn : Machine} {io : I → Mo.State}
    {inw : I → Mn.State} {A : I → Prop} {z : I} (az : A z) {o : Mo.Obs}
    {R : Mo.Obs → Mn.Obs → Prop} (ro : Mo.Returns (io z) o) (dn : Mn.Diverges (inw z)) :
    ¬ FunctionRefines Mo Mn io inw A R := by
  intro h
  obtain ⟨_, rn, _⟩ := h z az o ro
  exact not_returns_of_diverges dn rn

theorem toNat_ne_zero {k : W} (h : k ≠ 0#32) : k.toNat ≠ 0 :=
  fun e => h (BitVec.eq_of_toNat_eq (by simpa using e))

theorem toNat_sub_one {k : W} (h : k ≠ 0#32) : (k - 1#32).toNat = k.toNat - 1 := by
  have := toNat_ne_zero h
  have := k.isLt
  rw [BitVec.toNat_sub]
  simp
  omega

/-- `G_SUB k, 1` and `G_ADD k, 0xffffffff` give the same value. -/
theorem sub_one_eq (k : W) : k - 1#32 = k + 0xffffffff#32 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-! ## RD01: one producer, two consumers with different demands

The producer computes `r`. The old side writes `r := x & 255`, the new side
writes `r := x & 15` (plan 3.7, first row of the failure table). The cut is
after the producer. The consumer `C` reads `r` and returns an observation.
Only the consumer changes between the two cases:

* consumer A returns `r & 15`;
* consumer B returns `(r & 15, r)`: the full `r` is a second output.

The candidate `lowRel` keeps only the low four bits. The two prefixes
establish it for every `x`. It is sufficient for consumer A and for every
consumer that reads only the low four bits. It is not sufficient for
consumer B, and `x = 16` is a real counterexample for B. The full equality
`fullRel` is what B needs, and the prefixes do not establish it. -/

namespace RD01

structure S where
  pc : Nat
  x : W
  r : W

/-- Producer with mask `m`, then consumer `C`. -/
abbrev prodM {O : Type} (m : W) (C : W → O) : Machine where
  State := S
  Obs := O
  step s := match s.pc with
    | 0 => .next ⟨1, s.x, s.x &&& m⟩
    | _ => .done (C s.r)

def init (x : W) : S := ⟨0, x, 0#32⟩

/-- The cut state after the producer. -/
def cut (m x : W) : S := ⟨1, x, x &&& m⟩

/-- Slot 0 is `r`, slot 1 is `x`. -/
def rd (s : S) : Reader := fun w slot =>
  match slot with
  | 0 => s.r.setWidth w
  | 1 => s.x.setWidth w
  | _ => 0

/-- The candidate: equal low four bits of `r`. -/
def lowRel : Relation :=
  [.eq 32 (.and (.oldRead 0) (.const 15#32)) (.and (.newRead 0) (.const 15#32))]

/-- The full equality of `r`. -/
def fullRel : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]

theorem lowRel_iff (so sn : S) :
    lowRel.holds (rd so) (rd sn) ↔ so.r &&& 15#32 = sn.r &&& 15#32 := by
  simp [lowRel, Atom.holds, Term.eval, rd]

theorem fullRel_iff (so sn : S) : fullRel.holds (rd so) (rd sn) ↔ so.r = sn.r := by
  simp [fullRel, Atom.holds, Term.eval, rd]

/-- Front part: both prefixes establish `lowRel` for every `x`. -/
theorem low_established (x : W) : lowRel.holds (rd (cut 255#32 x)) (rd (cut 15#32 x)) := by
  rw [lowRel_iff]
  simp only [cut, BitVec.and_assoc]
  rfl

/-- The full equality is too strong: the prefixes do not establish it (`x = 16`).
    This is the `need-weaker-interface` case. -/
theorem full_not_established :
    ¬ ∀ x, fullRel.holds (rd (cut 255#32 x)) (rd (cut 15#32 x)) := by
  intro h
  have := (fullRel_iff _ _).mp (h 16#32)
  exact absurd this (by decide)

/-- Back part: `lowRel` is sufficient for each consumer that reads only the
    low four bits of `r`. -/
theorem low_sufficient {O : Type} (C : W → O) (so sn : S)
    (h : lowRel.holds (rd so) (rd sn)) : C (so.r &&& 15#32) = C (sn.r &&& 15#32) := by
  rw [(lowRel_iff so sn).mp h]

/-- Each consumer that reads only `r & 15` gets the default conclusion, for every `x`. -/
theorem low_consumer_refines {O : Type} (C : W → O) :
    FunctionRefines (prodM 255#32 (fun r => C (r &&& 15#32)))
      (prodM 15#32 (fun r => C (r &&& 15#32))) init init (fun _ => True) Eq := by
  intro x _ o ho
  have hold : (prodM 255#32 (fun r => C (r &&& 15#32))).run 2 (init x) =
      .done (C ((cut 255#32 x).r &&& 15#32)) := rfl
  have hnew : (prodM 15#32 (fun r => C (r &&& 15#32))).run 2 (init x) =
      .done (C ((cut 15#32 x).r &&& 15#32)) := rfl
  rw [Returns.unique ho ⟨2, hold⟩]
  exact ⟨_, ⟨2, hnew⟩, low_sufficient C _ _ (low_established x)⟩

/-- Consumer A returns `r & 15`. -/
def consumerA (r : W) : W := r &&& 15#32

/-- Consumer B returns `(r & 15, r)`. -/
def consumerB (r : W) : W × W := (r &&& 15#32, r)

/- Consumer A alone, with the discovered relation, is
   `RegionDiscovery.RD01_LowBits.refines` in the generated file. It is the
   instance `low_consumer_refines id` and is not repeated here. -/

/-- For consumer B, `lowRel` does not give the back part: the cut states of
    `x = 16` satisfy `lowRel` and give different observations. -/
theorem low_insufficient_B :
    ¬ ∀ so sn : S, lowRel.holds (rd so) (rd sn) → consumerB so.r = consumerB sn.r := by
  intro h
  have := h (cut 255#32 16#32) (cut 15#32 16#32) (low_established 16#32)
  exact absurd this (by decide)

/-- `x = 16` is a real counterexample for consumer B: the old side returns
    `(0, 16)`, the new side returns `(0, 0)`. -/
theorem consumerB_old : (prodM 255#32 consumerB).run 2 (init 16#32) = .done (0#32, 16#32) := rfl
theorem consumerB_new : (prodM 15#32 consumerB).run 2 (init 16#32) = .done (0#32, 0#32) := rfl

theorem consumerB_rejected :
    ¬ FunctionRefines (prodM 255#32 consumerB) (prodM 15#32 consumerB) init init
      (fun _ => True) Eq :=
  not_refines_of_runs (z := 16#32) trivial ⟨2, consumerB_old⟩ ⟨2, consumerB_new⟩ (by decide)

/-- The demands of both consumers together: the conjunction contains the full
    equality, and the prefixes do not establish it. -/
theorem joint_demand_fails :
    ¬ ∀ x, (lowRel ++ fullRel).holds (rd (cut 255#32 x)) (rd (cut 15#32 x)) := by
  intro h
  apply full_not_established
  intro x
  exact ((Relation.holds_append _ _ _ _).mp (h x)).2

end RD01

/-! ## RD02: the decrement and increment loop for any layout

The old loop counts `k` down from `n` and adds `k & 15`. The new loop keeps
`n`, counts `i` up from 0 and adds `(n - i) & 15` (plan 3.4). Each machine
has three blocks (header, body, exit) and a register file of slots.

The block labels, the slot numbers and the decrement are parameters. One
theorem covers all of them. The instances below change the block order, the
slot names and the decrement form (`k - 1` against `k + 0xffffffff`). The
relation is built from the layout, not from a test name:

  `old k + new i = new n` in `bv(32)`  ∧  `old acc = new acc`.

The default conclusion needs no range fact and no measure. The optional
conclusion adds the old-side measure `toNat k`. -/

namespace RD02

structure St where
  pc : Nat
  r : Nat → W

def upd (r : Nat → W) (x : Nat) (v : W) : Nat → W := fun y => if y = x then v else r y

@[simp] theorem upd_same (r : Nat → W) (x : Nat) (v : W) : upd r x v x = v := by
  simp [upd]

theorem upd_other (r : Nat → W) {x y : Nat} (v : W) (h : y ≠ x) : upd r x v y = r y := by
  simp [upd, h]

/-- The block labels and slots of the old loop. -/
structure OldL where
  hdr : Nat
  body : Nat
  exit : Nat
  k : Nat
  acc : Nat

/-- The block labels and slots of the new loop. -/
structure NewL where
  hdr : Nat
  body : Nat
  exit : Nat
  n : Nat
  i : Nat
  acc : Nat

def OldL.ok (L : OldL) : Prop :=
  L.hdr ≠ L.body ∧ L.hdr ≠ L.exit ∧ L.body ≠ L.exit ∧ L.k ≠ L.acc

def NewL.ok (L : NewL) : Prop :=
  L.hdr ≠ L.body ∧ L.hdr ≠ L.exit ∧ L.body ≠ L.exit ∧ L.n ≠ L.i ∧ L.n ≠ L.acc ∧ L.i ≠ L.acc

instance (L : OldL) : Decidable L.ok := by unfold OldL.ok; infer_instance
instance (L : NewL) : Decidable L.ok := by unfold NewL.ok; infer_instance

/-- The old loop. `dec` is the counter update of the body. -/
abbrev oldM (L : OldL) (dec : W → W) : Machine where
  State := St
  Obs := W
  step s :=
    if s.pc = L.hdr then
      (if s.r L.k = 0#32 then .next ⟨L.exit, s.r⟩ else .next ⟨L.body, s.r⟩)
    else if s.pc = L.body then
      .next ⟨L.hdr, upd (upd s.r L.acc (s.r L.acc + (s.r L.k &&& 15#32))) L.k (dec (s.r L.k))⟩
    else if s.pc = L.exit then .done (s.r L.acc)
    else .undef

/-- The new loop. -/
abbrev newM (L : NewL) : Machine where
  State := St
  Obs := W
  step s :=
    if s.pc = L.hdr then
      (if s.r L.i = s.r L.n then .next ⟨L.exit, s.r⟩ else .next ⟨L.body, s.r⟩)
    else if s.pc = L.body then
      .next ⟨L.hdr, upd (upd s.r L.acc (s.r L.acc + ((s.r L.n - s.r L.i) &&& 15#32)))
        L.i (s.r L.i + 1#32)⟩
    else if s.pc = L.exit then .done (s.r L.acc)
    else .undef

def oldInit (L : OldL) (n : W) : St := ⟨L.hdr, upd (upd (fun _ => 0#32) L.k n) L.acc 0#32⟩
def newInit (L : NewL) (n : W) : St :=
  ⟨L.hdr, upd (upd (upd (fun _ => 0#32) L.n n) L.i 0#32) L.acc 0#32⟩

def rd (s : St) : Reader := fun w slot => (s.r slot).setWidth w

/-- The loop relation, built from the two layouts. -/
def loopRel (Lo : OldL) (Ln : NewL) : Relation :=
  [Atom.sumEq 32 Lo.k Ln.i Ln.n, .eq 32 (.oldRead Lo.acc) (.newRead Ln.acc)]

theorem loopRel_iff (Lo : OldL) (Ln : NewL) (so sn : St) :
    (loopRel Lo Ln).holds (rd so) (rd sn) ↔
      so.r Lo.k + sn.r Ln.i = sn.r Ln.n ∧ so.r Lo.acc = sn.r Ln.acc := by
  simp [loopRel, Atom.sumEq, Atom.holds, Term.eval, rd]

/-- Both sides are at corresponding blocks. -/
def SamePc (Lo : OldL) (Ln : NewL) (so sn : St) : Prop :=
  (so.pc = Lo.hdr ∧ sn.pc = Ln.hdr) ∨ (so.pc = Lo.body ∧ sn.pc = Ln.body) ∨
  (so.pc = Lo.exit ∧ sn.pc = Ln.exit)

/-- The lock-step relation: corresponding blocks and the loop relation. -/
def R (Lo : OldL) (Ln : NewL) (so sn : St) : Prop :=
  SamePc Lo Ln so sn ∧ (loopRel Lo Ln).holds (rd so) (rd sn)

/-- The relation is inductive in `bv(32)`: the body keeps it, and the header
    tests agree. Universal over layouts and decrement forms. -/
theorem lockstep (Lo : OldL) (Ln : NewL) (ho : Lo.ok) (hn : Ln.ok) (dec : W → W)
    (hdec : ∀ k, dec k = k - 1#32) :
    ∀ so sn, R Lo Ln so sn → ∀ o, (oldM Lo dec).Returns so o →
      ∃ o', (newM Ln).Returns sn o' ∧ o = o' := by
  obtain ⟨o1, o2, o3, o4⟩ := ho
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
  refine returns_of_lockstep (Mo := oldM Lo dec) (Mn := newM Ln) (R := R Lo Ln) ?_
  intro so sn ⟨pc, rel⟩
  obtain ⟨hsum, hacc⟩ := (loopRel_iff Lo Ln so sn).mp rel
  rcases pc with ⟨po, pn⟩ | ⟨po, pn⟩ | ⟨po, pn⟩
  · -- header: the two exit tests agree
    have hexit := bv_sum_exit hsum
    by_cases hk : so.r Lo.k = 0#32
    · have hi : sn.r Ln.i = sn.r Ln.n := hexit.mp hk
      simp only [po, hk, ite_true]
      refine ⟨⟨Ln.exit, sn.r⟩, Reaches.step (by simp [newM, pn, hi]), ?_, rel⟩
      exact .inr (.inr ⟨rfl, rfl⟩)
    · have hi : sn.r Ln.i ≠ sn.r Ln.n := fun e => hk (hexit.mpr e)
      simp only [po, hk, ite_true, ite_false]
      refine ⟨⟨Ln.body, sn.r⟩, Reaches.step (by simp [newM, pn, hi]), ?_, rel⟩
      exact .inr (.inl ⟨rfl, rfl⟩)
  · -- body: the parallel update keeps the relation
    simp only [po, Ne.symm o1, ite_true, ite_false]
    refine ⟨_, Reaches.step (by simp [newM, pn, Ne.symm n1]; rfl), .inl ⟨rfl, rfl⟩, ?_⟩
    rw [loopRel_iff]
    simp only [upd_same, upd_other _ _ n4, upd_other _ _ (Ne.symm n6), upd_other _ _ n5,
      upd_other _ _ (Ne.symm o4)]
    refine ⟨?_, ?_⟩
    · rw [hdec]; exact bv_sum_step hsum
    · have hk : so.r Lo.k = sn.r Ln.n - sn.r Ln.i := BitVec.eq_sub_iff_add_eq.mpr hsum
      rw [hacc, hk]
  · -- exit: both return the accumulator
    simp only [po, Ne.symm o2, Ne.symm o3, ite_true, ite_false]
    exact ⟨sn.r Ln.acc, Returns.of_step (by simp [newM, pn, Ne.symm n2, Ne.symm n3]), hacc⟩

/-- The entry establishes the relation: `k = n`, `i = 0`, equal accumulators. -/
theorem entry (Lo : OldL) (Ln : NewL) (ho : Lo.ok) (hn : Ln.ok) (n : W) :
    R Lo Ln (oldInit Lo n) (newInit Ln n) := by
  obtain ⟨_, _, _, o4⟩ := ho
  obtain ⟨_, _, _, n4, n5, n6⟩ := hn
  refine ⟨.inl ⟨rfl, rfl⟩, ?_⟩
  rw [loopRel_iff]
  simp only [oldInit, newInit, upd_same, upd_other _ _ o4, upd_other _ _ n4, upd_other _ _ n5,
    upd_other _ _ n6]
  simp

/-- RD02, default conclusion: for every layout, both decrement forms and every `n`. -/
theorem loop_refines (Lo : OldL) (Ln : NewL) (ho : Lo.ok) (hn : Ln.ok) (dec : W → W)
    (hdec : ∀ k, dec k = k - 1#32) :
    FunctionRefines (oldM Lo dec) (newM Ln) (oldInit Lo) (newInit Ln) (fun _ => True) Eq :=
  fun n _ o ret => lockstep Lo Ln ho hn dec hdec _ _ (entry Lo Ln ho hn n) o ret

/-- The old-side measure `toNat k` decreases on each iteration from the header. -/
theorem measure_decreases (Lo : OldL) (ho : Lo.ok) (dec : W → W) (hdec : ∀ k, dec k = k - 1#32)
    (s : St) (hp : s.pc = Lo.hdr) (hk : s.r Lo.k ≠ 0#32) :
    ∃ t, (oldM Lo dec).run 2 s = .next t ∧ t.pc = Lo.hdr ∧
      (t.r Lo.k).toNat < (s.r Lo.k).toNat := by
  obtain ⟨o1, _, _, _⟩ := ho
  refine ⟨⟨Lo.hdr, upd (upd s.r Lo.acc (s.r Lo.acc + (s.r Lo.k &&& 15#32))) Lo.k
    (dec (s.r Lo.k))⟩, ?_, rfl, ?_⟩
  · simp [Machine.run, hp, hk, Ne.symm o1]
  · simp only [upd_same, hdec]
    rw [toNat_sub_one hk]
    have := toNat_ne_zero hk
    omega

/-- The old side returns from the header for each counter. -/
theorem old_returns (Lo : OldL) (ho : Lo.ok) (dec : W → W) (hdec : ∀ k, dec k = k - 1#32) :
    ∀ s : St, s.pc = Lo.hdr → ∃ o, (oldM Lo dec).Returns s o := by
  have ho' := ho
  obtain ⟨_, o2, o3, _⟩ := ho'
  apply returns_of_measure (M := oldM Lo dec) (fun s => s.pc = Lo.hdr)
    (fun s => (s.r Lo.k).toNat)
  intro s hp
  by_cases hk : s.r Lo.k = 0#32
  · refine .inl ⟨s.r Lo.acc, 2, ?_⟩
    simp [Machine.run, hp, hk, Ne.symm o2, Ne.symm o3]
  · obtain ⟨t, ht, tp, lt⟩ := measure_decreases Lo ho dec hdec s hp hk
    exact .inr ⟨2, t, by decide, ht, tp, lt⟩

/-- RD02, optional conclusion `total_on_admissible_inputs`. -/
theorem loop_total (Lo : OldL) (Ln : NewL) (ho : Lo.ok) (hn : Ln.ok) (dec : W → W)
    (hdec : ∀ k, dec k = k - 1#32) :
    FunctionTotal (oldM Lo dec) (newM Ln) (oldInit Lo) (newInit Ln) (fun _ => True) Eq :=
  ⟨⟨⟨0#32, trivial⟩, fun _ _ => old_returns Lo ho dec hdec _ rfl⟩,
    loop_refines Lo Ln ho hn dec hdec⟩

/-! Instances: the same two theorems, no new proof. -/

def subDec (k : W) : W := k - 1#32
def addDec (k : W) : W := k + 0xffffffff#32

theorem subDec_ok : ∀ k, subDec k = k - 1#32 := fun _ => rfl
theorem addDec_ok : ∀ k, addDec k = k - 1#32 := fun k => (sub_one_eq k).symm

/-- The reference layout. -/
def stdO : OldL := ⟨0, 1, 2, 0, 1⟩
def stdN : NewL := ⟨0, 1, 2, 0, 1, 2⟩
/-- The blocks in a different order on each side. -/
def permO : OldL := ⟨2, 0, 1, 0, 1⟩
def permN : NewL := ⟨1, 2, 0, 0, 1, 2⟩
/-- Other slot names. -/
def renO : OldL := ⟨0, 1, 2, 7, 3⟩
def renN : NewL := ⟨0, 1, 2, 5, 9, 4⟩

theorem std_refines : FunctionRefines (oldM stdO subDec) (newM stdN) (oldInit stdO)
    (newInit stdN) (fun _ => True) Eq :=
  loop_refines stdO stdN (by decide) (by decide) subDec subDec_ok
theorem order_refines : FunctionRefines (oldM permO subDec) (newM permN) (oldInit permO)
    (newInit permN) (fun _ => True) Eq :=
  loop_refines permO permN (by decide) (by decide) subDec subDec_ok
theorem slots_refines : FunctionRefines (oldM renO subDec) (newM renN) (oldInit renO)
    (newInit renN) (fun _ => True) Eq :=
  loop_refines renO renN (by decide) (by decide) subDec subDec_ok
theorem addNeg_refines : FunctionRefines (oldM stdO addDec) (newM stdN) (oldInit stdO)
    (newInit stdN) (fun _ => True) Eq :=
  loop_refines stdO stdN (by decide) (by decide) addDec addDec_ok
/-- All three changes at once, with the optional conclusion. -/
theorem all_changes_total : FunctionTotal (oldM permO addDec) (newM renN) (oldInit permO)
    (newInit renN) (fun _ => True) Eq :=
  loop_total permO renN (by decide) (by decide) addDec addDec_ok

/-- Reference outputs for `n = 17` on the reference and on the changed layouts. -/
example : (oldM stdO subDec).run 40 (oldInit stdO 17#32) = .done 121#32 := rfl
example : (newM renN).run 40 (newInit renN 17#32) = .done 121#32 := rfl

/-! Negative: a layout whose slots or labels collide is not `ok`, so the
    theorem does not apply. A wrong constant in the "add of a negative" form
    is rejected. -/

/-- `k` and `acc` in one slot: the layout check fails. -/
theorem collide_not_ok : ¬ (⟨0, 1, 2, 3, 3⟩ : OldL).ok := by decide

/-- Two blocks with one label: the layout check fails. -/
theorem label_not_ok : ¬ (⟨0, 0, 2, 0, 1, 2⟩ : NewL).ok := by decide

/-- `k + 1` (the add form with `1` in place of `0xffffffff`) is not a decrement. -/
theorem addOne_not_dec : ¬ ∀ k : W, k + 1#32 = k - 1#32 := by
  intro h; exact absurd (h 0#32) (by decide)

/-- With `k + 1` the relation `k + i = n` is not kept by the body. -/
theorem addOne_breaks_rel : ¬ ∀ k i n : W, k + i = n → (k + 1#32) + (i + 1#32) = n := by
  intro h; exact absurd (h 1#32 0#32 1#32 rfl) (by decide)

end RD02

/-! ## RD03: the per-lane conditional mapping (plan 3.8)

`E` is the entry activity, `M` a runtime condition. The old side computes
`t := x + 1` under `E`, then `out := t + 2` under `E`. The new side computes
`u` under `E ∧ M` and `w` under `E ∧ ¬M`, then writes `out` from each under
its own condition. `swap` exchanges the order of the two exclusive writes
and of the two producers. The lane count and both masks are arbitrary, so
non-contiguous masks are instances. The relation at the cut has one clause
per demand:

* `E ∧ M`: `t_old = u_new`;
* `E ∧ ¬M`: `t_old = w_new`;
* `¬E`: `out_old = out_new` (the unwritten part keeps its entry value). -/

namespace RD03

variable {L : Nat}

structure Input (L : Nat) where
  x : Fin L → W
  t0 : Fin L → W
  u0 : Fin L → W
  w0 : Fin L → W
  out0 : Fin L → W
  E : Fin L → Bool
  M : Fin L → Bool

/-- A conditional per-lane write. -/
def cw (g : Fin L → Bool) (dst src : Fin L → W) : Fin L → W :=
  fun l => if g l then src l else dst l

structure OldS (L : Nat) where
  pc : Nat
  x : Fin L → W
  t : Fin L → W
  out : Fin L → W
  E : Fin L → Bool

abbrev oldM (L : Nat) : Machine where
  State := OldS L
  Obs := Fin L → W
  step s := match s.pc with
    | 0 => .next { s with pc := 1, t := cw s.E s.t (fun l => s.x l + 1#32) }
    | 1 => .next { s with pc := 2, out := cw s.E s.out (fun l => s.t l + 2#32) }
    | _ => .done s.out

structure NewS (L : Nat) where
  pc : Nat
  x : Fin L → W
  u : Fin L → W
  w : Fin L → W
  out : Fin L → W
  E : Fin L → Bool
  M : Fin L → Bool

def pm (s : NewS L) : Fin L → Bool := fun l => s.E l && s.M l
def qm (s : NewS L) : Fin L → Bool := fun l => s.E l && !s.M l

/-- The two producers. -/
def prodU (s : NewS L) : NewS L := { s with u := cw (pm s) s.u (fun l => s.x l + 1#32) }
def prodW (s : NewS L) : NewS L := { s with w := cw (qm s) s.w (fun l => s.x l + 1#32) }

/-- The two exclusive writes. `wrong` makes the `E ∧ ¬M` write read `u`. -/
def outU (s : NewS L) : NewS L := { s with out := cw (pm s) s.out (fun l => s.u l + 2#32) }
def outW (wrong : Bool) (s : NewS L) : NewS L :=
  { s with out := cw (qm s) s.out (fun l => (if wrong then s.u l else s.w l) + 2#32) }

/-- The new side. Without `swap`: `u`, `w`, `out` from `w`, `out` from `u`.
    With `swap`: `w`, `u`, `out` from `u`, `out` from `w`. -/
abbrev newM (L : Nat) (swap : Bool) (wrong : Bool := false) : Machine where
  State := NewS L
  Obs := Fin L → W
  step s := match s.pc with
    | 0 => .next { (if swap then prodW s else prodU s) with pc := 1 }
    | 1 => .next { (if swap then prodU s else prodW s) with pc := 2 }
    | 2 => .next { (if swap then outU s else outW wrong s) with pc := 3 }
    | 3 => .next { (if swap then outW wrong s else outU s) with pc := 4 }
    | _ => .done s.out

def oldInit (z : Input L) : OldS L := ⟨0, z.x, z.t0, z.out0, z.E⟩
def newInit (z : Input L) : NewS L := ⟨0, z.x, z.u0, z.w0, z.out0, z.E, z.M⟩

/-- Lane readers. Width-32 slots: 0 = x, 1 = t or u, 2 = w, 3 = out.
    Width-1 slots: 4 = E, 5 = M. -/
def bit (b : Bool) (w : Nat) : BitVec w := if b then 1 else 0

def oldRd (s : OldS L) (l : Fin L) : Reader := fun w slot =>
  match slot with
  | 0 => (s.x l).setWidth w | 1 => (s.t l).setWidth w | 3 => (s.out l).setWidth w
  | 4 => bit (s.E l) w | _ => 0

def newRd (s : NewS L) (l : Fin L) : Reader := fun w' slot =>
  match slot with
  | 0 => (s.x l).setWidth w' | 1 => (s.u l).setWidth w' | 2 => (s.w l).setWidth w'
  | 3 => (s.out l).setWidth w' | 4 => bit (s.E l) w' | 5 => bit (s.M l) w' | _ => 0

def isSet (slot : Nat) (c : BitVec 1) : Atom := .eq 1 (.newRead slot) (.const c)

/-- The three demand clauses and the agreement of `E`. -/
def clauseU : Atom :=
  .guarded (isSet 4 1) (.guarded (isSet 5 1) (.eq 32 (.oldRead 1) (.newRead 1)))
def clauseW : Atom :=
  .guarded (isSet 4 1) (.guarded (isSet 5 0) (.eq 32 (.oldRead 1) (.newRead 2)))
def clauseKeep : Atom := .guarded (isSet 4 0) (.eq 32 (.oldRead 3) (.newRead 3))
def clauseE : Atom := .eq 1 (.oldRead 4) (.newRead 4)

def cutRel : Relation := [clauseU, clauseW, clauseKeep, clauseE]

theorem cutRel_iff (so : OldS L) (sn : NewS L) (l : Fin L) :
    cutRel.holds (oldRd so l) (newRd sn l) ↔
      (sn.E l = true → sn.M l = true → so.t l = sn.u l) ∧
      (sn.E l = true → sn.M l = false → so.t l = sn.w l) ∧
      (sn.E l = false → so.out l = sn.out l) ∧ so.E l = sn.E l := by
  simp only [cutRel, clauseU, clauseW, clauseKeep, clauseE, isSet, Relation.holds_cons,
    Relation.holds_nil, Atom.holds, Term.eval, oldRd, newRd, BitVec.setWidth_eq, and_true]
  cases so.E l <;> cases sn.E l <;> cases sn.M l <;> simp [bit]

/-- The cut states: after one old step and after the two new producers. The
    new cut state does not depend on the order of the producers. -/
def oldCut (z : Input L) : OldS L :=
  ⟨1, z.x, cw z.E z.t0 (fun l => z.x l + 1#32), z.out0, z.E⟩

def newCut (z : Input L) : NewS L :=
  ⟨2, z.x, cw (fun l => z.E l && z.M l) z.u0 (fun l => z.x l + 1#32),
    cw (fun l => z.E l && !z.M l) z.w0 (fun l => z.x l + 1#32), z.out0, z.E, z.M⟩

theorem old_prefix (z : Input L) : (oldM L).run 1 (oldInit z) = .next (oldCut z) := rfl

theorem new_prefix (swap wrong : Bool) (z : Input L) :
    (newM L swap wrong).run 2 (newInit z) = .next (newCut z) := by
  cases swap <;> rfl

/-- Front part: both prefixes establish the relation on every lane, for
    arbitrary masks and both orders. -/
theorem cut_holds (z : Input L) (l : Fin L) :
    cutRel.holds (oldRd (oldCut z) l) (newRd (newCut z) l) := by
  rw [cutRel_iff]
  simp only [oldCut, newCut, cw]
  cases z.E l <;> cases z.M l <;> simp

def oldOut (s : OldS L) : Fin L → W := cw s.E s.out (fun l => s.t l + 2#32)

def newOut (swap : Bool) (s : NewS L) : Fin L → W :=
  if swap then cw (qm s) (cw (pm s) s.out (fun l => s.u l + 2#32)) (fun l => s.w l + 2#32)
  else cw (pm s) (cw (qm s) s.out (fun l => s.w l + 2#32)) (fun l => s.u l + 2#32)

theorem old_run (z : Input L) : (oldM L).run 3 (oldInit z) = .done (oldOut (oldCut z)) := rfl

theorem new_run (swap : Bool) (z : Input L) :
    (newM L swap).run 5 (newInit z) = .done (newOut swap (newCut z)) := by
  cases swap <;> rfl

/-- Back part: from the relation both suffixes give the same output on every
    lane, in both orders. -/
theorem suffix_agree (swap : Bool) (so : OldS L) (sn : NewS L)
    (r : ∀ l, cutRel.holds (oldRd so l) (newRd sn l)) : oldOut so = newOut swap sn := by
  funext l
  obtain ⟨a, b, c, d⟩ := (cutRel_iff so sn l).mp (r l)
  cases swap <;>
  · simp only [oldOut, newOut, cw, pm, qm, d, Bool.false_eq_true, ite_false, ite_true]
    by_cases hE : sn.E l = true <;> by_cases hM : sn.M l = true
    · simp [hE, hM, a hE hM]
    · simp only [Bool.not_eq_true] at hM; simp [hE, hM, b hE hM]
    · simp only [Bool.not_eq_true] at hE; simp [hE, c hE]
    · simp only [Bool.not_eq_true] at hE; simp [hE, c hE]

/-- RD03: the default conclusion for any lane count, any masks and both orders. -/
theorem lanes_refines (swap : Bool) :
    FunctionRefines (oldM L) (newM L swap) oldInit newInit (fun _ => True) Eq := by
  intro z _ o ho
  rw [Returns.unique ho ⟨3, old_run z⟩]
  exact ⟨_, ⟨5, new_run swap z⟩, suffix_agree swap _ _ (cut_holds z)⟩

/-! The non-contiguous masks of plan 3.8: 32 lanes, `M = 0x00ff00ff`. -/

def Mnc : Fin 32 → Bool := fun l => (0x00ff00ff#32).getLsbD l
def Enc : Fin 32 → Bool := fun l => (0x0f0f0f0f#32).getLsbD l

/-- Lanes 0–7 and 16–23 take `u`; the other lanes take `w`. -/
theorem Mnc_lanes :
    ∀ l : Fin 32, Mnc l = true ↔ (l.val < 8 ∨ (16 ≤ l.val ∧ l.val < 24)) := by
  decide

/-- With full `E` and `M = 0x00ff00ff`, the cut relation connects `t` to `u`
    on lane 3 and `t` to `w` on lane 8, for every other input. -/
theorem nc_lane_map (z : Input 32) (hE : z.E = fun _ => true) (hM : z.M = Mnc) :
    (oldCut z).t 3 = (newCut z).u 3 ∧ (oldCut z).t 8 = (newCut z).w 8 := by
  have h3 := (cutRel_iff _ _ 3).mp (cut_holds z 3)
  have h8 := (cutRel_iff _ _ 8).mp (cut_holds z 8)
  refine ⟨h3.1 ?_ ?_, h8.2.1 ?_ ?_⟩
  · show z.E 3 = true; rw [hE]
  · show z.M 3 = true; rw [hM]; decide
  · show z.E 8 = true; rw [hE]
  · show z.M 8 = false; rw [hM]; decide

/-- The default conclusion for the non-contiguous masks (`E = 0x0f0f0f0f` or
    full `E`, `M = 0x00ff00ff`), in both orders. -/
theorem nc_refines (swap : Bool) :
    FunctionRefines (oldM 32) (newM 32 swap) oldInit newInit
      (fun z => (z.E = Enc ∨ z.E = fun _ => true) ∧ z.M = Mnc) Eq :=
  fun z _ => lanes_refines swap z trivial

/-! Negative: the `E ∧ ¬M` write reads `u`. One lane, `E = 1`, `M = 0`,
    `x = 4`, entry `u = 100`. -/

def bad : Input 1 := ⟨fun _ => 4#32, fun _ => 0#32, fun _ => 100#32, fun _ => 0#32,
  fun _ => 0#32, fun _ => true, fun _ => false⟩

theorem wrong_old : (oldM 1).run 3 (oldInit bad) = .done (fun _ => 7#32) := rfl

theorem wrong_new (swap : Bool) :
    (newM 1 swap true).run 5 (newInit bad) = .done (fun _ => 102#32) := by
  cases swap <;> rfl

/-- The wrong variant needs `t = u` on all of `E`. The relation language
    decides that this need fails at the cut on the `E ∧ ¬M` lane. -/
def wrongNeed : Relation := [.guarded (isSet 4 1) (.eq 32 (.oldRead 1) (.newRead 1))]

theorem wrong_need_fails :
    wrongNeed.test (oldRd (oldCut bad) 0) (newRd (newCut bad) 0) = false := by decide

/-- The wrong `u` is refuted by the concrete run: 7 against 102, in both orders. -/
theorem wrong_rejected (swap : Bool) :
    ¬ FunctionRefines (oldM 1) (newM 1 swap true) oldInit newInit (fun _ => True) Eq :=
  not_refines_of_runs (z := bad) trivial ⟨3, wrong_old⟩ ⟨5, wrong_new swap⟩
    (fun h => absurd (congrFun h 0) (by decide))

/-! Negative: evidence that ignores the unwritten part. Without `clauseKeep`
    the front part still holds, but the back part fails on a lane with
    `E = 0`: the relation says nothing about `out` there. -/

def noKeepRel : Relation := [clauseU, clauseW, clauseE]

theorem noKeep_front (z : Input L) (l : Fin L) :
    noKeepRel.holds (oldRd (oldCut z) l) (newRd (newCut z) l) :=
  (cut_holds z l).weaken (by simp [noKeepRel, cutRel])

/-- Two cut states with `E = 0` and different `out` satisfy `noKeepRel`. -/
def keepO : OldS 1 := ⟨1, fun _ => 0#32, fun _ => 0#32, fun _ => 5#32, fun _ => false⟩
def keepN : NewS 1 := ⟨2, fun _ => 0#32, fun _ => 0#32, fun _ => 0#32, fun _ => 6#32,
  fun _ => false, fun _ => false⟩

theorem noKeep_holds : noKeepRel.test (oldRd keepO 0) (newRd keepN 0) = true := by decide

theorem noKeep_rejected (swap : Bool) :
    ¬ ∀ (so : OldS 1) (sn : NewS 1), (∀ l, noKeepRel.holds (oldRd so l) (newRd sn l)) →
      oldOut so = newOut swap sn := by
  intro h
  have := h keepO keepN (fun l => by
    have : l = 0 := Subsingleton.elim _ _
    subst this
    exact (Relation.test_iff _ _ _).mp noKeep_holds)
  have := congrFun this 0
  cases swap <;> exact absurd this (by decide)

end RD03

/-! ## RD04: the Phase 1 two-phase shape (`region-core/tests/test_phases.py`)

The generated file proves the frozen alignment of this shape both ways:
`RegionDiscovery.RD04_Half.refines` and `.total` (cut pairs `P`, `H`,
`half`, `tail`, `X`) and `RegionDiscovery.RD04_StopHit.refines` and `.total`
(one cut at `H`, old legs of one or two iterations). Those machines have no
events, so a skipped event cannot be shown there.

This section adds an event log: each iteration of the body appends `k`. The
observation is `(a, log)`. The `stopHit` proof is repeated once for the
machines with events, so that the negative variants have a proved positive
partner. Then the four negative variants of the row:

* merged phases: `half` with the same relation as `H` cannot be reached;
* skipped mid-way event: the first half of the unrolled body does not log;
* deleted tail: the new side never takes the `k - 1 = 0` exit of `B`;
* both sides stutter: the `Progress` check rejects the arc. -/

namespace RD04

structure St where
  pc : Nat
  k : W
  a : W
  log : List W

/-- Old: `0 = P`, `1 = H`, `2 = T` (the body), `3 = X`. -/
abbrev oldM : Machine where
  State := St
  Obs := W × List W
  step s := match s.pc with
    | 0 => .next ⟨1, s.k, 0#32, []⟩
    | 1 => if s.k = 0#32 then .next ⟨3, s.k, s.a, s.log⟩ else .next ⟨2, s.k, s.a, s.log⟩
    | 2 => .next ⟨1, s.k - 1#32, s.a + s.k, s.k :: s.log⟩
    | 3 => .done (s.a, s.log)
    | _ => .undef

/-- New: `0 = P`, `1 = H`, `2 = B` (first half), `3 = T` (second half),
    `4 = X`. `skip` drops the event of `B`. `noTail` removes the exit of `B`. -/
abbrev newM (skip noTail : Bool := false) : Machine where
  State := St
  Obs := W × List W
  step s := match s.pc with
    | 0 => .next ⟨1, s.k, 0#32, []⟩
    | 1 => if s.k = 0#32 then .next ⟨4, s.k, s.a, s.log⟩ else .next ⟨2, s.k, s.a, s.log⟩
    | 2 =>
      let l := if skip then s.log else s.k :: s.log
      if s.k - 1#32 = 0#32 ∧ noTail = false then .next ⟨1, s.k - 1#32, s.a + s.k, l⟩
      else .next ⟨3, s.k - 1#32, s.a + s.k, l⟩
    | 3 => .next ⟨1, s.k - 1#32, s.a + s.k, s.k :: s.log⟩
    | 4 => .done (s.a, s.log)
    | _ => .undef

def entry (n : W) : St := ⟨0, n, 0#32, []⟩

/-- `stopHit` cut pairs: `0 = (P, P)` with equal `k`; `1 = (H, H)` with equal
    `k`, `a` and log. -/
def V : Nat → St → St → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ so.k = sn.k
  | 1, so, sn => so.pc = 1 ∧ so = sn
  | _, _, _ => False

theorem hdr_eq {so sn : St} (h : so.pc = 1 ∧ so = sn) : ∃ k a l, so = ⟨1, k, a, l⟩ ∧ sn = so := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨pc, k, a, l⟩ := so
  simp only at p
  subst p
  exact ⟨k, a, l, rfl, rfl⟩

/-- The cut obligation of the `stopHit` form with events. From `H` the old
    leg is one iteration if `k - 1 = 0` and two iterations otherwise. -/
theorem cuts : CutObligation oldM (newM) V (fun _ => 0) Eq := by
  intro i so sn v n o hn
  match i, v with
  | 0, ⟨h1, h2, h3⟩ =>
    obtain ⟨pc, k, a, l⟩ := so
    obtain ⟨pc', k', a', l'⟩ := sn
    simp only at h1 h2 h3
    subst h1 h2 h3
    exact .inr (.inl ⟨1, ⟨1, k, 0#32, []⟩, ⟨1, k, 0#32, []⟩, 1, Nat.one_pos, rfl,
      Reaches.step rfl, rfl, rfl⟩)
  | 1, h =>
    obtain ⟨k, a, l, rfl, rfl⟩ := hdr_eq h
    by_cases h0 : k = 0#32
    · subst h0
      have e : o = (a, l) := Returns.unique ⟨n, hn⟩ ⟨2, rfl⟩
      exact .inl ⟨(a, l), ⟨2, rfl⟩, e⟩
    · by_cases h1 : k - 1#32 = 0#32
      · exact .inr (.inl ⟨2, ⟨1, k - 1#32, a + k, k :: l⟩, ⟨1, k - 1#32, a + k, k :: l⟩, 1,
          by decide, by simp [Machine.run, h0], ⟨2, by simp [Machine.run, h0, h1]⟩, rfl, rfl⟩)
      · refine .inr (.inl ⟨4, ⟨1, k - 1#32 - 1#32, a + k + (k - 1#32), (k - 1#32) :: k :: l⟩,
          ⟨1, k - 1#32 - 1#32, a + k + (k - 1#32), (k - 1#32) :: k :: l⟩, 1,
          by decide, by simp [Machine.run, h0, h1], ⟨3, by simp [Machine.run, h0, h1]⟩, rfl, rfl⟩)

/-- RD04 with events, `stopHit` form: default conclusion for every `n`. -/
theorem events_refines : FunctionRefines oldM (newM) entry entry (fun _ => True) Eq :=
  functionRefines_of_cuts (fun _ _ => ⟨0, rfl, rfl, rfl⟩) cuts

example : oldM.run 80 (entry 17#32) = newM.run 80 (entry 17#32) := rfl

/-! Negative: merged phases. In the phased form the arc `H → half` lets the
    new side wait while the old side runs one iteration. If `half` has the
    same relation as `H` (equal states), the arc cannot be taken: from
    `(H, k = 2)` the old side never comes back to the same state. -/

/-- The phased cut pairs with `half` merged into `H`: `2` has the relation of `1`. -/
def Vmerged : Nat → St → St → Prop
  | 2, so, sn => so.pc = 1 ∧ so = sn
  | i, so, sn => V i so sn

def s2 : St := ⟨1, 2#32, 0#32, []⟩

theorem s2_done : oldM.run 6 s2 = .done (3#32, [1#32, 2#32]) := rfl

theorem old_not_back : ¬ ∃ k, 0 < k ∧ oldM.run k s2 = .next s2 := by
  rintro ⟨k, kpos, h⟩
  rcases k with _ | _ | _ | _ | _ | _ | k
  · exact absurd kpos (by decide)
  all_goals first
    | (simp [Machine.run, s2] at h)
    | (rw [run_done_mono s2_done (by omega)] at h; cases h)

theorem merged_rejected : ¬ ArcLeg oldM (newM) Vmerged ⟨1, 2, true, false⟩ s2 s2 := by
  rintro ⟨to, tn, ⟨k, kpos, hk⟩, nl, _, e⟩
  simp only [NewLeg] at nl
  subst nl
  subst e
  exact old_not_back ⟨k, kpos, hk⟩

/-! Negative: the first half `B` skips its event. At `n = 2` the old log is
    `[1, 2]` and the new log is `[1]`. -/

theorem skip_old : oldM.run 8 (entry 2#32) = .done (3#32, [1#32, 2#32]) := rfl
theorem skip_new : (newM true).run 7 (entry 2#32) = .done (3#32, [1#32]) := rfl

theorem skip_rejected : ¬ FunctionRefines oldM (newM true) entry entry (fun _ => True) Eq :=
  not_refines_of_runs (z := 2#32) trivial ⟨8, skip_old⟩ ⟨7, skip_new⟩ (by decide)

/-! Negative: the tail is deleted. `B` always continues to `T`, so two
    decrements keep an odd counter odd, and the new side never exits from
    `n = 1`. -/

theorem odd_sub_one {k : W} (h : k.toNat % 2 = 0) : (k - 1#32).toNat % 2 = 1 := by
  have := k.isLt
  rw [BitVec.toNat_sub]; simp; omega

theorem even_sub_one {k : W} (h : k.toNat % 2 = 1) : (k - 1#32).toNat % 2 = 0 := by
  have := k.isLt
  rw [BitVec.toNat_sub]; simp; omega

def OddInv (s : St) : Prop :=
  ((s.pc = 0 ∨ s.pc = 1 ∨ s.pc = 2) ∧ s.k.toNat % 2 = 1) ∨ (s.pc = 3 ∧ s.k.toNat % 2 = 0)

theorem noTail_diverges : (newM false true).Diverges (entry 1#32) := by
  refine diverges_of_invariant (M := newM false true) OddInv ?_ _ (.inl ⟨.inl rfl, by decide⟩)
  rintro ⟨pc, k, a, l⟩ h
  have k0 : k.toNat % 2 = 1 → k ≠ 0#32 := fun h e => by subst e; simp at h
  rcases h with ⟨hp | hp | hp, hk⟩ | ⟨hp, hk⟩ <;> simp only at hp hk <;> subst hp
  · exact ⟨_, rfl, .inl ⟨.inr (.inl rfl), hk⟩⟩
  · exact ⟨⟨2, k, a, l⟩, by simp [k0 hk], .inl ⟨.inr (.inr rfl), hk⟩⟩
  · exact ⟨⟨3, k - 1#32, a + k, k :: l⟩, by simp, .inr ⟨rfl, even_sub_one hk⟩⟩
  · exact ⟨_, rfl, .inl ⟨.inr (.inl rfl), odd_sub_one hk⟩⟩

theorem noTail_old : oldM.run 6 (entry 1#32) = .done (1#32, [1#32]) := rfl

theorem noTail_rejected : ¬ FunctionRefines oldM (newM false true) entry entry (fun _ => True) Eq :=
  not_refines_of_diverges (z := 1#32) trivial ⟨6, noTail_old⟩ noTail_diverges

/-! Negative: both sides stutter. The phased arc graph of the Phase 1 plan
    with one more arc on which neither side moves fails `progressOK` for all
    ranks. -/

def arcsP1 : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 4, true, true⟩, ⟨1, 2, true, false⟩,
   ⟨2, 1, true, true⟩, ⟨1, 3, true, true⟩, ⟨3, 1, false, true⟩]

theorem stutter_rejected (rankOld rankNew : Nat → Nat) :
    progressOK (arcsP1 ++ [⟨1, 1, false, false⟩]) rankOld rankNew = false := by
  simp [progressOK, arcsP1]

/-- A stuttering self arc on one side only is rejected too, for all ranks. -/
theorem old_wait_self_rejected (rankOld rankNew : Nat → Nat) :
    progressOK (arcsP1 ++ [⟨1, 1, false, true⟩]) rankOld rankNew = false := by
  simp [progressOK, arcsP1]

end RD04

/-! ## RD05: slot override with fallback (plan 3.4, S10)

Both edges with the hinted relation are proved in the generated file:
`RegionDiscovery.RD05_SlotHinted.refines` (the cache edge `U` and the
fallback edge `F`). This section adds the negative side of S10:

* without the fallback, the old value 10 and the write of 20 give a concrete
  `20` against `10` counterexample;
* neither edge alone covers all inputs, so evidence for one edge does not
  give the full conclusion. -/

namespace RD05

/-- The input: memory, write address `a`, written value `v`, read address `q`. -/
structure Input where
  mem : W → W
  a : W
  v : W
  q : W

def wr (m : W → W) (a v : W) : W → W := fun x => if x = a then v else m x

structure OldS where
  pc : Nat
  z : Input
  mem : W → W

/-- Old: write, then re-read `q`. -/
abbrev oldM : Machine where
  State := OldS
  Obs := W × (W → W)
  step s := match s.pc with
    | 0 => .next ⟨1, s.z, wr s.z.mem s.z.a s.z.v⟩
    | _ => .done (s.mem s.z.q, s.mem)

structure NewS where
  pc : Nat
  z : Input
  p : W
  mem : W → W

/-- New: cache `p := mem q`, write, use `p` if the slot still holds it, else
    fall back to the re-read. `fallback = false` deletes the fallback edge. -/
abbrev newM (fallback : Bool) : Machine where
  State := NewS
  Obs := W × (W → W)
  step s := match s.pc with
    | 0 => .next ⟨1, s.z, s.z.mem s.z.q, wr s.z.mem s.z.a s.z.v⟩
    | 1 => if s.mem s.z.q = s.p ∨ fallback = false then .done (s.p, s.mem)
           else .next ⟨2, s.z, s.p, s.mem⟩
    | _ => .done (s.mem s.z.q, s.mem)

def oldInit (z : Input) : OldS := ⟨0, z, z.mem⟩
def newInit (z : Input) : NewS := ⟨0, z, 0#32, z.mem⟩

/-- The slot holds 10, the write changes it to 20. -/
def bad : Input := ⟨fun _ => 10#32, 7#32, 20#32, 7#32⟩

theorem noFallback_old :
    oldM.run 2 (oldInit bad) = .done (20#32, wr bad.mem 7#32 20#32) := by
  simp [Machine.run, oldInit, bad, wr]

theorem noFallback_new :
    (newM false).run 2 (newInit bad) = .done (10#32, wr bad.mem 7#32 20#32) := by
  simp [Machine.run, newInit, bad]

/-- S10: without the fallback, 20 against 10. -/
theorem noFallback_rejected :
    ¬ FunctionRefines oldM (newM false) oldInit newInit (fun _ => True) Eq :=
  not_refines_of_runs (z := bad) trivial ⟨2, noFallback_old⟩ ⟨2, noFallback_new⟩
    (fun h => absurd (congrArg Prod.fst h) (by decide))

/-- The fallback edge is needed: on `bad` the cache edge's guard is false. -/
theorem cache_edge_not_total : ¬ ∀ z : Input, wr z.mem z.a z.v z.q = z.mem z.q := by
  intro h
  exact absurd (h bad) (by simp [bad, wr])

/-- The cache edge is needed: if the write stores the old value, the fallback
    edge's guard is false. -/
def same : Input := ⟨fun _ => 10#32, 7#32, 10#32, 7#32⟩

theorem fallback_edge_not_total : ¬ ∀ z : Input, wr z.mem z.a z.v z.q ≠ z.mem z.q := by
  intro h
  exact h same (by simp [same, wr])

end RD05

/-! ## RD06 and RD08: no Lean content

RD06 (the four feedback kinds `need-weaker-interface`, `need-stronger-fact`,
`try-other-cut`, `verifier-limit`) and RD08 (replay of the final plan without
the discoverer, the aligner and the candidate log) are pipeline behaviours.
They have no Lean statement of their own. Their checks are in
`tests/test_region_discovery.py`. The replayed theorems are the ones of the
generated `tests/RegionDiscovery.lean`. -/

/-! ## RD07: mutated candidates are rejected

Each mutation changes one part of a candidate that passes above. Each one
is rejected by a kernel-checked refutation: the front part (entry or prefix)
fails, the back part (exit or suffix) fails, or the measure does not
decrease. -/

namespace RD07

open RD02 in
/-- The reference entry state of RD02 for the input `n`. -/
def eo (n : W) : RD02.St := RD02.oldInit RD02.stdO n
open RD02 in
def en (n : W) : RD02.St := RD02.newInit RD02.stdN n

/-- Reference slots of RD02: old `k = 0`, `acc = 1`; new `n = 0`, `i = 1`, `acc = 2`. -/
theorem good_entry (n : W) : (RD02.loopRel RD02.stdO RD02.stdN).holds (RD02.rd (eo n)) (RD02.rd (en n)) :=
  (RD02.entry RD02.stdO RD02.stdN (by decide) (by decide) n).2

/-- Read point: the old `k` read after the body's decrement (`k - 1`) in
    place of the header value. The entry does not establish it (`n = 0`). -/
def readPointRel : Relation :=
  [.eq 32 (.add (.sub (.oldRead 0) (.const 1#32)) (.newRead 1)) (.newRead 0)]

theorem readPoint_rejected : (readPointRel.test (RD02.rd (eo 0#32)) (RD02.rd (en 0#32))) = false := by
  decide

/-- Type: the same sum at width 8. It is kept by the body, but it does not
    give the exit agreement: old `k = 256`, new `i = n = 0`. -/
def width8Rel : Relation := [Atom.sumEq 8 0 1 0]

def wo : RD02.St := ⟨0, fun x => if x = 0 then 256#32 else 0#32⟩
def wn : RD02.St := ⟨0, fun _ => 0#32⟩

theorem width8_rejected :
    ¬ ∀ so sn : RD02.St, width8Rel.holds (RD02.rd so) (RD02.rd sn) →
      (so.r 0 = 0#32 ↔ sn.r 1 = sn.r 0) := by
  intro h
  have hrel : width8Rel.holds (RD02.rd wo) (RD02.rd wn) :=
    (Relation.test_iff _ _ _).mp (by decide)
  have := (h wo wn hrel).mpr rfl
  exact absurd this (by decide)

/-- Guard: the `u` clause of RD03 guarded by `M = 0` in place of `M = 1`. The
    prefixes do not establish it (one lane, `E = 1`, `M = 0`, `u = 100`). -/
def guardRel : Relation :=
  [.guarded (RD03.isSet 4 1) (.guarded (RD03.isSet 5 0) (.eq 32 (.oldRead 1) (.newRead 1)))]

theorem guard_rejected :
    guardRel.test (RD03.oldRd (RD03.oldCut RD03.bad) 0) (RD03.newRd (RD03.newCut RD03.bad) 0) =
      false := by
  decide

/-- Entry source: the new `n` bound to the entry value of the old `acc`
    (the constant 0) in place of the input `n`. It fails at `n = 1`. -/
def entrySrcRel : Relation := [.eq 32 (.newRead 0) (.oldRead 1)]

theorem entrySrc_holds_n0 : entrySrcRel.test (RD02.rd (eo 0#32)) (RD02.rd (en 0#32)) = true := by
  decide

theorem entrySrc_rejected : entrySrcRel.test (RD02.rd (eo 1#32)) (RD02.rd (en 1#32)) = false := by
  decide

/-- Old value: the RD05 used value compared with the slot before the write
    (the cache `p`) without the guard. With the write of 20 over 10 the old
    side reads 20 and the cache holds 10. -/
theorem oldValue_rejected :
    ¬ ∀ z : RD05.Input, RD05.wr z.mem z.a z.v z.q = z.mem z.q :=
  RD05.cache_edge_not_total

/-- Measure: `toNat acc` in place of `toNat k`. It does not decrease on the
    iteration from `k = 1`, `acc = 0`. -/
def mo : RD02.St := ⟨0, fun x => if x = 0 then 1#32 else 0#32⟩

theorem measure_rejected :
    ¬ ∀ s : RD02.St, s.pc = 0 → s.r 0 ≠ 0#32 →
      ∃ t, (RD02.oldM RD02.stdO RD02.subDec).run 2 s = .next t ∧ (t.r 1).toNat < (s.r 1).toNat := by
  intro h
  obtain ⟨t, ht, lt⟩ := h mo rfl (by decide)
  have e : (RD02.oldM RD02.stdO RD02.subDec).run 2 mo =
      .next ⟨0, RD02.upd (RD02.upd mo.r 1 (mo.r 1 + (mo.r 0 &&& 15#32))) 0 (RD02.subDec (mo.r 0))⟩ :=
    rfl
  rw [e] at ht
  cases ht
  exact absurd lt (by decide)

/-- A hand-written `False`: an atom that never holds. It makes every back
    part vacuous, but the entry check rejects it for every input. -/
def falseRel : Relation := [.eq 1 (.const 0#1) (.const 1#1)]

theorem false_rejected (ro rn : Reader) : ¬ falseRel.holds ro rn := by
  intro h
  have := h.atom (List.mem_singleton.mpr rfl)
  simp [Atom.holds, Term.eval] at this

/-- `decide` cannot close the entry obligation for `falseRel`. -/
example : True := by
  fail_if_success
    have : falseRel.holds (RD02.rd (eo 0#32)) (RD02.rd (en 0#32)) := by decide
  trivial

/-- A contradictory premise: with `Admissible := False` the default
    conclusion holds even for the refuted RD01 consumer B. -/
theorem contradictory_vacuous :
    FunctionRefines (RD01.prodM 255#32 RD01.consumerB) (RD01.prodM 15#32 RD01.consumerB)
      RD01.init RD01.init (fun _ => False) Eq :=
  fun _ f => f.elim

/-- The optional conclusion requires an admissible input, so the same
    contradictory premise is rejected there. -/
theorem contradictory_rejected :
    ¬ FunctionTotal (RD01.prodM 255#32 RD01.consumerB) (RD01.prodM 15#32 RD01.consumerB)
      RD01.init RD01.init (fun _ => False) Eq :=
  fun ⟨⟨⟨_, f⟩, _⟩, _⟩ => f

/-- A one-directional refinement: the old side is undefined at `x = 0`, the
    new side returns 0. -/
abbrev partialM : Machine where
  State := W
  Obs := W
  step x := if x = 0#32 then .undef else .done x

abbrev totalM : Machine where
  State := W
  Obs := W
  step x := .done x

theorem zero_undef : partialM.Undefined (0#32 : W) := ⟨1, by simp [Machine.run]⟩

/-- The old program refines into the new one. -/
theorem oneWay_refines : FunctionRefines partialM totalM id id (fun _ => True) Eq := by
  intro x _ o ho
  refine ⟨o, ?_, rfl⟩
  by_cases h : x = 0#32
  · subst h
    exact absurd ho (not_returns_of_undefined zero_undef)
  · have e : o = x := Returns.unique ho (Returns.of_step (by simp [h]))
    subst e
    exact Returns.of_step rfl

/-- Passed off as an equality, the other direction fails at `x = 0`. -/
theorem oneWay_not_equal : ¬ FunctionRefines totalM partialM id id (fun _ => True) Eq := by
  intro h
  obtain ⟨_, ret, _⟩ := h 0#32 trivial 0#32 (Returns.of_step rfl)
  exact not_returns_of_undefined zero_undef ret

end RD07

end RegionDiscoveryTest

#print axioms RegionDiscoveryTest.RD01.low_consumer_refines
#print axioms RegionDiscoveryTest.RD01.full_not_established
#print axioms RegionDiscoveryTest.RD01.low_insufficient_B
#print axioms RegionDiscoveryTest.RD01.consumerB_rejected
#print axioms RegionDiscoveryTest.RD01.joint_demand_fails
#print axioms RegionDiscoveryTest.RD02.loop_refines
#print axioms RegionDiscoveryTest.RD02.loop_total
#print axioms RegionDiscoveryTest.RD02.all_changes_total
#print axioms RegionDiscoveryTest.RD02.addOne_breaks_rel
#print axioms RegionDiscoveryTest.RD03.lanes_refines
#print axioms RegionDiscoveryTest.RD03.nc_refines
#print axioms RegionDiscoveryTest.RD03.nc_lane_map
#print axioms RegionDiscoveryTest.RD03.wrong_rejected
#print axioms RegionDiscoveryTest.RD03.noKeep_rejected
#print axioms RegionDiscoveryTest.RD04.events_refines
#print axioms RegionDiscoveryTest.RD04.merged_rejected
#print axioms RegionDiscoveryTest.RD04.skip_rejected
#print axioms RegionDiscoveryTest.RD04.noTail_rejected
#print axioms RegionDiscoveryTest.RD04.stutter_rejected
#print axioms RegionDiscoveryTest.RD05.noFallback_rejected
#print axioms RegionDiscoveryTest.RD05.cache_edge_not_total
#print axioms RegionDiscoveryTest.RD05.fallback_edge_not_total
#print axioms RegionDiscoveryTest.RD07.readPoint_rejected
#print axioms RegionDiscoveryTest.RD07.width8_rejected
#print axioms RegionDiscoveryTest.RD07.guard_rejected
#print axioms RegionDiscoveryTest.RD07.entrySrc_rejected
#print axioms RegionDiscoveryTest.RD07.measure_rejected
#print axioms RegionDiscoveryTest.RD07.false_rejected
#print axioms RegionDiscoveryTest.RD07.contradictory_rejected
#print axioms RegionDiscoveryTest.RD07.oneWay_refines
#print axioms RegionDiscoveryTest.RD07.oneWay_not_equal
