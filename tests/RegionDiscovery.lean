import RegionCore.Simulation
import RegionCore.Relation
import RegionCore.Alignment

/-!
The abstract cases RD01 to RD05. The relation search of the retired Python
driver wrote this file. It is a fixed test of the Lean library now.

Each namespace holds two abstract machines, the relations that the discoverer
found at each cut pair (typed `RegionCore.Relation` atoms), and proofs of
`FunctionRefines` (and `FunctionTotal` with the discovered old-side rank)
for all inputs, through `functionRefines_of_cuts` and `cutObligation_of_arcs`.
No relation was given to the discoverer, except `RD05_SlotHinted`: there the
manual template `slot-read` was enabled. It is a check of a hinted result and
does not count as automatic discovery.
-/

open RegionCore RegionCore.Machine

namespace RegionDiscovery

set_option linter.unusedSimpArgs false

abbrev W := BitVec 32

/-- `a ≠ b` in the closed relation syntax. -/
def neAtom (w : Nat) (a b : Term w) : Atom := .guarded (.eq w a b) (.eq 1 (.const 0#1) (.const 1#1))

theorem imp_false_bit (P : Prop) : (P → (0#1 : BitVec 1) = 1#1) ↔ ¬ P :=
  ⟨fun h p => absurd (h p) (by decide), fun h p => absurd p h⟩

/-- A mask bit as a one-bit value. -/
def bit (b : Bool) (w : Nat) : BitVec w := if b then 1 else 0

/-- A memory write. -/
def wr (m : W → W) (a v : W) : W → W := fun x => if x = a then v else m x

macro "gclose" : tactic => `(tactic| first
  | assumption
  | with_reducible rfl
  | ((try dsimp only); bv_omega)
  | (simp only [BitVec.and_assoc, BitVec.reduceAnd, BitVec.add_zero, BitVec.zero_add] <;>
      first | with_reducible rfl | bv_omega)
  | simp_all
  | (simp_all <;> bv_omega))

macro "infeasible" : tactic => `(tactic| first
  | (exfalso; bv_omega)
  | (exfalso; simp_all)
  | simp_all)

/-! ## RD01_LowBits -/

namespace RD01_LowBits

structure OS where
  pc : Nat
  r_x : W
  r_r : W
  r_o : W

abbrev oldM : Machine where
  State := OS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_x, (s.r_x &&& 255#32), s.r_o⟩
    | 1 => .done (s.r_r &&& 15#32)
    | _ => .undef

structure NS where
  pc : Nat
  r_x : W
  r_r : W
  r_o : W

abbrev newM : Machine where
  State := NS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_x, (s.r_x &&& 15#32), s.r_o⟩
    | 1 => .done (s.r_r &&& 15#32)
    | _ => .undef

structure Inp where
  i0 : W
  deriving Inhabited

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, 0#32, 0#32⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, 0#32, 0#32⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_x).setWidth w
  | 1 => (s.r_r).setWidth w
  | 2 => (s.r_o).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_x).setWidth w
  | 1 => (s.r_r).setWidth w
  | 2 => (s.r_o).setWidth w
  | _ => 0

/-- Cut `E`: old `A`, new `A`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_x = sn.r_x) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `M`: old `B`, new `B`. -/
def rel1 : Relation := [.eq 32 (.and (.oldRead 1) (.const 15#32)) (.and (.newRead 1) (.const 15#32))]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      ((so.r_r &&& 15#32) = (sn.r_r &&& 15#32)) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel1.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_x, o_r, o_o⟩ := so
  obtain ⟨pn, n_x, n_r, n_o⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_x
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_x, (n_x &&& 255#32), o_o⟩,
        ⟨1, n_x, (n_x &&& 15#32), n_o⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨1, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, (rel1_iff _ _).mpr (by gclose)⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    have h0 := hr
    have e : o = (o_r &&& 15#32) := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨(n_r &&& 15#32), Returns.of_step (by simp only [newM]), e.trans (by gclose)⟩
  | _ + 2, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, (rel0_iff _ _).mpr (by gclose)⟩)
    (cutObligation_of_arcs progress cover)

end RD01_LowBits

/-! ## RD02_CountMask -/

namespace RD02_CountMask

structure OS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W
  r_m1 : W
  r_m : W
  r_a1 : W

abbrev oldM : Machine where
  State := OS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32, s.r_m1, s.r_m, s.r_a1⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨3, s.r_n, s.r_k, s.r_a, s.r_m1, s.r_m, s.r_a1⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a, s.r_m1, s.r_m, s.r_a1⟩
    | 2 => .next ⟨1, s.r_n, (s.r_k - 1#32), ((s.r_a + ((s.r_k &&& 255#32) &&& 15#32)) + 0#32), (s.r_k &&& 255#32), ((s.r_k &&& 255#32) &&& 15#32), (s.r_a + ((s.r_k &&& 255#32) &&& 15#32))⟩
    | 3 => .done s.r_a
    | _ => .undef

structure NS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W
  r_m : W

abbrev newM : Machine where
  State := NS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32, s.r_m⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨3, s.r_n, s.r_k, s.r_a, s.r_m⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a, s.r_m⟩
    | 2 => .next ⟨1, s.r_n, (s.r_k + 4294967295#32), (s.r_a + (s.r_k &&& 15#32)), (s.r_k &&& 15#32)⟩
    | 3 => .done s.r_a
    | _ => .undef

structure Inp where
  i0 : W
  deriving Inhabited

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, 0#32, 0#32, 0#32, 0#32, 0#32⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, 0#32, 0#32, 0#32⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | 3 => (s.r_m1).setWidth w
  | 4 => (s.r_m).setWidth w
  | 5 => (s.r_a1).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | 3 => (s.r_m).setWidth w
  | _ => 0

/-- Cut `P`: old `P`, new `P`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_n = sn.r_n) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `H`: old `H`, new `H`. -/
def rel1 : Relation := [.eq 32 (.oldRead 1) (.newRead 1),
   .eq 32 (.oldRead 2) (.newRead 2)]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      (so.r_k = sn.r_k) ∧ (so.r_a = sn.r_a) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `X`: old `X`, new `X`. -/
def rel2 : Relation := [.eq 32 (.oldRead 2) (.newRead 2)]
theorem rel2_iff (so : OS) (sn : NS) :
    rel2.holds (oldRd so) (newRd sn) ↔
      (so.r_a = sn.r_a) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel1.holds (oldRd so) (newRd sn)
  | 2, so, sn => so.pc = 3 ∧ sn.pc = 3 ∧ rel2.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 1, true, true⟩, ⟨1, 2, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_n, o_k, o_a, o_m1, o_m, o_a1⟩ := so
  obtain ⟨pn, n_n, n_k, n_a, n_m⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_n
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_n, n_n, 0#32, o_m1, o_m, o_a1⟩,
        ⟨1, n_n, n_n, 0#32, n_m⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨1, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1⟩ := hr
    subst o_k
    subst o_a
    by_cases c0 : (n_k = 0#32)
    · exact .inr ⟨⟨1, 2, true, true⟩, by decide, rfl, ⟨3, o_n, n_k, n_a, o_m1, o_m, o_a1⟩,
          ⟨3, n_n, n_k, n_a, n_m⟩,
          ⟨1, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, (rel2_iff _ _).mpr (by gclose)⟩
    · exact .inr ⟨⟨1, 1, true, true⟩, by decide, rfl, ⟨1, o_n, (n_k - 1#32), ((n_a + ((n_k &&& 255#32) &&& 15#32)) + 0#32), (n_k &&& 255#32), ((n_k &&& 255#32) &&& 15#32), (n_a + ((n_k &&& 255#32) &&& 15#32))⟩,
          ⟨1, n_n, (n_k + 4294967295#32), (n_a + (n_k &&& 15#32)), (n_k &&& 15#32)⟩,
          ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
          ⟨2, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 2, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel2_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_a
    have e : o = n_a := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨n_a, Returns.of_step (by simp only [newM]), e.trans (by gclose)⟩
  | _ + 3, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, (rel0_iff _ _).mpr (by gclose)⟩)
    (cutObligation_of_arcs progress cover)

theorem oldTotal : OldTotal oldM entryO (fun _ => True) := by
  refine ⟨⟨default, trivial⟩, fun z _ => ?_⟩
  have loop : ∀ s : OS, s.pc = 1 → ∃ o, oldM.Returns s o := by
    refine returns_of_measure (M := oldM) (fun s => s.pc = 1) (fun s => s.r_k.toNat) ?_
    intro s hs
    obtain ⟨po, o_n, o_k, o_a, o_m1, o_m, o_a1⟩ := s
    simp only at hs
    subst hs
    by_cases c0 : (o_k = 0#32)
    · exact .inl ⟨o_a, ⟨2, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩⟩
    · refine .inr ⟨2, ⟨1, o_n, (o_k - 1#32), ((o_a + ((o_k &&& 255#32) &&& 15#32)) + 0#32), (o_k &&& 255#32), ((o_k &&& 255#32) &&& 15#32), (o_a + ((o_k &&& 255#32) &&& 15#32))⟩, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte], rfl, ?_⟩
      show ((o_k - 1#32)).toNat < o_k.toNat
      bv_omega
  show ∃ o, oldM.Returns (entryO z) o
  obtain ⟨o, ret⟩ := loop ⟨1, (entryO z).r_n, (entryO z).r_n, 0#32, (entryO z).r_m1, (entryO z).r_m, (entryO z).r_a1⟩ rfl
  exact ⟨o, Returns.of_reaches ⟨1, by simp only [Machine.run, oldM]⟩ ret⟩

theorem total : FunctionTotal oldM newM entryO entryN (fun _ => True) Eq :=
  ⟨oldTotal, refines⟩

end RD02_CountMask

/-! ## RD02_Counter -/

namespace RD02_Counter

structure OS where
  pc : Nat
  r_n : W
  r_k : W
  r_acc : W
  r_m : W

abbrev oldM : Machine where
  State := OS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32, s.r_m⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨3, s.r_n, s.r_k, s.r_acc, s.r_m⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_acc, s.r_m⟩
    | 2 => .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_acc + (s.r_k &&& 15#32)), (s.r_k &&& 15#32)⟩
    | 3 => .done s.r_acc
    | _ => .undef

structure NS where
  pc : Nat
  r_n : W
  r_i : W
  r_acc : W
  r_d : W
  r_m : W

abbrev newM : Machine where
  State := NS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, 0#32, 0#32, s.r_d, s.r_m⟩
    | 1 => if (s.r_i = s.r_n) then .next ⟨3, s.r_n, s.r_i, s.r_acc, s.r_d, s.r_m⟩
        else .next ⟨2, s.r_n, s.r_i, s.r_acc, s.r_d, s.r_m⟩
    | 2 => .next ⟨1, s.r_n, (s.r_i + 1#32), (s.r_acc + ((s.r_n - s.r_i) &&& 15#32)), (s.r_n - s.r_i), ((s.r_n - s.r_i) &&& 15#32)⟩
    | 3 => .done s.r_acc
    | _ => .undef

structure Inp where
  i0 : W
  deriving Inhabited

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, 0#32, 0#32, 0#32⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, 0#32, 0#32, 0#32, 0#32⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_acc).setWidth w
  | 3 => (s.r_m).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_i).setWidth w
  | 2 => (s.r_acc).setWidth w
  | 3 => (s.r_d).setWidth w
  | 4 => (s.r_m).setWidth w
  | _ => 0

/-- Cut `P`: old `P`, new `P`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_n = sn.r_n) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `H`: old `H`, new `H`. -/
def rel1 : Relation := [.eq 32 (.oldRead 1) (.sub (.newRead 0) (.newRead 1)),
   .eq 32 (.oldRead 2) (.newRead 2)]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      (so.r_k = (sn.r_n - sn.r_i)) ∧ (so.r_acc = sn.r_acc) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `X`: old `X`, new `X`. -/
def rel2 : Relation := [.eq 32 (.oldRead 2) (.newRead 2)]
theorem rel2_iff (so : OS) (sn : NS) :
    rel2.holds (oldRd so) (newRd sn) ↔
      (so.r_acc = sn.r_acc) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel1.holds (oldRd so) (newRd sn)
  | 2, so, sn => so.pc = 3 ∧ sn.pc = 3 ∧ rel2.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 1, true, true⟩, ⟨1, 2, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_n, o_k, o_acc, o_m⟩ := so
  obtain ⟨pn, n_n, n_i, n_acc, n_d, n_m⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_n
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_n, n_n, 0#32, o_m⟩,
        ⟨1, n_n, 0#32, 0#32, n_d, n_m⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨1, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1⟩ := hr
    subst o_k
    subst o_acc
    by_cases c0 : ((n_n - n_i) = 0#32)
    · by_cases c1 : (n_i = n_n)
      · exact .inr ⟨⟨1, 2, true, true⟩, by decide, rfl, ⟨3, o_n, (n_n - n_i), n_acc, o_m⟩,
            ⟨3, n_n, n_i, n_acc, n_d, n_m⟩,
            ⟨1, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
            ⟨1, by simp only [Machine.run, newM, c1, ↓reduceIte]⟩,
            rfl, rfl, (rel2_iff _ _).mpr (by gclose)⟩
      · infeasible
    · by_cases c1 : (n_i = n_n)
      · infeasible
      · exact .inr ⟨⟨1, 1, true, true⟩, by decide, rfl, ⟨1, o_n, ((n_n - n_i) - 1#32), (n_acc + ((n_n - n_i) &&& 15#32)), ((n_n - n_i) &&& 15#32)⟩,
            ⟨1, n_n, (n_i + 1#32), (n_acc + ((n_n - n_i) &&& 15#32)), (n_n - n_i), ((n_n - n_i) &&& 15#32)⟩,
            ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
            ⟨2, by simp only [Machine.run, newM, c1, ↓reduceIte]⟩,
            rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 2, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel2_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_acc
    have e : o = n_acc := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨n_acc, Returns.of_step (by simp only [newM]), e.trans (by gclose)⟩
  | _ + 3, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, (rel0_iff _ _).mpr (by gclose)⟩)
    (cutObligation_of_arcs progress cover)

theorem oldTotal : OldTotal oldM entryO (fun _ => True) := by
  refine ⟨⟨default, trivial⟩, fun z _ => ?_⟩
  have loop : ∀ s : OS, s.pc = 1 → ∃ o, oldM.Returns s o := by
    refine returns_of_measure (M := oldM) (fun s => s.pc = 1) (fun s => s.r_k.toNat) ?_
    intro s hs
    obtain ⟨po, o_n, o_k, o_acc, o_m⟩ := s
    simp only at hs
    subst hs
    by_cases c0 : (o_k = 0#32)
    · exact .inl ⟨o_acc, ⟨2, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩⟩
    · refine .inr ⟨2, ⟨1, o_n, (o_k - 1#32), (o_acc + (o_k &&& 15#32)), (o_k &&& 15#32)⟩, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte], rfl, ?_⟩
      show ((o_k - 1#32)).toNat < o_k.toNat
      bv_omega
  show ∃ o, oldM.Returns (entryO z) o
  obtain ⟨o, ret⟩ := loop ⟨1, (entryO z).r_n, (entryO z).r_n, 0#32, (entryO z).r_m⟩ rfl
  exact ⟨o, Returns.of_reaches ⟨1, by simp only [Machine.run, oldM]⟩ ret⟩

theorem total : FunctionTotal oldM newM entryO entryN (fun _ => True) Eq :=
  ⟨oldTotal, refines⟩

end RD02_Counter

/-! ## RD03_Lanes -/

namespace RD03_Lanes

variable {L : Nat}

structure OS (L : Nat) where
  pc : Nat
  r_x : (Fin L → W)
  r_out : (Fin L → W)
  r_E : (Fin L → Bool)
  r_M : (Fin L → Bool)
  r_t : (Fin L → W)
  r_x1 : (Fin L → W)
  r_t2 : (Fin L → W)

abbrev oldM (L : Nat) : Machine where
  State := OS L
  Obs := (Fin L → W)
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_x, s.r_out, s.r_E, s.r_M, (fun l => (if (s.r_E l = true) then (s.r_x l + 1#32) else s.r_t l)), (fun l => (s.r_x l + 1#32)), s.r_t2⟩
    | 1 => .next ⟨2, s.r_x, (fun l => (if (s.r_E l = true) then (s.r_t l + 2#32) else s.r_out l)), s.r_E, s.r_M, s.r_t, s.r_x1, (fun l => (s.r_t l + 2#32))⟩
    | 2 => .done s.r_out
    | _ => .undef

structure NS (L : Nat) where
  pc : Nat
  r_x : (Fin L → W)
  r_out : (Fin L → W)
  r_E : (Fin L → Bool)
  r_M : (Fin L → Bool)
  r_u : (Fin L → W)
  r_w : (Fin L → W)
  r_x1 : (Fin L → W)
  r_x2 : (Fin L → W)
  r_w2 : (Fin L → W)
  r_u2 : (Fin L → W)

abbrev newM (L : Nat) : Machine where
  State := NS L
  Obs := (Fin L → W)
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_x, s.r_out, s.r_E, s.r_M, (fun l => (if ((s.r_E l && s.r_M l) = true) then (s.r_x l + 1#32) else s.r_u l)), s.r_w, (fun l => (s.r_x l + 1#32)), s.r_x2, s.r_w2, s.r_u2⟩
    | 1 => .next ⟨2, s.r_x, s.r_out, s.r_E, s.r_M, s.r_u, (fun l => (if ((s.r_E l && (!s.r_M l)) = true) then (s.r_x l + 1#32) else s.r_w l)), s.r_x1, (fun l => (s.r_x l + 1#32)), s.r_w2, s.r_u2⟩
    | 2 => .next ⟨3, s.r_x, (fun l => (if ((s.r_E l && (!s.r_M l)) = true) then (s.r_w l + 2#32) else s.r_out l)), s.r_E, s.r_M, s.r_u, s.r_w, s.r_x1, s.r_x2, (fun l => (s.r_w l + 2#32)), s.r_u2⟩
    | 3 => .next ⟨4, s.r_x, (fun l => (if ((s.r_E l && s.r_M l) = true) then (s.r_u l + 2#32) else s.r_out l)), s.r_E, s.r_M, s.r_u, s.r_w, s.r_x1, s.r_x2, s.r_w2, (fun l => (s.r_u l + 2#32))⟩
    | 4 => .done s.r_out
    | _ => .undef

structure Inp (L : Nat) where
  i0 : (Fin L → W)
  i1 : (Fin L → W)
  i2 : (Fin L → Bool)
  i3 : (Fin L → Bool)
  fo_t : (Fin L → W)
  fn_u : (Fin L → W)
  fn_w : (Fin L → W)
instance : Inhabited (Inp L) := ⟨⟨default, default, default, default, default, default, default⟩⟩

abbrev entryO (z : Inp L) : OS L := ⟨0, z.i0, z.i1, z.i2, z.i3, z.fo_t, fun _ => 0#32, fun _ => 0#32⟩
abbrev entryN (z : Inp L) : NS L := ⟨0, z.i0, z.i1, z.i2, z.i3, z.fn_u, z.fn_w, fun _ => 0#32, fun _ => 0#32, fun _ => 0#32, fun _ => 0#32⟩

def oldRd (s : OS L) (l : Fin L) : Reader := fun w slot => match slot with
  | 0 => (s.r_x l).setWidth w
  | 1 => (s.r_out l).setWidth w
  | 2 => bit (s.r_E l) w
  | 3 => bit (s.r_M l) w
  | 4 => (s.r_t l).setWidth w
  | 5 => (s.r_x1 l).setWidth w
  | 6 => (s.r_t2 l).setWidth w
  | _ => 0

def newRd (s : NS L) (l : Fin L) : Reader := fun w slot => match slot with
  | 0 => (s.r_x l).setWidth w
  | 1 => (s.r_out l).setWidth w
  | 2 => bit (s.r_E l) w
  | 3 => bit (s.r_M l) w
  | 4 => (s.r_u l).setWidth w
  | 5 => (s.r_w l).setWidth w
  | 6 => (s.r_x1 l).setWidth w
  | 7 => (s.r_x2 l).setWidth w
  | 8 => (s.r_w2 l).setWidth w
  | 9 => (s.r_u2 l).setWidth w
  | _ => 0

/-- Cut `E`: old `A`, new `A`. -/
def rel0 : Relation := [.guarded (.eq 1 (.newRead 2) (.const 0#1)) (.eq 32 (.oldRead 1) (.newRead 1)),
   .guarded (.eq 1 (.newRead 2) (.const 1#1)) (.eq 32 (.oldRead 0) (.newRead 0)),
   .eq 1 (.oldRead 2) (.newRead 2)]
theorem rel0_iff (so : OS L) (sn : NS L) (l : Fin L) :
    rel0.holds (oldRd so l) (newRd sn l) ↔
      ((bit (sn.r_E l) 1 = 0#1) → (so.r_out l = sn.r_out l)) ∧ ((bit (sn.r_E l) 1 = 1#1) → (so.r_x l = sn.r_x l)) ∧ (bit (so.r_E l) 1 = bit (sn.r_E l) 1) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `M`: old `B`, new `C`. -/
def rel1 : Relation := [.guarded (.eq 1 (.newRead 2) (.const 0#1)) (.eq 32 (.oldRead 1) (.newRead 1)),
   .guarded (.eq 1 (.newRead 2) (.const 1#1)) (.guarded (.eq 1 (.newRead 3) (.const 0#1)) (.eq 32 (.oldRead 4) (.newRead 5))),
   .guarded (.eq 1 (.newRead 2) (.const 1#1)) (.guarded (.eq 1 (.newRead 3) (.const 1#1)) (.eq 32 (.oldRead 4) (.newRead 4))),
   .eq 1 (.oldRead 2) (.newRead 2)]
theorem rel1_iff (so : OS L) (sn : NS L) (l : Fin L) :
    rel1.holds (oldRd so l) (newRd sn l) ↔
      ((bit (sn.r_E l) 1 = 0#1) → (so.r_out l = sn.r_out l)) ∧ ((bit (sn.r_E l) 1 = 1#1) → ((bit (sn.r_M l) 1 = 0#1) → (so.r_t l = sn.r_w l))) ∧ ((bit (sn.r_E l) 1 = 1#1) → ((bit (sn.r_M l) 1 = 1#1) → (so.r_t l = sn.r_u l))) ∧ (bit (so.r_E l) 1 = bit (sn.r_E l) 1) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `X`: old `X`, new `X`. -/
def rel2 : Relation := [.eq 32 (.oldRead 1) (.newRead 1)]
theorem rel2_iff (so : OS L) (sn : NS L) (l : Fin L) :
    rel2.holds (oldRd so l) (newRd sn l) ↔
      (so.r_out l = sn.r_out l) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V {L : Nat} : Nat → OS L → NS L → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ ∀ l, rel0.holds (oldRd so l) (newRd sn l)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 2 ∧ ∀ l, rel1.holds (oldRd so l) (newRd sn l)
  | 2, so, sn => so.pc = 2 ∧ sn.pc = 4 ∧ ∀ l, rel2.holds (oldRd so l) (newRd sn l)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 2, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover {L : Nat} : ∀ i so sn, V i so sn → ∀ n o, (oldM L).run n so = .done o →
    (∃ o', (newM L).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM L) (newM L) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_x, o_out, o_E, o_M, o_t, o_x1, o_t2⟩ := so
  obtain ⟨pn, n_x, n_out, n_E, n_M, n_u, n_w, n_x1, n_x2, n_w2, n_u2⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, o_x, o_out, o_E, o_M, (fun l => (if (o_E l = true) then (o_x l + 1#32) else o_t l)), (fun l => (o_x l + 1#32)), o_t2⟩,
        ⟨2, n_x, n_out, n_E, n_M, (fun l => (if ((n_E l && n_M l) = true) then (n_x l + 1#32) else n_u l)), (fun l => (if ((n_E l && (!n_M l)) = true) then (n_x l + 1#32) else n_w l)), (fun l => (n_x l + 1#32)), (fun l => (n_x l + 1#32)), n_w2, n_u2⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨2, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, fun l => (rel1_iff _ _ l).mpr (by have h := (rel0_iff _ _ l).mp (hr l); revert h; cases hb0 : o_E l <;> cases hb1 : o_M l <;> cases hb2 : n_E l <;> cases hb3 : n_M l <;> simp_all [bit])⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    exact .inr ⟨⟨1, 2, true, true⟩, by decide, rfl, ⟨2, o_x, (fun l => (if (o_E l = true) then (o_t l + 2#32) else o_out l)), o_E, o_M, o_t, o_x1, (fun l => (o_t l + 2#32))⟩,
        ⟨4, n_x, (fun l => (if ((n_E l && n_M l) = true) then (n_u l + 2#32) else (if ((n_E l && (!n_M l)) = true) then (n_w l + 2#32) else n_out l))), n_E, n_M, n_u, n_w, n_x1, n_x2, (fun l => (n_w l + 2#32)), (fun l => (n_u l + 2#32))⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨2, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, fun l => (rel2_iff _ _ l).mpr (by have h := (rel1_iff _ _ l).mp (hr l); revert h; cases hb0 : o_E l <;> cases hb1 : o_M l <;> cases hb2 : n_E l <;> cases hb3 : n_M l <;> simp_all [bit])⟩
  | 2, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    have e : o = o_out := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨n_out, Returns.of_step (by simp only [newM]), e.trans (funext fun l => by have h := (rel2_iff _ _ l).mp (hr l); revert h; cases hb0 : o_E l <;> cases hb1 : o_M l <;> cases hb2 : n_E l <;> cases hb3 : n_M l <;> simp_all [bit])⟩
  | _ + 3, v => exact v.elim

theorem refines {L : Nat} : FunctionRefines (oldM L) (newM L) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, fun l => (rel0_iff _ _ l).mpr (by simp_all)⟩)
    (cutObligation_of_arcs progress cover)

end RD03_Lanes

/-! ## RD04_Half -/

namespace RD04_Half

structure OS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W

abbrev oldM : Machine where
  State := OS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨3, s.r_n, s.r_k, s.r_a⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a⟩
    | 2 => .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 3 => .done s.r_a
    | _ => .undef

structure NS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W

abbrev newM : Machine where
  State := NS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨4, s.r_n, s.r_k, s.r_a⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a⟩
    | 2 => if ((s.r_k - 1#32) = 0#32) then .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
        else .next ⟨3, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 3 => .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 4 => .done s.r_a
    | _ => .undef

structure Inp where
  i0 : W
  deriving Inhabited

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, 0#32, 0#32⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, 0#32, 0#32⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | _ => 0

/-- Cut `P`: old `P`, new `P`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_n = sn.r_n) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `H`: old `H`, new `H`. -/
def rel1 : Relation := [.eq 32 (.oldRead 1) (.newRead 1),
   .eq 32 (.oldRead 2) (.newRead 2)]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      (so.r_k = sn.r_k) ∧ (so.r_a = sn.r_a) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `half`: old `H`, new `H`. -/
def rel2 : Relation := [.eq 32 (.oldRead 1) (.sub (.newRead 1) (.const 1#32)),
   .eq 32 (.oldRead 2) (.add (.newRead 1) (.newRead 2)),
   neAtom 32 (.oldRead 1) (.const 0#32),
   neAtom 32 (.newRead 1) (.const 0#32),
   neAtom 32 (.sub (.newRead 1) (.const 1#32)) (.const 0#32)]
theorem rel2_iff (so : OS) (sn : NS) :
    rel2.holds (oldRd so) (newRd sn) ↔
      (so.r_k = (sn.r_k - 1#32)) ∧ (so.r_a = (sn.r_k + sn.r_a)) ∧ ¬ (so.r_k = 0#32) ∧ ¬ (sn.r_k = 0#32) ∧ ¬ ((sn.r_k - 1#32) = 0#32) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `tail`: old `H`, new `B`. -/
def rel3 : Relation := [.eq 32 (.oldRead 1) (.const 0#32),
   .eq 32 (.oldRead 2) (.add (.newRead 2) (.const 1#32)),
   .eq 32 (.newRead 1) (.const 1#32)]
theorem rel3_iff (so : OS) (sn : NS) :
    rel3.holds (oldRd so) (newRd sn) ↔
      (so.r_k = 0#32) ∧ (so.r_a = (sn.r_a + 1#32)) ∧ (sn.r_k = 1#32) := by
  simp only [rel3, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `X`: old `X`, new `X`. -/
def rel4 : Relation := [.eq 32 (.oldRead 2) (.newRead 2)]
theorem rel4_iff (so : OS) (sn : NS) :
    rel4.holds (oldRd so) (newRd sn) ↔
      (so.r_a = sn.r_a) := by
  simp only [rel4, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel1.holds (oldRd so) (newRd sn)
  | 2, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel2.holds (oldRd so) (newRd sn)
  | 3, so, sn => so.pc = 1 ∧ sn.pc = 2 ∧ rel3.holds (oldRd so) (newRd sn)
  | 4, so, sn => so.pc = 3 ∧ sn.pc = 4 ∧ rel4.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 4, true, true⟩, ⟨1, 2, true, false⟩, ⟨2, 1, true, true⟩, ⟨1, 3, true, true⟩, ⟨3, 1, false, true⟩]

def rankOld : Nat → Nat
  | 3 => 1
  | _ => 0

def rankNew : Nat → Nat
  | 1 => 1
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_n, o_k, o_a⟩ := so
  obtain ⟨pn, n_n, n_k, n_a⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_n
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_n, n_n, 0#32⟩,
        ⟨1, n_n, n_n, 0#32⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨1, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1⟩ := hr
    subst o_k
    subst o_a
    by_cases c0 : (n_k = 0#32)
    · exact .inr ⟨⟨1, 4, true, true⟩, by decide, rfl, ⟨3, o_n, n_k, n_a⟩,
          ⟨4, n_n, n_k, n_a⟩,
          ⟨1, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, (rel4_iff _ _).mpr (by gclose)⟩
    · by_cases c1 : ((n_k - 1#32) = 0#32)
      · by_cases c2 : (n_k = 1#32)
        · exact .inr ⟨⟨1, 3, true, true⟩, by decide, rfl, ⟨1, o_n, (n_k - 1#32), (n_a + n_k)⟩,
              ⟨2, n_n, n_k, n_a⟩,
              ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
              ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
              rfl, rfl, (rel3_iff _ _).mpr ⟨by gclose, by gclose, by gclose⟩⟩
        · infeasible
      · exact .inr ⟨⟨1, 2, true, false⟩, by decide, rfl, ⟨1, o_n, (n_k - 1#32), (n_a + n_k)⟩,
            ⟨1, n_n, n_k, n_a⟩,
            ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
            rfl,
            rfl, rfl, (rel2_iff _ _).mpr ⟨by gclose, by gclose, by gclose, by gclose, by gclose⟩⟩
  | 2, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel2_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1, h2, h3, h4⟩ := hr
    subst o_k
    subst o_a
    by_cases c0 : ((n_k - 1#32) = 0#32)
    · infeasible
    · by_cases c1 : (n_k = 0#32)
      · infeasible
      · exact .inr ⟨⟨2, 1, true, true⟩, by decide, rfl, ⟨1, o_n, ((n_k - 1#32) - 1#32), ((n_k + n_a) + (n_k - 1#32))⟩,
            ⟨1, n_n, ((n_k - 1#32) - 1#32), ((n_a + n_k) + (n_k - 1#32))⟩,
            ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
            ⟨3, by simp only [Machine.run, newM, c1, c0, ↓reduceIte]⟩,
            rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 3, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel3_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1, h2⟩ := hr
    subst o_k
    subst o_a
    subst n_k
    by_cases c0 : ((1#32 - 1#32) = 0#32)
    · exact .inr ⟨⟨3, 1, false, true⟩, by decide, rfl, ⟨1, o_n, 0#32, (n_a + 1#32)⟩,
          ⟨1, n_n, (1#32 - 1#32), (n_a + 1#32)⟩,
          rfl,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
    · infeasible
  | 4, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel4_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_a
    have e : o = n_a := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨n_a, Returns.of_step (by simp only [newM]), e.trans (by gclose)⟩
  | _ + 5, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, (rel0_iff _ _).mpr (by gclose)⟩)
    (cutObligation_of_arcs progress cover)

theorem oldTotal : OldTotal oldM entryO (fun _ => True) := by
  refine ⟨⟨default, trivial⟩, fun z _ => ?_⟩
  have loop : ∀ s : OS, s.pc = 1 → ∃ o, oldM.Returns s o := by
    refine returns_of_measure (M := oldM) (fun s => s.pc = 1) (fun s => s.r_k.toNat) ?_
    intro s hs
    obtain ⟨po, o_n, o_k, o_a⟩ := s
    simp only at hs
    subst hs
    by_cases c0 : (o_k = 0#32)
    · exact .inl ⟨o_a, ⟨2, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩⟩
    · refine .inr ⟨2, ⟨1, o_n, (o_k - 1#32), (o_a + o_k)⟩, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte], rfl, ?_⟩
      show ((o_k - 1#32)).toNat < o_k.toNat
      bv_omega
  show ∃ o, oldM.Returns (entryO z) o
  obtain ⟨o, ret⟩ := loop ⟨1, (entryO z).r_n, (entryO z).r_n, 0#32⟩ rfl
  exact ⟨o, Returns.of_reaches ⟨1, by simp only [Machine.run, oldM]⟩ ret⟩

theorem total : FunctionTotal oldM newM entryO entryN (fun _ => True) Eq :=
  ⟨oldTotal, refines⟩

end RD04_Half

/-! ## RD04_StopHit -/

namespace RD04_StopHit

structure OS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W

abbrev oldM : Machine where
  State := OS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨3, s.r_n, s.r_k, s.r_a⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a⟩
    | 2 => .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 3 => .done s.r_a
    | _ => .undef

structure NS where
  pc : Nat
  r_n : W
  r_k : W
  r_a : W

abbrev newM : Machine where
  State := NS
  Obs := W
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_n, s.r_n, 0#32⟩
    | 1 => if (s.r_k = 0#32) then .next ⟨4, s.r_n, s.r_k, s.r_a⟩
        else .next ⟨2, s.r_n, s.r_k, s.r_a⟩
    | 2 => if ((s.r_k - 1#32) = 0#32) then .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
        else .next ⟨3, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 3 => .next ⟨1, s.r_n, (s.r_k - 1#32), (s.r_a + s.r_k)⟩
    | 4 => .done s.r_a
    | _ => .undef

structure Inp where
  i0 : W
  deriving Inhabited

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, 0#32, 0#32⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, 0#32, 0#32⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_n).setWidth w
  | 1 => (s.r_k).setWidth w
  | 2 => (s.r_a).setWidth w
  | _ => 0

/-- Cut `P`: old `P`, new `P`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_n = sn.r_n) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `H`: old `H`, new `H`. -/
def rel1 : Relation := [.eq 32 (.oldRead 1) (.newRead 1),
   .eq 32 (.oldRead 2) (.newRead 2)]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      (so.r_k = sn.r_k) ∧ (so.r_a = sn.r_a) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `X`: old `X`, new `X`. -/
def rel2 : Relation := [.eq 32 (.oldRead 2) (.newRead 2)]
theorem rel2_iff (so : OS) (sn : NS) :
    rel2.holds (oldRd so) (newRd sn) ↔
      (so.r_a = sn.r_a) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ rel1.holds (oldRd so) (newRd sn)
  | 2, so, sn => so.pc = 3 ∧ sn.pc = 4 ∧ rel2.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨1, 2, true, true⟩, ⟨1, 1, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_n, o_k, o_a⟩ := so
  obtain ⟨pn, n_n, n_k, n_a⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_n
    exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_n, n_n, 0#32⟩,
        ⟨1, n_n, n_n, 0#32⟩,
        ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
        ⟨1, by simp only [Machine.run, newM, ↓reduceIte]⟩,
        rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 1, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1⟩ := hr
    subst o_k
    subst o_a
    by_cases c0 : (n_k = 0#32)
    · exact .inr ⟨⟨1, 2, true, true⟩, by decide, rfl, ⟨3, o_n, n_k, n_a⟩,
          ⟨4, n_n, n_k, n_a⟩,
          ⟨1, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, (rel2_iff _ _).mpr (by gclose)⟩
    · by_cases c1 : ((n_k - 1#32) = 0#32)
      · exact .inr ⟨⟨1, 1, true, true⟩, by decide, rfl, ⟨1, o_n, (n_k - 1#32), (n_a + n_k)⟩,
            ⟨1, n_n, (n_k - 1#32), (n_a + n_k)⟩,
            ⟨2, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩,
            ⟨2, by simp only [Machine.run, newM, c0, c1, ↓reduceIte]⟩,
            rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
      · exact .inr ⟨⟨1, 1, true, true⟩, by decide, rfl, ⟨1, o_n, ((n_k - 1#32) - 1#32), ((n_a + n_k) + (n_k - 1#32))⟩,
            ⟨1, n_n, ((n_k - 1#32) - 1#32), ((n_a + n_k) + (n_k - 1#32))⟩,
            ⟨4, by decide, by simp only [Machine.run, oldM, c0, c1, ↓reduceIte]⟩,
            ⟨3, by simp only [Machine.run, newM, c0, c1, ↓reduceIte]⟩,
            rfl, rfl, (rel1_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 2, ⟨hpo, hpn, hr⟩ =>
    simp only at hpo hpn
    subst hpo hpn
    rw [rel2_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_a
    have e : o = n_a := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨n_a, Returns.of_step (by simp only [newM]), e.trans (by gclose)⟩
  | _ + 3, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, (rel0_iff _ _).mpr (by gclose)⟩)
    (cutObligation_of_arcs progress cover)

theorem oldTotal : OldTotal oldM entryO (fun _ => True) := by
  refine ⟨⟨default, trivial⟩, fun z _ => ?_⟩
  have loop : ∀ s : OS, s.pc = 1 → ∃ o, oldM.Returns s o := by
    refine returns_of_measure (M := oldM) (fun s => s.pc = 1) (fun s => s.r_k.toNat) ?_
    intro s hs
    obtain ⟨po, o_n, o_k, o_a⟩ := s
    simp only at hs
    subst hs
    by_cases c0 : (o_k = 0#32)
    · exact .inl ⟨o_a, ⟨2, by simp only [Machine.run, oldM, c0, ↓reduceIte]⟩⟩
    · refine .inr ⟨2, ⟨1, o_n, (o_k - 1#32), (o_a + o_k)⟩, by decide, by simp only [Machine.run, oldM, c0, ↓reduceIte], rfl, ?_⟩
      show ((o_k - 1#32)).toNat < o_k.toNat
      bv_omega
  show ∃ o, oldM.Returns (entryO z) o
  obtain ⟨o, ret⟩ := loop ⟨1, (entryO z).r_n, (entryO z).r_n, 0#32⟩ rfl
  exact ⟨o, Returns.of_reaches ⟨1, by simp only [Machine.run, oldM]⟩ ret⟩

theorem total : FunctionTotal oldM newM entryO entryN (fun _ => True) Eq :=
  ⟨oldTotal, refines⟩

end RD04_StopHit

/-! ## RD05_SlotHinted -/

namespace RD05_SlotHinted

structure OS where
  pc : Nat
  r_a : W
  r_v : W
  r_q : W
  r_r : W
  r_mem : (W → W)

abbrev oldM : Machine where
  State := OS
  Obs := W × (W → W)
  step s := match s.pc with
    | 0 => .next ⟨1, s.r_a, s.r_v, s.r_q, s.r_r, (wr s.r_mem s.r_a s.r_v)⟩
    | 1 => .done ((s.r_mem s.r_q), s.r_mem)
    | _ => .undef

structure NS where
  pc : Nat
  r_a : W
  r_v : W
  r_q : W
  r_p : W
  r_c : W
  r_r : W
  r_mem : (W → W)

abbrev newM : Machine where
  State := NS
  Obs := W × (W → W)
  step s := match s.pc with
    | 0 => if (((wr s.r_mem s.r_a s.r_v) s.r_q) = (s.r_mem s.r_q)) then .next ⟨1, s.r_a, s.r_v, s.r_q, (s.r_mem s.r_q), ((wr s.r_mem s.r_a s.r_v) s.r_q), s.r_r, (wr s.r_mem s.r_a s.r_v)⟩
        else .next ⟨2, s.r_a, s.r_v, s.r_q, (s.r_mem s.r_q), ((wr s.r_mem s.r_a s.r_v) s.r_q), s.r_r, (wr s.r_mem s.r_a s.r_v)⟩
    | 1 => .done (s.r_p, s.r_mem)
    | 2 => .done ((s.r_mem s.r_q), s.r_mem)
    | _ => .undef

structure Inp where
  i0 : W
  i1 : W
  i2 : W
  mem : (W → W)
instance : Inhabited (Inp) := ⟨⟨default, default, default, default⟩⟩

abbrev entryO (z : Inp) : OS := ⟨0, z.i0, z.i1, z.i2, 0#32, z.mem⟩
abbrev entryN (z : Inp) : NS := ⟨0, z.i0, z.i1, z.i2, 0#32, 0#32, 0#32, z.mem⟩

def oldRd (s : OS) : Reader := fun w slot => match slot with
  | 0 => (s.r_a).setWidth w
  | 1 => (s.r_v).setWidth w
  | 2 => (s.r_q).setWidth w
  | 3 => (s.r_r).setWidth w
  | 4 => (s.r_mem s.r_a).setWidth w
  | 5 => (s.r_mem s.r_v).setWidth w
  | 6 => (s.r_mem s.r_q).setWidth w
  | 7 => (s.r_mem s.r_r).setWidth w
  | _ => 0

def newRd (s : NS) : Reader := fun w slot => match slot with
  | 0 => (s.r_a).setWidth w
  | 1 => (s.r_v).setWidth w
  | 2 => (s.r_q).setWidth w
  | 3 => (s.r_p).setWidth w
  | 4 => (s.r_c).setWidth w
  | 5 => (s.r_r).setWidth w
  | 6 => (s.r_mem s.r_a).setWidth w
  | 7 => (s.r_mem s.r_v).setWidth w
  | 8 => (s.r_mem s.r_q).setWidth w
  | 9 => (s.r_mem s.r_p).setWidth w
  | 10 => (s.r_mem s.r_c).setWidth w
  | 11 => (s.r_mem s.r_r).setWidth w
  | _ => 0

/-- Cut `E`: old `A`, new `A`. -/
def rel0 : Relation := [.eq 32 (.oldRead 0) (.newRead 0),
   .eq 32 (.oldRead 1) (.newRead 1),
   .eq 32 (.oldRead 2) (.newRead 2),
   .eq 32 (.oldRead 6) (.newRead 8)]
theorem rel0_iff (so : OS) (sn : NS) :
    rel0.holds (oldRd so) (newRd sn) ↔
      (so.r_a = sn.r_a) ∧ (so.r_v = sn.r_v) ∧ (so.r_q = sn.r_q) ∧ ((so.r_mem so.r_q) = (sn.r_mem sn.r_q)) := by
  simp only [rel0, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `U`: old `B`, new `U`. -/
def rel1 : Relation := [.eq 32 (.oldRead 6) (.newRead 3)]
theorem rel1_iff (so : OS) (sn : NS) :
    rel1.holds (oldRd so) (newRd sn) ↔
      ((so.r_mem so.r_q) = sn.r_p) := by
  simp only [rel1, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

/-- Cut `F`: old `B`, new `F`. -/
def rel2 : Relation := [.eq 32 (.oldRead 2) (.newRead 2),
   .eq 32 (.oldRead 6) (.newRead 8)]
theorem rel2_iff (so : OS) (sn : NS) :
    rel2.holds (oldRd so) (newRd sn) ↔
      (so.r_q = sn.r_q) ∧ ((so.r_mem so.r_q) = (sn.r_mem sn.r_q)) := by
  simp only [rel2, Relation.holds_cons, Relation.holds_nil, and_true, Atom.holds, Term.eval,
    oldRd, newRd, BitVec.setWidth_eq, neAtom, imp_false_bit]

def V : Nat → OS → NS → Prop
  | 0, so, sn => so.pc = 0 ∧ sn.pc = 0 ∧ (so.r_mem = sn.r_mem) ∧ rel0.holds (oldRd so) (newRd sn)
  | 1, so, sn => so.pc = 1 ∧ sn.pc = 1 ∧ (so.r_mem = sn.r_mem) ∧ rel1.holds (oldRd so) (newRd sn)
  | 2, so, sn => so.pc = 1 ∧ sn.pc = 2 ∧ (so.r_mem = sn.r_mem) ∧ rel2.holds (oldRd so) (newRd sn)
  | _, _, _ => False

def arcs : List Arc :=
  [⟨0, 1, true, true⟩, ⟨0, 2, true, true⟩]

def rankOld : Nat → Nat
  | _ => 0

def rankNew : Nat → Nat
  | _ => 0

theorem progress : progressOK arcs rankOld rankNew = true := by decide

theorem cover : ∀ i so sn, V i so sn → ∀ n o, (oldM).run n so = .done o →
    (∃ o', (newM).Returns sn o' ∧ o = o') ∨
    ∃ a ∈ arcs, a.src = i ∧ ArcLeg (oldM) (newM) V a so sn := by
  intro i so sn v n o hn
  obtain ⟨po, o_a, o_v, o_q, o_r, o_mem⟩ := so
  obtain ⟨pn, n_a, n_v, n_q, n_p, n_c, n_r, n_mem⟩ := sn
  match i, v with
  | 0, ⟨hpo, hpn, hf0, hr⟩ =>
    simp only at hpo hpn hf0
    subst hpo hpn
    rw [rel0_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1, h2, h3⟩ := hr
    subst o_mem
    subst o_a
    subst o_v
    subst o_q
    by_cases c0 : (((wr n_mem n_a n_v) n_q) = (n_mem n_q))
    · exact .inr ⟨⟨0, 1, true, true⟩, by decide, rfl, ⟨1, n_a, n_v, n_q, o_r, (wr n_mem n_a n_v)⟩,
          ⟨1, n_a, n_v, n_q, (n_mem n_q), ((wr n_mem n_a n_v) n_q), n_r, (wr n_mem n_a n_v)⟩,
          ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, rfl, (rel1_iff _ _).mpr (by gclose)⟩
    · exact .inr ⟨⟨0, 2, true, true⟩, by decide, rfl, ⟨1, n_a, n_v, n_q, o_r, (wr n_mem n_a n_v)⟩,
          ⟨2, n_a, n_v, n_q, (n_mem n_q), ((wr n_mem n_a n_v) n_q), n_r, (wr n_mem n_a n_v)⟩,
          ⟨1, by decide, by simp only [Machine.run, oldM, ↓reduceIte]⟩,
          ⟨1, by simp only [Machine.run, newM, c0, ↓reduceIte]⟩,
          rfl, rfl, rfl, (rel2_iff _ _).mpr ⟨by gclose, by gclose⟩⟩
  | 1, ⟨hpo, hpn, hf0, hr⟩ =>
    simp only at hpo hpn hf0
    subst hpo hpn
    rw [rel1_iff] at hr
    try simp only at hr
    have h0 := hr
    subst o_mem
    subst n_p
    have e : o = ((n_mem o_q), n_mem) := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨((n_mem o_q), n_mem), Returns.of_step (by simp only [newM]), e.trans (Prod.ext (by gclose) (by gclose))⟩
  | 2, ⟨hpo, hpn, hf0, hr⟩ =>
    simp only at hpo hpn hf0
    subst hpo hpn
    rw [rel2_iff] at hr
    try simp only at hr
    obtain ⟨h0, h1⟩ := hr
    subst o_mem
    subst o_q
    have e : o = ((n_mem n_q), n_mem) := Returns.unique ⟨n, hn⟩ (Returns.of_step (by simp only [oldM]))
    exact .inl ⟨((n_mem n_q), n_mem), Returns.of_step (by simp only [newM]), e.trans (Prod.ext (by gclose) (by gclose))⟩
  | _ + 3, v => exact v.elim

theorem refines : FunctionRefines (oldM) (newM) entryO entryN (fun _ => True) Eq :=
  functionRefines_of_cuts (fun z _ => ⟨0, rfl, rfl, rfl, (rel0_iff _ _).mpr ⟨by gclose, by gclose, by gclose, by gclose⟩⟩)
    (cutObligation_of_arcs progress cover)

end RD05_SlotHinted

end RegionDiscovery

#print axioms RegionDiscovery.RD01_LowBits.refines
#print axioms RegionDiscovery.RD02_CountMask.refines
#print axioms RegionDiscovery.RD02_CountMask.total
#print axioms RegionDiscovery.RD02_Counter.refines
#print axioms RegionDiscovery.RD02_Counter.total
#print axioms RegionDiscovery.RD03_Lanes.refines
#print axioms RegionDiscovery.RD04_Half.refines
#print axioms RegionDiscovery.RD04_Half.total
#print axioms RegionDiscovery.RD04_StopHit.refines
#print axioms RegionDiscovery.RD04_StopHit.total
#print axioms RegionDiscovery.RD05_SlotHinted.refines
