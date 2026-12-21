import GMIR

/-!
Phase 2 composition tests (plan `02-region-simulation.md`, sections 3.1, 4.1, 5;
acceptance rows S01, S03, S24).

Each positive item is a kernel-checked theorem built from the lemmas of
`GMIR/Simulation.lean`. Each negative item shows that a Bool side condition is
`false` (so the lemma cannot be applied) or refutes the claim by a concrete run.
-/

namespace RegionCompositionTest
open GMIR RegionCore

/-! Helpers -/

def r (n : Nat) : Expr 32 := .input n
def k (n : Nat) : Expr 32 := .lit (BitVec.ofNat 32 n)
def i32 (d : Nat) (e : Expr 32) : Inst := ⟨32, d, e⟩

/-- An input register file: location 100 holds `a`, 101 holds `b`, 102 holds `c`.
    `none` is poison. Every other register is poison. -/
def inputs (a b c : Option Nat) : Regs := fun w i =>
  let get := fun (x : Option Nat) => match x with
    | some n => Value.val (BitVec.ofNat w n)
    | none => Value.poison
  if i = 100 then get a else if i = 101 then get b else if i = 102 then get c else .poison

/-- A concrete return of the old program and a concrete return of the new
    program with observations that do not refine refute `Program.Refines`. -/
theorem not_refines_of_runs {old new : Program} {z : Regs} {n m : Nat} {o o' : Obs}
    (ho : old.machine.run n (Program.init z) = .done o)
    (hn : new.machine.run m (Program.init z) = .done o')
    (bad : ¬ ObsRefines o o') : ¬ old.Refines new := by
  intro h
  obtain ⟨o'', hr, rel⟩ := h.returns z trivial o ⟨n, ho⟩
  have := Machine.Returns.unique hr ⟨m, hn⟩
  subst this
  exact bad rel

/-- The old program returns and the new program is undefined on one input. -/
theorem not_refines_of_undef {old new : Program} {z : Regs} {n m : Nat} {o : Obs}
    (ho : old.machine.run n (Program.init z) = .done o)
    (hn : new.machine.run m (Program.init z) = .undef) : ¬ old.Refines new := by
  intro h
  obtain ⟨o', hr, _⟩ := h.returns z trivial o ⟨n, ho⟩
  exact Machine.not_returns_of_undefined ⟨m, hn⟩ hr

/-- One observed 32-bit value. -/
def obs1 (loc : Nat) (v : Value 32) : Obs := ⟨"ret", [⟨32, loc, v⟩]⟩

theorem not_obs1 {loc : Nat} {a b : BitVec 32} (h : a ≠ b) :
    ¬ ObsRefines (obs1 loc (.val a)) (obs1 loc (.val b)) := by
  simp [ObsRefines, obs1, SeenAll, SeenRefines, Refines, h]

/-! ## A. Plan section 5: the complete straight-line chain -/

namespace Straight

/-- Common prefix P: `x := in0 + in1` (r1) and the live value `y := in0 & in1` (r2). -/
def P : List Inst := [i32 1 (.bin .add (r 100) (r 101)), i32 2 (.bin .and (r 100) (r 101))]
/-- Old fragment F(x) = ((x & 255) & 15) + 0, result in r5. -/
def F : List Inst := [i32 3 (.bin .and (r 1) (k 255)), i32 4 (.bin .and (r 3) (k 15)),
  i32 5 (.bin .add (r 4) (k 0))]
/-- New fragment G(x) = x & 15, result in r5. -/
def G : List Inst := [i32 5 (.bin .and (r 1) (k 15))]
/-- Common suffix C: an XOR of the fragment result and y, then a return. -/
def C : List Inst := [i32 6 (.bin .xor (r 5) (r 2))]
def ret : Jump := .ret "ret" [(32, 6)]

def old : Program := ⟨[⟨P ++ F ++ C, ret⟩], by decide⟩
def new : Program := ⟨[⟨P ++ G ++ C, ret⟩], by decide⟩

/-- The fragment rule. Input 0 is x (r1 on both sides). -/
def rule : Rule := regionRule F G [(32, 1, 1)] [] [] [(32, 5, 5)]

theorem symF : symExec F (initSym [(32, 1)] []) 32 5 =
    .bin .add (.bin .and (.bin .and (.input 0) (k 255)) (k 15)) (k 0) := rfl
theorem symG : symExec G (initSym [(32, 1)] []) 32 5 = .bin .and (.input 0) (k 15) := rfl

/-- The local certificate, proved for every value of x, poison included. -/
theorem rule_valid : rule.Valid := by
  intro e _ _ o ho
  simp only [rule, regionRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  simp only [symF, symG]
  simp only [Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v =>
    simp only [band, GMIR.add, strict, Refines]
    simp only [BitVec.add_zero, BitVec.and_assoc]
    congr 1

/-- The relation after the fragment: r3 and r4 exist on the old side only. -/
def D1 : Rel := { kill := killSet [3, 4] }
def Γ : Nat → Rel := fun _ => {}

theorem prefix_sim : InstsSim {} P P {} := .same (by decide)
theorem region_sim : InstsSim {} F G D1 := .region rule_valid (by decide)
theorem suffix_sim : InstsSim D1 C C D1 := .same (by decide)

theorem block_sim : BlockSim Γ {} ⟨P ++ F ++ C, ret⟩ ⟨P ++ G ++ C, ret⟩ :=
  .mk ((prefix_sim.append region_sim).append suffix_sim) (by decide)

/-- S01: the function-level refinement of the straight-line chain. -/
theorem refines : old.Refines new :=
  Program.refines_of_blocks Γ (by decide) (.cons block_sim (.nil _))

/-! Negative (i): the first suffix XOR of the new side reads literal 0 instead of y. -/

def C0 : List Inst := [i32 6 (.bin .xor (r 5) (k 0))]
def newBadXor : Program := ⟨[⟨P ++ G ++ C0, ret⟩], by decide⟩

/-- The suffix is no longer a shared chunk: as a two-sided region, its rule is
    not valid (the local certificate of F/G is kept but does not help). -/
def suffixRule : Rule := regionRule C C0 [(32, 5, 5), (32, 2, 2)] [] [] [(32, 6, 6)]

theorem suffixRule_invalid : ¬ suffixRule.Valid := by
  intro h
  let e : Env := ⟨fun w i => if i = 1 then .val (BitVec.ofNat w 1) else .val 0, fun _ _ => ⟨0, 0⟩⟩
  have h1 := h e (by intro w i; simp [e, Facts.Contains]; split <;> simp) rfl _ (List.mem_singleton.2 rfl)
  have h2 : Refines (Value.val (1 : BitVec 32)) (Value.val 0) := h1
  simp [Refines] at h2

/-- The region lemma accepts the frame of this suffix, so only the invalid rule
    blocks the proof. -/
theorem suffixRegion_frameOK : regionOK D1 C C0 [(32, 5, 5), (32, 2, 2)] [] [] [(32, 6, 6)] D1 = true := by
  decide

/-- Concrete refutation at in0 = 3, in1 = 1: x = 4, y = 1, old 4 ^ 1 = 5, new 4 ^ 0 = 4. -/
theorem badXor_old_run : old.machine.run 1 (Program.init (inputs (some 3) (some 1) none)) =
    .done (obs1 6 (.val 5)) := rfl
theorem badXor_new_run : newBadXor.machine.run 1 (Program.init (inputs (some 3) (some 1) none)) =
    .done (obs1 6 (.val 4)) := rfl
theorem badXor_refuted : ¬ old.Refines newBadXor :=
  not_refines_of_runs badXor_old_run badXor_new_run (not_obs1 (by decide))

/-! Negative (ii): the target mask is 14. Entry (1, 0) observes 1 against 0. -/

def G14 : List Inst := [i32 5 (.bin .and (r 1) (k 14))]
def new14 : Program := ⟨[⟨P ++ G14 ++ C, ret⟩], by decide⟩

theorem mask14_old_run : old.machine.run 1 (Program.init (inputs (some 1) (some 0) none)) =
    .done (obs1 6 (.val 1)) := rfl
theorem mask14_new_run : new14.machine.run 1 (Program.init (inputs (some 1) (some 0) none)) =
    .done (obs1 6 (.val 0)) := rfl
theorem mask14_refuted : ¬ old.Refines new14 :=
  not_refines_of_runs mask14_old_run mask14_new_run (not_obs1 (by decide))

/-- The mask-14 rule is not valid: x = 1 gives 1 against 0. -/
theorem rule14_invalid : ¬ (regionRule F G14 [(32, 1, 1)] [] [] [(32, 5, 5)]).Valid := by
  intro h
  let e : Env := ⟨fun w _ => .val (BitVec.ofNat w 1), fun _ _ => ⟨0, 0⟩⟩
  have h1 := h e (by intro w i; simp [e, Facts.Contains]) rfl _ (List.mem_singleton.2 rfl)
  have h2 : Refines (Value.val (1 : BitVec 32)) (Value.val 0) := h1
  simp [Refines] at h2

end Straight

/-! ## B. Plan section 4.1: the diamond

Inputs: x = in0 (r100), y = in1 (r101), the branch condition is `c := in2 == 0`
(i1 register 1). Blocks: 0 entry, 1 T, 2 F, 3 join. The join PHI (r5) is the
parallel assignment on the two edges into block 3. -/

namespace Diamond

def entry : Block := ⟨[⟨1, 1, .cmp .eq (r 102) (k 0)⟩], .brcond 1 1 [] 2 []⟩
/-- Old T: `(x & 255) & 15`; new T: `x & 15`. Both feed the PHI from r4. -/
def tOld : List Inst := [i32 3 (.bin .and (r 100) (k 255)), i32 4 (.bin .and (r 3) (k 15))]
def tNew : List Inst := [i32 4 (.bin .and (r 100) (k 15))]
def toJoin : Jump := .br 3 [i32 5 (r 4)]
/-- F passes y to the PHI. -/
def fBlock : Block := ⟨[], .br 3 [i32 5 (r 101)]⟩
def join : Block := ⟨[], .ret "ret" [(32, 5)]⟩

def old : Program := ⟨[entry, ⟨tOld, toJoin⟩, fBlock, join], by decide⟩
def new : Program := ⟨[entry, ⟨tNew, toJoin⟩, fBlock, join], by decide⟩

def rule : Rule := regionRule tOld tNew [(32, 100, 100)] [] [] [(32, 4, 4)]

theorem symOld : symExec tOld (initSym [(32, 100)] []) 32 4 =
    .bin .and (.bin .and (.input 0) (k 255)) (k 15) := rfl
theorem symNew : symExec tNew (initSym [(32, 100)] []) 32 4 = .bin .and (.input 0) (k 15) := rfl

theorem rule_valid : rule.Valid := by
  intro e _ _ o ho
  simp only [rule, regionRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  simp only [symOld, symNew]
  simp only [Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v =>
    simp only [band, strict, Refines]
    simp only [BitVec.and_assoc]
    congr 1

/-- The relation at the join: r3 exists on the old side only. Each path
    establishes its own relation; both imply this one at the join. -/
def DJ : Rel := { kill := killSet [3] }
def Γ : Nat → Rel := fun pc => if pc = 3 then DJ else {}

theorem entry_sim : BlockSim Γ (Γ 0) entry entry := .mk (.same (by decide)) (by decide)
theorem t_sim : BlockSim Γ (Γ 1) ⟨tOld, toJoin⟩ ⟨tNew, toJoin⟩ :=
  .mk (InstsSim.region (D' := DJ) rule_valid (by decide)) (by decide)
theorem f_sim : BlockSim Γ (Γ 2) fBlock fBlock := .mk (.same (by decide)) (by decide)
theorem join_sim : BlockSim Γ (Γ 3) join join := .mk (.same (by decide)) (by decide)

/-- S01: the diamond refines, for every input (poison included). -/
theorem refines : old.Refines new :=
  Program.refines_of_blocks Γ (by decide)
    (.cons entry_sim (.cons t_sim (.cons f_sim (.cons join_sim (.nil _)))))

/-! Negative: the two PHI sources are swapped on the new side. -/

def newSwap : Program := ⟨[entry, ⟨tNew, .br 3 [i32 5 (r 101)]⟩, ⟨[], .br 3 [i32 5 (r 4)]⟩, join], by decide⟩

/-- The T edge of the swapped program pairs old r4 with new r101: `edgeOK` and `termOK` fail. -/
theorem swap_edge_rejected : edgeOK DJ [i32 5 (r 4)] [i32 5 (r 101)] (Γ 3) = false := by decide
theorem swap_term_rejected : termOK Γ DJ toJoin (.br 3 [i32 5 (r 101)]) = false := by decide
theorem swap_f_rejected : termOK Γ {} (.br 3 [i32 5 (r 101)]) (.br 3 [i32 5 (r 4)]) = false := by
  decide

/-- c = true, x = 1, y = 0: old observes 1, the swapped program observes 0. -/
theorem swap_old_run : old.machine.run 3 (Program.init (inputs (some 1) (some 0) (some 0))) =
    .done (obs1 5 (.val 1)) := rfl
theorem swap_new_run : newSwap.machine.run 3 (Program.init (inputs (some 1) (some 0) (some 0))) =
    .done (obs1 5 (.val 0)) := rfl
theorem swap_refuted : ¬ old.Refines newSwap :=
  not_refines_of_runs swap_old_run swap_new_run (not_obs1 (by decide))

/-- A poison branch condition: the old step is `undef`, so the default
    conclusion holds vacuously for this input. -/
theorem poison_cond_undef : old.machine.run 5 (Program.init (inputs (some 1) (some 0) none)) = .undef :=
  rfl

end Diamond

/-! ## C. S24: refinement tests (plan section 3.1) -/

namespace S24

/-! 1. Poison may be refined to a defined value, never the reverse. -/

theorem poison_to_val (x : BitVec 32) : Refines .poison (Value.val x) := trivial
theorem not_val_to_poison (x : BitVec 32) : ¬ Refines (Value.val x) .poison := id

/-- An environment with the trivial facts `zero = one = 0`. It is sound for any reads. -/
def plain (read : (w i : Nat) → Value w) : Env := ⟨read, fun _ _ => ⟨0, 0⟩⟩

theorem plain_sound (read : (w i : Nat) → Value w) : (plain read).Sound := by
  intro w i
  refine ⟨by simp [plain], ?_⟩
  cases (plain read).read w i <;> simp [plain]

def xorSelf (i : Nat) : Expr 32 := .bin .xor (.input i) (.input i)

/-- `x xor x → 0` is valid: a poison x gives poison on the source side. -/
def xorZero : Rule := ⟨[32], .always, [⟨32, xorSelf 0, k 0⟩]⟩
theorem xorZero_valid : xorZero.Valid := by
  intro e _ _ o ho
  simp only [xorZero, List.mem_singleton] at ho
  subst ho
  simp only [xorSelf, Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v => simp [bxor, strict, Refines]

/-- `0 → x xor x` is not valid: x = poison. -/
def zeroXor : Rule := ⟨[32], .always, [⟨32, k 0, xorSelf 0⟩]⟩
theorem zeroXor_invalid : ¬ zeroXor.Valid := by
  intro h
  have h1 := h (plain fun _ _ => .poison) (plain_sound _) rfl _ (List.mem_singleton.2 rfl)
  exact h1

/-- `x xor x → y xor y` is not valid: x = 1, y = poison. Both sides refine to 0,
    but that does not make them related to each other. -/
def xorXY : Rule := ⟨[32, 32], .always, [⟨32, xorSelf 0, xorSelf 1⟩]⟩
theorem xorXY_invalid : ¬ xorXY.Valid := by
  intro h
  have h1 := h (plain fun w i => if i = 0 then .val (BitVec.ofNat w 1) else .poison) (plain_sound _)
    rfl _ (List.mem_singleton.2 rfl)
  exact h1

/-! 2. A KnownBits fact is not a definedness fact. -/

/-- Any consistent fact contains poison. -/
theorem facts_contain_poison {w : Nat} (f : Facts w) (h : f.zero &&& f.one = 0) :
    f.Contains .poison := ⟨h, trivial⟩

/-- A sound environment where the fact "all bits are one" holds for a poison
    register: the KnownBits guard is true, the `defined` guard is false. -/
def allOnesPoison : Env := ⟨fun _ _ => .poison, fun w _ => ⟨0, BitVec.allOnes w⟩⟩
theorem allOnesPoison_sound : allOnesPoison.Sound := fun _ _ => ⟨by simp [allOnesPoison], trivial⟩
theorem knownBits_holds : (Guard.ones 32 0).holds allOnesPoison = true := by decide
theorem defined_fails : (Guard.defined 32 0).holds allOnesPoison = false := by decide

/-- Negative: a rule that needs a defined input cannot use the fact as its
    guard. `0 → x & 0` under the KnownBits guard `ones` is not valid. -/
def andZeroRev : Rule := ⟨[32], .ones 32 0, [⟨32, k 0, .bin .and (.input 0) (k 0)⟩]⟩
theorem andZeroRev_invalid : ¬ andZeroRev.Valid := by
  intro h
  exact h allOnesPoison allOnesPoison_sound (by decide) _ (List.mem_singleton.2 rfl)
/-- With the `defined` guard the same rule is valid. -/
def andZeroRevDef : Rule := ⟨[32], .defined 32 0, [⟨32, k 0, .bin .and (.input 0) (k 0)⟩]⟩
theorem andZeroRevDef_valid : andZeroRevDef.Valid := by
  intro e _ g o ho
  simp only [andZeroRevDef, List.mem_singleton] at ho
  subst ho
  simp only [andZeroRevDef, Guard.holds] at g
  simp only [Expr.eval, k, Op.eval]
  cases hv : e.read 32 0 with
  | poison => simp [hv] at g
  | val v => simp [band, strict, Refines]

/-! 3. `G_SELECT` with a poison operand that is not selected. -/

theorem select_ignores_unselected (a : BitVec 32) :
    choose (.val 1) (Value.val a) .poison = .val a := rfl
theorem select_mono {x x' : Value 1} {y y' z z' : Value 32}
    (hx : Refines x x') (hy : Refines y y') (hz : Refines z z') :
    Refines (choose x y z) (choose x' y' z') := choose_mono hx hy hz
/-- Negative: a poison condition gives poison, whatever the operands. -/
theorem select_poison_cond (a b : Value 32) : choose .poison a b = .poison := rfl
/-- Negative: `x → select c x x` is not valid, because c can be poison. -/
def selIntro : Rule := ⟨[32, 1], .always, [⟨32, .input 0, .select (.input 1) (.input 0) (.input 0)⟩]⟩
theorem selIntro_invalid : ¬ selIntro.Valid := by
  intro h
  exact h (plain fun w i => if i = 0 then .val (BitVec.ofNat w 5) else .poison) (plain_sound _)
    rfl _ (List.mem_singleton.2 rfl)

/-! 4. The PHI value on the edge that is not taken may be poison. -/

/-- c = true, y = poison: the T edge is taken, both programs return 1. -/
theorem untaken_poison_old : Diamond.old.machine.run 3
    (Program.init (inputs (some 1) none (some 0))) = .done (obs1 5 (.val 1)) := rfl
theorem untaken_poison_new : Diamond.new.machine.run 3
    (Program.init (inputs (some 1) none (some 0))) = .done (obs1 5 (.val 1)) := rfl
/-- The relation check accepts the F edge with a poison source (r101 is related to itself). -/
theorem untaken_edge_ok : termOK Diamond.Γ {} Diamond.fBlock.term Diamond.fBlock.term = true := by
  decide
/-- Negative: the taken T edge reads an unrelated register (r3) on the new side. -/
theorem taken_edge_rejected :
    edgeOK Diamond.DJ [i32 5 (r 4)] [i32 5 (r 3)] (Diamond.Γ 3) = false := by decide

/-! 5. Branch conditions. -/

/-- Positive: a defined condition (c = false) takes the same branch on both sides. -/
theorem cond_false_old : Diamond.old.machine.run 3
    (Program.init (inputs (some 1) (some 7) (some 4))) = .done (obs1 5 (.val 7)) := rfl
theorem cond_false_new : Diamond.new.machine.run 3
    (Program.init (inputs (some 1) (some 7) (some 4))) = .done (obs1 5 (.val 7)) := rfl

/-- Negative: the new side branches on i1 register 1 without computing it, so
    it reads an input register that is poison where the old condition is defined. -/
def newNoCond : Program :=
  ⟨[⟨[], .brcond 1 1 [] 2 []⟩, ⟨Diamond.tNew, Diamond.toJoin⟩, Diamond.fBlock, Diamond.join], by decide⟩
theorem noCond_new_undef : newNoCond.machine.run 3
    (Program.init (inputs (some 1) (some 0) (some 0))) = .undef := rfl
theorem noCond_refuted : ¬ Diamond.old.Refines newNoCond :=
  not_refines_of_undef Diamond.swap_old_run noCond_new_undef
/-- The condition is an old-only instruction, so it must be killed ... -/
def DK : Rel := { kill := killSet [1] }
theorem noCond_oldOnly : oldOnlyOK {} ⟨1, 1, .cmp .eq (r 102) (k 0)⟩ DK = true := by decide
/-- ... and then `termOK` rejects the branch. -/
theorem noCond_term_rejected : termOK Diamond.Γ DK Diamond.entry.term (.brcond 1 1 [] 2 []) = false := by
  decide
/-- Without the kill, the frame check of the old-only step fails. -/
theorem noCond_frame_rejected : oldOnlyOK {} ⟨1, 1, .cmp .eq (r 102) (k 0)⟩ {} = false := by decide

/-! 6. A cross-region optimization that needs an extra guard: `G_UDIV` hoisted
    above the `y != 0` test (F6 trap hoisting). -/

namespace Hoist

def udiv : Inst := i32 5 (.division false false false (r 100) (r 101))
def cond : Inst := ⟨1, 1, .cmp .ne (r 101) (k 0)⟩
/-- Old: divide only when y != 0, else 0. -/
def old : Program := ⟨[⟨[cond], .brcond 1 1 [] 2 []⟩, ⟨[udiv], .br 3 [i32 6 (r 5)]⟩,
  ⟨[], .br 3 [i32 6 (k 0)]⟩, ⟨[], .ret "ret" [(32, 6)]⟩], by decide⟩
/-- New: the division runs in the entry block for every y. -/
def new : Program := ⟨[⟨[udiv, cond], .brcond 1 1 [] 2 []⟩, ⟨[], .br 3 [i32 6 (r 5)]⟩,
  ⟨[], .br 3 [i32 6 (k 0)]⟩, ⟨[], .ret "ret" [(32, 6)]⟩], by decide⟩

theorem old_run : old.machine.run 3 (Program.init (inputs (some 9) (some 0) none)) =
    .done (obs1 6 (.val 0)) := rfl
theorem new_run : new.machine.run 3 (Program.init (inputs (some 9) (some 0) none)) = .undef := rfl
theorem refuted : ¬ old.Refines new := not_refines_of_undef old_run new_run

/-- The new-only division is rejected because it can trap, for any target relation. -/
theorem udiv_newOnly_rejected (D D' : Rel) : newOnlyOK D udiv D' = false := by
  simp [newOnlyOK, udiv, i32, Expr.canTrap]

/-- Positive: the guarded division in place (same on both sides) is accepted. -/
theorem udiv_same_ok : sameOK {} udiv {} = true := by decide

end Hoist

/-! Monotonicity coverage: `Expr.monoOn` for one representative of each
    supported constructor family, and its rejection of the others. -/

def all : Nat → Nat → Bool := fun _ _ => true
def x8 : Expr 8 := .input 0
def c1 : Expr 1 := .input 0

example : (Expr.bin .and (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.bin .add (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.bin .umulh (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.bin .clmul (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.orc (r 0)).monoOn all = true := by decide
example : (Expr.division true false true (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.rotateBy true (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.shlSat true (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.cmp3 false (r 0) (r 1) : Expr 8).monoOn all = true := by decide
example : (Expr.shl (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.lshr (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.ashr (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.sextInReg 8 (r 0)).monoOn all = true := by decide
example : (Expr.resize true x8 : Expr 32).monoOn all = true := by decide
example : (Expr.cmp .ult (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.abs (r 0)).monoOn all = true := by decide
example : (Expr.select c1 (r 0) (r 1)).monoOn all = true := by decide
example : (Expr.truncSat .signed (r 0) : Expr 8).monoOn all = true := by decide
example : (Expr.bfx false (r 0) (4 : BitVec 5) (8 : BitVec 5)).monoOn all = true := by decide
example : (Expr.merge (.more x8 (.last x8)) : Expr 16).monoOn all = true := by decide
example : (Expr.count .population (r 0) : Expr 32).monoOn all = true := by decide
example : (Expr.reverse true (r 0)).monoOn all = true := by decide
example : (Expr.funnelShift true (r 0) (r 1) x8).monoOn all = true := by decide
/-- A flag of a shift. Poison when the condition fails; monotone as `select` is. -/
example : (Expr.requireBit c1 (r 0)).monoOn all = true := by decide

/-- A register outside the permitted set is rejected. -/
example : (Expr.bin .and (r 0) (r 1)).monoOn (fun _ i => i == 0) = false := by decide

example : (Expr.within (r 0) (r 1) (r 2) (r 3)).monoOn all = false := by decide
/-- M02: extraction, insertion and the parts of an unmerge are monotone (`Expr.eval_mono`). -/
example : (Expr.extract 8 (r 0) : Expr 8).monoOn all = true := by decide
example : (Expr.insert 8 (r 0) x8 : Expr 32).monoOn all = true := by decide
example : (Expr.part (r 0) 1 : Expr 16).monoOn all = true := by decide

/-- `within` is not monotone: with poison bounds two different addresses give
    0, and refining the bounds to defined values can give 1. -/
theorem within_poison_bounds : GMIR.within (Value.val (4 : BitVec 32)) (.val 8) .poison .poison = .val 0 :=
  rfl
theorem within_defined_bounds : GMIR.within (Value.val (4 : BitVec 32)) (.val 8) (.val 1) (.val 16) = .val 1 :=
  rfl
theorem within_not_mono : ¬ ∀ (a b lo hi a' b' lo' hi' : Value 32),
    Refines a a' → Refines b b' → Refines lo lo' → Refines hi hi' →
    Refines (GMIR.within a b lo hi) (GMIR.within a' b' lo' hi') := by
  intro h
  have := h (.val 4) (.val 8) .poison .poison (.val 4) (.val 8) (.val 1) (.val 16)
    (.refl _) (.refl _) trivial trivial
  rw [within_poison_bounds, within_defined_bounds] at this
  simp [Refines] at this

end S24

/-! ## D. S03: rejected variants of the straight-line pair -/

namespace S03
open Straight

/-! Multi-output region. The new fragment also computes r3 = x & 255, which the
    suffix reads. -/

def GM : List Inst := [i32 3 (.bin .and (r 1) (k 255)), i32 5 (.bin .and (r 1) (k 15))]
def CM : List Inst := [i32 6 (.bin .xor (r 5) (r 3))]

/-- Positive: with both outputs listed, the region frame and the suffix chunk pass. -/
theorem multi_both_ok : regionOK {} F GM [(32, 1, 1)] [] [] [(32, 3, 3), (32, 5, 5)]
    { kill := killSet [4] } = true := by decide
theorem multi_both_suffix_ok : chunkOK { kill := killSet [4] } CM = true := by decide

/-- Output r3 omitted: the frame check forces r3 into `kill` ... -/
theorem multi_omit_claim_rejected : regionOK {} F GM [(32, 1, 1)] [] [] [(32, 5, 5)]
    { kill := killSet [4] } = false := by decide
theorem multi_omit_kill_ok : regionOK {} F GM [(32, 1, 1)] [] [] [(32, 5, 5)]
    { kill := killSet [3, 4] } = true := by decide
/-- ... and then the suffix that reads r3 is rejected. -/
theorem multi_omit_suffix_rejected : chunkOK { kill := killSet [3, 4] } CM = false := by decide

/-! Swapped input identity: old x (r1) paired with new y (r2). -/

theorem swapped_input_rejected : regionOK {} F G [(32, 1, 2)] [] [] [(32, 5, 5)] D1 = false := by
  decide
/-- The rule with the correct input pairing is the one accepted in part A. -/
theorem correct_input_ok : regionOK {} F G [(32, 1, 1)] [] [] [(32, 5, 5)] D1 = true := by decide

/-! A live-through register (y = r2) clobbered on the new side only. -/

def clobber : Inst := i32 2 (k 0)
def D1k : Rel := { kill := killSet [3, 4, 2] }

/-- Keeping the claim on r2 is rejected by the frame check. -/
theorem clobber_keep_rejected : newOnlyOK D1 clobber D1 = false := by decide
/-- Killing r2 is accepted ... -/
theorem clobber_kill_ok : newOnlyOK D1 clobber D1k = true := by decide
/-- ... but then the suffix XOR, which reads r2, is rejected. -/
theorem clobber_suffix_rejected : chunkOK D1k C = false := by decide

/-! A wrong constant assumption: the region claims x = 7 on entry. -/

theorem const_old_rejected : regionOK {} F G [(32, 1, 1)] [(32, 1, 7)] [] [(32, 5, 5)] D1 = false := by
  decide
theorem const_new_rejected : regionOK {} F G [(32, 1, 1)] [] [(32, 1, 7)] [(32, 5, 5)] D1 = false := by
  decide
/-- The constant becomes usable only after an instruction establishes it. -/
theorem const_established_ok :
    sameOK {} (i32 1 (k 7)) { oldConst := [(32, 1, 7)], newConst := [(32, 1, 7)] } = true := by decide

/-! A missing CFG edge. -/

/-- The old program has an extra block; the block lists cannot be aligned. -/
def oldTwo : Program := ⟨[⟨[], .br 1 []⟩, ⟨P ++ F ++ C, ret⟩], by decide⟩
theorem missing_block (Γ : Nat → Rel) : ¬ BlocksSim Γ 0 oldTwo.blocks Straight.new.blocks := by
  intro h
  cases h with
  | cons _ t => cases t

/-- A conditional branch faced by an unconditional one is rejected by `termOK`. -/
theorem missing_edge_rejected :
    termOK Diamond.Γ {} (.brcond 1 1 [] 2 []) (.br 1 []) = false := by decide

end S03

end RegionCompositionTest

/-! Axioms of the main positive theorems. -/

#print axioms RegionCompositionTest.Straight.refines
#print axioms RegionCompositionTest.Straight.rule_valid
#print axioms RegionCompositionTest.Diamond.refines
#print axioms RegionCompositionTest.Diamond.rule_valid
#print axioms RegionCompositionTest.S24.xorZero_valid
#print axioms RegionCompositionTest.S24.within_not_mono
#print axioms RegionCompositionTest.S24.Hoist.refuted
#print axioms RegionCompositionTest.Straight.badXor_refuted
#print axioms RegionCompositionTest.Diamond.swap_refuted
