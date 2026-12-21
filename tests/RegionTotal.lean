import GMIR
import GMIR.Total

/-!
The optional conclusion `total_on_admissible_inputs` (plan
`02-region-simulation.md`, sections 3.2 and 6.2; rows S04 and S22).

* A. The real `count_mask` pair as GMIR programs, and `old.Refines new` from
  `Program.refines_of_blocks` with three proved local rules.
* B. `Program.Total old new Defined`, where `Defined z` is `defined(n)` for the
  input location `$sgpr0`. The main proof instantiates the Bool certificate
  `Program.countdownOK` (decided by the kernel). A second proof instantiates
  the semantic countdown rule with block lemmas. Concrete runs for n = 0 and 3.
* C. S22 regressions: a diverging pair, identical terminating programs, and a
  poison input.
-/

namespace RegionTotalTest
open GMIR RegionCore RegionCore.Machine

def r (n : Nat) : Expr 32 := .input n
def k (n : Nat) : Expr 32 := .lit (BitVec.ofNat 32 n)
def i32 (d : Nat) (e : Expr 32) : Inst := ⟨32, d, e⟩

/-! ## A. The `count_mask` pair

Old (as in `tests/RegionMutableSlots.lean`): block 0 is the preheader, block 1
the header with PHIs `k` (r5) and `a` (r7), block 2 the body, block 3 the exit.
`$sgpr0` is register (32, 1000). New: the masks are merged, the accumulation
adds no zero, and the counter decrements by `G_ADD k, 0xffffffff`. -/

def cHead : List Inst := [⟨1, 9, .cmp .eq (r 5) (r 1)⟩]
def cExit : List Inst := [i32 1000 (r 7)]
def r1o : List Inst := [i32 10 (.bin .and (r 5) (r 3)), i32 11 (.bin .and (r 10) (r 4))]
def r1n : List Inst := [i32 11 (.bin .and (r 5) (r 4))]
def c12 : List Inst := [i32 12 (.bin .add (r 7) (r 11))]
def r2o : List Inst := [i32 8 (.bin .add (r 12) (r 1))]
def r3o : List Inst := [i32 6 (.bin .sub (r 5) (r 2))]
def r3n : List Inst := [i32 13 (k 0xffffffff), i32 6 (.bin .add (r 5) (r 13))]
def ret : Jump := .ret "S_ENDPGM:0" [(32, 1000)]

def old : Program := ⟨[
  ⟨[i32 0 (r 1000), i32 1 (k 0), i32 2 (k 1), i32 3 (k 255), i32 4 (k 15)],
    .br 1 [i32 5 (r 0), i32 7 (r 1)]⟩,
  ⟨cHead, .brcond 9 3 [] 2 []⟩,
  ⟨r1o ++ c12 ++ r2o ++ r3o, .br 1 [i32 5 (r 6), i32 7 (r 8)]⟩,
  ⟨cExit, ret⟩], by decide⟩

def new : Program := ⟨[
  ⟨[i32 0 (r 1000), i32 1 (k 0), i32 4 (k 15)], .br 1 [i32 5 (r 0), i32 7 (r 1)]⟩,
  ⟨cHead, .brcond 9 3 [] 2 []⟩,
  ⟨r1n ++ c12 ++ [] ++ r3n, .br 1 [i32 5 (r 6), i32 7 (r 12)]⟩,
  ⟨cExit, ret⟩], by decide⟩

/-- `(k & 255) & 15 → k & 15`. -/
def rule1 := regionRule r1o r1n [(32, 5, 5)] [(32, 3, 255), (32, 4, 15)] [(32, 4, 15)] [(32, 11, 11)]
/-- `t + 0 → t`. -/
def rule2 := regionRule r2o [] [(32, 12, 12)] [(32, 1, 0)] [] [(32, 8, 12)]
/-- `k - 1 → k + 0xffffffff`. -/
def rule3 := regionRule r3o r3n [(32, 5, 5)] [(32, 2, 1)] [] [(32, 6, 6)]

theorem sym1o : symExec r1o (initSym [(32, 5)] [(32, 3, 255), (32, 4, 15)]) 32 11 =
    .bin .and (.bin .and (.input 0) (k 255)) (k 15) := rfl
theorem sym1n : symExec r1n (initSym [(32, 5)] [(32, 4, 15)]) 32 11 =
    .bin .and (.input 0) (k 15) := rfl
theorem sym2o : symExec r2o (initSym [(32, 12)] [(32, 1, 0)]) 32 8 =
    .bin .add (.input 0) (k 0) := rfl
theorem sym2n : symExec [] (initSym [(32, 12)] []) 32 12 = .input 0 := rfl
theorem sym3o : symExec r3o (initSym [(32, 5)] [(32, 2, 1)]) 32 6 =
    .bin .sub (.input 0) (k 1) := rfl
theorem sym3n : symExec r3n (initSym [(32, 5)] []) 32 6 =
    .bin .add (.input 0) (k 0xffffffff) := rfl

theorem v1 : rule1.Valid := by
  intro e _ _ o ho
  simp only [rule1, regionRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  simp only [sym1o, sym1n, Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v =>
    simp only [band, strict, Refines, BitVec.and_assoc]
    congr 1

theorem v2 : rule2.Valid := by
  intro e _ _ o ho
  simp only [rule2, regionRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  simp only [sym2o, sym2n, Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v => simp [GMIR.add, strict, Refines]

theorem v3 : rule3.Valid := by
  intro e _ _ o ho
  simp only [rule3, regionRule, List.map_cons, List.map_nil, List.mem_singleton] at ho
  subst ho
  simp only [sym3o, sym3n, Expr.eval, k, Op.eval]
  cases e.read 32 0 with
  | poison => trivial
  | val v =>
    simp only [GMIR.sub, GMIR.add, strict, Refines, BitVec.sub_eq_add_neg]
    congr 1

def c1 : List (Nat × Nat × Nat) := [(32, 1, 0), (32, 2, 1), (32, 3, 255), (32, 4, 15)]
def c1n : List (Nat × Nat × Nat) := [(32, 1, 0), (32, 4, 15)]
/-- The header relation: equal names, except the registers of one side only. -/
def H : Rel := { kill := killSet [2, 3, 10, 11, 8, 6, 13], oldConst := c1, newConst := c1n }
def D1 : Rel := { H with pairs := [(32, 11, 11)] }
def D2 : Rel := { H with pairs := [(32, 8, 12), (32, 11, 11)] }
def D3 : Rel := { H with pairs := [(32, 6, 6), (32, 8, 12), (32, 11, 11)] }
def Γ : Nat → Rel := fun pc => if pc = 0 then {} else H

def E1 : Rel := { oldConst := [(32, 1, 0)], newConst := [(32, 1, 0)] }
def E2 : Rel := { kill := killSet [2], oldConst := [(32, 1, 0), (32, 2, 1)], newConst := [(32, 1, 0)] }
def E3 : Rel := { kill := killSet [2, 3], oldConst := [(32, 1, 0), (32, 2, 1), (32, 3, 255)], newConst := [(32, 1, 0)] }
def E4 : Rel := { kill := killSet [2, 3], oldConst := c1, newConst := c1n }

theorem b0 : BlockSim Γ (Γ 0) old.blocks[0] new.blocks[0] :=
  .mk (D' := E4)
    (((InstsSim.step (D' := {}) (by decide)).append <|
      (InstsSim.step (D' := E1) (by decide)).append <|
      (InstsSim.oldOnly (D' := E2) (by decide)).append <|
      (InstsSim.oldOnly (D' := E3) (by decide)).append <|
      (InstsSim.step (D' := E4) (by decide)))) (by decide)

theorem b1 : BlockSim Γ (Γ 1) old.blocks[1] new.blocks[1] := .mk (.same (by decide)) (by decide)
theorem b2 : BlockSim Γ (Γ 2) old.blocks[2] new.blocks[2] :=
  .mk (((InstsSim.region (D' := D1) v1 (by decide)).append
        (InstsSim.same (by decide))).append
        (InstsSim.region (D' := D2) v2 (by decide)) |>.append
        (InstsSim.region (D' := D3) v3 (by decide))) (by decide)
theorem b3 : BlockSim Γ (Γ 3) old.blocks[3] new.blocks[3] := .mk (.same (by decide)) (by decide)

/-- The default conclusion, for every input (poison included). -/
theorem count_mask_refines : old.Refines new :=
  Program.refines_of_blocks Γ (by decide) (.cons b0 (.cons b1 (.cons b2 (.cons b3 (.nil _)))))

/-! ## B. `total_on_admissible_inputs` with `defined(n)` -/

/-- `defined(n)`: the input location `$sgpr0` holds a defined value. -/
def Defined (z : Regs) : Prop := ∃ n, z 32 1000 = .val n

theorem defined_nonempty : ∃ z, Defined z := ⟨fun _ _ => .val 0, 0, rfl⟩

/-- The termination certificate of the old side. Stage 2 is the preheader,
    stage 1 the loop with counter `k` (r5), stage 0 the exit. The header needs
    `k` defined and the constants; the body knows `k ≠ 0` from the branch. -/
def T : Nat → TermFacts
  | 0 => { defs := [(32, 1000)], stage := 2 }
  | 1 => { defs := [(32, 5)], consts := c1, stage := 1, pos := 1, ctr := some (32, 5) }
  | 2 => { consts := c1, nz := [(32, 5)], stage := 1, pos := 0, ctr := some (32, 5) }
  | _ => {}

theorem old_countdownOK : old.countdownOK T = true := by decide +kernel

theorem defined_entry (z : Regs) (h : Defined z) : (T 0).Holds z := by
  obtain ⟨n, hn⟩ := h
  refine ⟨?_, by simp [T], by simp [T]⟩
  intro w i m
  simp only [T, List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl⟩ := m
  exact ⟨n, hn⟩

/-- S04: the old program returns on every defined input. -/
theorem old_returns : ∀ z, Defined z → ∃ o, old.machine.Returns (Program.init z) o :=
  Program.returns_of_countdownOK old_countdownOK defined_entry

/-- S04: `total_on_admissible_inputs` for `count_mask` with `admissible = defined(n)`. -/
theorem count_mask_total : old.Total new Defined :=
  Program.total_of_countdownOK defined_nonempty count_mask_refines old_countdownOK defined_entry

/-- The same rule accepts the counter as `G_ADD k, 0xffffffff`: the new side. -/
def Tn : Nat → TermFacts
  | 0 => { defs := [(32, 1000)], stage := 2 }
  | 1 => { defs := [(32, 5)], consts := c1n, stage := 1, pos := 1, ctr := some (32, 5) }
  | 2 => { consts := c1n, nz := [(32, 5)], stage := 1, pos := 0, ctr := some (32, 5) }
  | _ => {}

theorem new_countdownOK : new.countdownOK Tn = true := by decide +kernel

theorem new_returns : ∀ z, Defined z → ∃ o, new.machine.Returns (Program.init z) o :=
  Program.returns_of_countdownOK new_countdownOK (fun z h => defined_entry z h)

/-! ### Negative certificates: the kernel rejects a wrong rank or fact -/

/-- The body claims the counter is kept (`pos` must then decrease to the header). -/
theorem wrong_pos_rejected :
    old.countdownOK (fun i => if i = 1 then { T 1 with pos := 0 } else T i) = false := by
  decide +kernel

/-- The header does not claim `k` defined: the branch condition is not defined. -/
theorem no_defined_rejected :
    old.countdownOK (fun i => if i = 1 then { T 1 with defs := [] } else T i) = false := by
  decide +kernel

/-- Without the constant 1 the decrement is not recognized. -/
theorem no_const_rejected :
    old.countdownOK (fun i => if i = 2 then { T 2 with consts := [] } else T i) = false := by
  decide +kernel

/-! ### The same result from the semantic countdown rule -/

/-- The registers that the loop header needs, besides the counter. -/
def Hdr (s : Regs) (B : BitVec 32) : Prop :=
  s 32 1 = .val 0 ∧ s 32 2 = .val 1 ∧ s 32 3 = .val 255 ∧ s 32 4 = .val 15 ∧ s 32 7 = .val B

section Blocks
attribute [local simp] Program.step old Block.exec execInsts Inst.exec Expr.traps
  Expr.eval Regs.env i32 r k Jump.exec transfer Regs.set Hdr cHead cExit r1o c12 r2o r3o ret

theorem block0 (s : Regs) (n : BitVec 32) (h : s 32 1000 = .val n) :
    ∃ t, old.step ⟨0, s⟩ = .next ⟨1, t⟩ ∧ Hdr t 0 ∧ t 32 5 = .val n := by
  simp [h]

theorem block1 (s : Regs) (A B : BitVec 32) (h : Hdr s B) (h5 : s 32 5 = .val A) :
    ∃ t, old.step ⟨1, s⟩ = .next ⟨if A = 0 then 3 else 2, t⟩ ∧ Hdr t B ∧ t 32 5 = .val A := by
  simp only [Hdr] at h
  obtain ⟨h1, h2, h3, h4, h7⟩ := h
  by_cases hA : A = 0
  · simp [h1, h2, h3, h4, h5, h7, hA, compareVal]
  · have hb : (A == 0#32) = false := by simpa using hA
    have hA' : ¬A = 0#32 := hA
    simp [h1, h2, h3, h4, h5, h7, hA', hb, compareVal]

theorem block2 (s : Regs) (A B : BitVec 32) (h : Hdr s B) (h5 : s 32 5 = .val A) :
    ∃ t, old.step ⟨2, s⟩ = .next ⟨1, t⟩ ∧ Hdr t (B + (A &&& 15)) ∧ t 32 5 = .val (A - 1) := by
  simp only [Hdr] at h
  obtain ⟨h1, h2, h3, h4, h7⟩ := h
  simp [h1, h2, h3, h4, h5, h7, Op.eval, band, add, sub, strict]
  rw [BitVec.and_assoc]; rfl

theorem block3 (s : Regs) (B : BitVec 32) (h : s 32 7 = .val B) :
    old.step ⟨3, s⟩ = .done ⟨"S_ENDPGM:0", [⟨32, 1000, .val B⟩]⟩ := by
  simp [h]

end Blocks

/-- S04 again, through `Program.total_of_countdown`: one iteration per block
    lemma, the induction on `toNat k` is in the library. -/
theorem count_mask_total' : old.Total new Defined := by
  refine Program.total_of_countdown defined_nonempty count_mask_refines 1 32 5
    (fun s => ∃ B, Hdr s B) ?_ ?_ ?_
  · rintro z ⟨n, hn⟩
    obtain ⟨t, st, hdr, h5⟩ := block0 z n hn
    exact ⟨t, n, Reaches.step (M := old.machine) st, ⟨0, hdr⟩, h5⟩
  · rintro s A ⟨B, hdr⟩ h5 nz
    obtain ⟨t, st, hdr', h5'⟩ := block1 s A B hdr h5
    simp only [nz, ite_false] at st
    obtain ⟨u, su, hdr'', h5''⟩ := block2 t A B hdr' h5'
    exact ⟨u, (Reaches.step (M := old.machine) (s := ⟨1, s⟩) st).trans
      (Reaches.step (M := old.machine) (s := ⟨2, t⟩) su),
      ⟨_, hdr''⟩, h5''⟩
  · rintro s ⟨B, hdr⟩ h5
    obtain ⟨t, st, hdr', _⟩ := block1 s 0 B hdr h5
    simp only [ite_true] at st
    exact ⟨_, Returns.of_reaches (Reaches.step (M := old.machine) st)
      (Returns.of_step (M := old.machine) (block3 t B hdr'.2.2.2.2))⟩

/-! ### Concrete runs (zero iterations and three iterations) -/

/-- `$sgpr0 = n`, every other register poison. -/
def inp (n : Nat) : Regs := fun w i => if i = 1000 then .val (BitVec.ofNat w n) else .poison

def result (n : Nat) : Obs := ⟨"S_ENDPGM:0", [⟨32, 1000, .val (BitVec.ofNat 32 n)⟩]⟩

theorem old_run_0 : old.machine.run 3 (Program.init (inp 0)) = .done (result 0) := rfl
theorem new_run_0 : new.machine.run 3 (Program.init (inp 0)) = .done (result 0) := rfl
/-- n = 3: a = (3 & 15) + (2 & 15) + (1 & 15) = 6, after 9 blocks. -/
theorem old_run_3 : old.machine.run 9 (Program.init (inp 3)) = .done (result 6) := rfl
theorem new_run_3 : new.machine.run 9 (Program.init (inp 3)) = .done (result 6) := rfl
/-- Eight blocks are not enough for n = 3: the run has not finished. -/
theorem old_run_3_short : ∃ c, old.machine.run 8 (Program.init (inp 3)) = .next c := ⟨_, rfl⟩

/-! ## C. S22 regressions -/

/-! ### 1. A pair that diverges: `Refines` holds because both sides diverge, `Total` is false -/

def allPoison : Regs := fun _ _ => .poison

/-- One block that branches to itself. -/
def spin : Program := ⟨[⟨[], .br 0 []⟩], by decide⟩

theorem spin_refines : spin.Refines spin :=
  Program.refines_of_blocks (fun _ => {}) (by decide)
    (.cons (.mk (.same (by decide)) (by decide)) (.nil _))

theorem spin_diverges (z : Regs) : spin.machine.Diverges (Program.init z) :=
  diverges_of_self_loop (M := spin.machine) rfl

theorem spin_not_total : ¬ spin.Total spin (fun _ => True) := by
  intro h
  obtain ⟨o, ret⟩ := h.1.2 (fun _ _ => .poison) trivial
  exact not_returns_of_diverges (spin_diverges _) ret

/-! A07 and A09 on GMIR programs. `give` returns register 0, `trapping` divides
by zero, and `spin` diverges. -/

def give : Program := ⟨[⟨[], .ret "ret" [(32, 0)]⟩], by decide⟩
def trapping : Program :=
  ⟨[⟨[⟨32, 1, .division false false false (.input 0) (.lit 0)⟩], .ret "ret" [(32, 0)]⟩], by decide⟩

theorem give_returns (z : Regs) :
    give.machine.Returns (Program.init z) ⟨"ret", [⟨32, 0, z 32 0⟩]⟩ := ⟨1, rfl⟩

theorem trapping_undefined (z : Regs) : trapping.machine.Undefined (Program.init z) := ⟨1, rfl⟩

/-- A target that newly diverges is refuted by a proof of divergence. -/
theorem give_not_spin : ¬ give.Refines spin :=
  not_behaviorRefines_of_return (z := allPoison) trivial (give_returns _) fun _ h _ =>
    not_returns_of_diverges (spin_diverges _) h

/-- A source that diverges does not allow a target that returns. The return
    clause alone accepted this pair. -/
theorem spin_not_give : ¬ spin.Refines give ∧
    FunctionRefines spin.machine give.machine Program.init Program.init (fun _ => True) ObsRefines :=
  ⟨not_behaviorRefines_of_divergence (z := allPoison) trivial (spin_diverges _) fun d =>
     not_returns_of_diverges d (give_returns _),
   fun _ _ _ h => absurd h (not_returns_of_diverges (spin_diverges _))⟩

/-- Source UB allows a target that returns. Target UB on a source return is
    refuted, also when the source returns poison: poison is not UB. -/
theorem trap_direction : trapping.Refines give ∧ ¬ give.Refines trapping :=
  ⟨Program.RefinesOn.of_returns
     (fun z _ _ h => absurd h (not_returns_of_undefined (trapping_undefined z)))
     (fun z _ d => by
       obtain ⟨n, hn⟩ := trapping_undefined z
       obtain ⟨t, ht⟩ := d n
       rw [hn] at ht
       cases ht),
   not_behaviorRefines_of_return (z := allPoison) trivial (give_returns _) fun _ h _ =>
     not_returns_of_undefined (trapping_undefined _) h⟩

/-! Invalid programs: no entry block, and a jump to a missing block from each
kind of branch. They are not source UB and not target UB, so they must not give
a proof or a refutation, on either side. -/

def noEntry : List Block := []
def badJump : List Block := [⟨[], .br 1 []⟩]
def badThen : List Block := [⟨[], .brcond 0 1 [] 0 []⟩]
def badElse : List Block := [⟨[], .brcond 0 0 [] 1 []⟩]
/-- The missing block is a target of a block that no execution reaches. -/
def badDead : List Block := [⟨[], .ret "ret" []⟩, ⟨[], .br 2 []⟩]

theorem invalid_blocks :
    ∀ bs ∈ [noEntry, badJump, badThen, badElse, badDead], closedBlocks bs = false := by decide

/-- No verdict exists for a pair that has an invalid side: not a proof, not a
    refutation, and not for the total conclusion. -/
theorem invalid_no_verdict : ∀ bs ∈ [noEntry, badJump, badThen, badElse, badDead],
    ¬ ∃ (p q : Program) (A : Regs → Prop), p.blocks = bs ∧
      (p.Refines q ∨ ¬ p.Refines q ∨ q.Refines p ∨ ¬ q.Refines p ∨
       p.Total q A ∨ ¬ p.Total q A ∨ q.Total p A ∨ ¬ q.Total p A) := by
  rintro bs hb ⟨p, _, _, rfl, _⟩
  have := invalid_blocks _ hb
  rw [p.closed] at this
  cases this

/-- The statements themselves are errors. The first line is the control: the
    same form with valid blocks is accepted. -/
example : True := by
  have _control : Program := ⟨[⟨[], .br 0 []⟩], by decide +kernel⟩
  fail_if_success have _p : Program := ⟨noEntry, by decide +kernel⟩
  fail_if_success have _p : Program := ⟨badJump, by decide +kernel⟩
  fail_if_success have _p : Program := ⟨badThen, by decide +kernel⟩
  fail_if_success have _p : Program := ⟨badElse, by decide +kernel⟩
  fail_if_success have _p : Program := ⟨badDead, by decide +kernel⟩
  have _control : Prop := (⟨[⟨[], .br 0 []⟩], by decide +kernel⟩ : Program).Refines give
  fail_if_success have _p : Prop := (⟨badJump, by decide +kernel⟩ : Program).Refines give
  fail_if_success have _p : Prop := ¬ give.Refines ⟨badJump, by decide +kernel⟩
  fail_if_success have _p : Prop := (⟨noEntry, by decide +kernel⟩ : Program).Refines give
  fail_if_success have _p : Prop := ¬ give.Refines ⟨noEntry, by decide +kernel⟩
  trivial

/-- The undefined behavior of a program has a cause in one of its blocks. -/
theorem trapping_cause : ∃ c b, trapping.machine.Reaches (Program.init allPoison) c ∧
    trapping.blocks[c.pc]? = some b ∧ (execInsts b.insts c.regs = none ∨
      ∃ s r t tp f fp, execInsts b.insts c.regs = some s ∧ b.term = .brcond r t tp f fp ∧
        s 1 r = .poison) :=
  Program.undefined_cause (trapping_undefined _)

/-- Reflexivity and transitivity on the real pair. -/
theorem count_mask_chain : old.Refines new := (Program.Refines.refl old).trans count_mask_refines

/-- The default conclusion does not give the optional one: the old-side
    termination hypothesis of `Program.total_of_refines` cannot be dropped. -/
theorem refines_not_total :
    ¬ ∀ (old new : Program) (adm : Regs → Prop), (∃ z, adm z) → old.Refines new →
      old.Total new adm :=
  fun h => spin_not_total (h spin spin _ ⟨fun _ _ => .poison, trivial⟩ spin_refines)

/-- No certificate accepts the diverging program (for entry facts that every
    input satisfies), by soundness. -/
theorem spin_no_certificate (C : Nat → TermFacts) (entry : ∀ z, (C 0).Holds z) :
    spin.countdownOK C = false := by
  cases h : spin.countdownOK C
  · rfl
  · exact absurd (Program.total_of_countdownOK ⟨fun _ _ => .poison, trivial⟩ spin_refines h
      (fun z _ => entry z)) spin_not_total

/-- A concrete certificate is rejected by the kernel: the self edge does not decrease. -/
theorem spin_rejected : spin.countdownOK (fun _ => { ctr := some (32, 0) }) = false := by
  decide +kernel

/-! ### 2. Identical terminating programs still need the old-side proof -/

theorem old_refines_old : old.Refines old :=
  Program.refines_of_blocks (fun _ => {}) (by decide)
    (.cons (.mk (.same (by decide)) (by decide)) (.cons (.mk (.same (by decide)) (by decide))
      (.cons (.mk (.same (by decide)) (by decide))
        (.cons (.mk (.same (by decide)) (by decide)) (.nil _)))))

/-- `Total` for identical programs uses the same termination certificate as
    `count_mask_total`. `spin` shows that `old_refines_old` alone is not enough. -/
theorem old_total_old : old.Total old Defined :=
  Program.total_of_countdownOK defined_nonempty old_refines_old old_countdownOK defined_entry

/-! ### 3. A poison input: narrowing `admissible` changes the statement -/

/-- The entry value is poison, so the branch at the header is undefined. -/
theorem old_run_poison : old.machine.run 2 (Program.init allPoison) = .undef := rfl

theorem old_undefined_poison : old.machine.Undefined (Program.init allPoison) := ⟨2, old_run_poison⟩

/-- With `admissible = all` the optional conclusion is false ... -/
theorem count_mask_not_total_all : ¬ old.Total new (fun _ => True) := by
  intro h
  obtain ⟨o, ret⟩ := h.1.2 allPoison trivial
  exact not_returns_of_undefined old_undefined_poison ret

/-- ... while the default conclusion holds for every input, poison included
    (vacuously on `allPoison`), and the optional one holds for `defined(n)`. -/
theorem narrowing_changes_statement :
    old.Refines new ∧ old.Total new Defined ∧ ¬ old.Total new (fun _ => True) :=
  ⟨count_mask_refines, count_mask_total, count_mask_not_total_all⟩

/-- `allPoison` is not admissible. -/
theorem allPoison_not_defined : ¬ Defined allPoison := fun ⟨_, h⟩ => by cases h

end RegionTotalTest

#print axioms GMIR.Program.total_of_refines
#print axioms GMIR.returns_of_countdown
#print axioms GMIR.Program.returns_of_countdown
#print axioms GMIR.Program.total_of_countdown
#print axioms GMIR.Program.returns_of_countdownOK
#print axioms GMIR.Program.total_of_countdownOK
#print axioms RegionTotalTest.count_mask_refines
#print axioms RegionTotalTest.count_mask_total
#print axioms RegionTotalTest.count_mask_total'
#print axioms RegionTotalTest.new_returns
#print axioms RegionTotalTest.spin_refines
#print axioms RegionTotalTest.spin_not_total
#print axioms RegionTotalTest.refines_not_total
#print axioms RegionTotalTest.spin_no_certificate
#print axioms RegionTotalTest.old_total_old
#print axioms RegionTotalTest.count_mask_not_total_all
#print axioms RegionTotalTest.narrowing_changes_statement

/-! A counterexample to the total conclusion needs an admissible entry state. -/
namespace RefuteTotal
open GMIR

/-- The entry values define each admissible register. -/
example : definedOnB [(32, 1), (32, 2)] [(32, 2, 7), (32, 1, 0)] = true := by decide

/-- A register of the admissible inputs has no entry value: the state is not known to be admissible,
    so `Program.not_total_of_refutes` cannot be used. -/
example : definedOnB [(32, 1), (32, 2)] [(32, 1, 0)] = false := by decide

/-- The same number with another width is another register. -/
example : definedOnB [(32, 1)] [(1, 1, 0)] = false := by decide

example : DefinedOn [(32, 1)] (entryRegs [(32, 1, 5)]) := DefinedOn.of_entryRegs (by decide)

/-! ### The endings of a refutation

`climb` adds 1 to register 2 in each pass of a loop without an exit. The first
branch can skip the loop. -/

def climb : Program :=
  ⟨[⟨[], .brcond 9 2 [] 1 []⟩,
    ⟨[⟨32, 2, .bin .add (.input 2) (.lit 1)⟩], .br 1 []⟩,
    ⟨[], .ret "ret" [(32, 2)]⟩], by decide⟩

/-- The first branch reads the defined value 0, so the run enters the loop. -/
def enter : List (Nat × Nat × Nat) := [(1, 9, 0), (32, 2, 0)]

def give : Program := ⟨[⟨[], .ret "ret" [(32, 2)]⟩], by decide⟩
def trapping : Program :=
  ⟨[⟨[⟨32, 3, .division false false false (.input 2) (.lit 0)⟩], .ret "ret" [(32, 2)]⟩], by decide⟩

/-- Register 2 takes a new value in each pass. No register controls the run, so it is a cycle. -/
theorem climbs : climb.machine.Diverges (Program.init (entryRegs enter)) :=
  Program.fate_sound (e := .cycle 1 1 []) (f := .diverges) rfl

/-- A target that diverges is refuted, and so is a source that diverges. -/
theorem new_divergence : ¬ give.Refines climb :=
  Program.not_refines_of_refutes (z := entryRegs enter) (eo := .stop 1) (en := .cycle 1 1 []) (by decide +kernel)
theorem lost_divergence : ¬ climb.Refines give :=
  Program.not_refines_of_refutes (z := entryRegs enter) (eo := .cycle 1 1 []) (en := .stop 1) (by decide +kernel)

/-- Two runs that diverge refute nothing. -/
example : climb.refutes climb (entryRegs enter) (.cycle 1 1 []) (.cycle 1 1 []) = false := by decide +kernel
/-- A run that uses all its steps has no ending. -/
example : give.refutes climb (entryRegs enter) (.stop 1) (.stop 50) = false := by decide +kernel
/-- The first block is not part of the cycle. -/
example : give.refutes climb (entryRegs enter) (.stop 1) (.cycle 0 1 []) = false := by decide +kernel
/-- A period of 0 shows nothing. -/
example : give.refutes climb (entryRegs enter) (.stop 1) (.cycle 1 0 []) = false := by decide +kernel
/-- If the evidence claims that register 2 is kept, its values must agree. They do not. -/
example : give.refutes climb (entryRegs enter) (.stop 1) (.cycle 1 1 [(32, 2)]) = false := by decide +kernel
/-- A branch on a register that the evidence does not name is rejected. -/
example : give.refutes ⟨[⟨[], .brcond 9 0 [] 0 []⟩], by decide⟩ (entryRegs enter) (.stop 1) (.cycle 0 1 []) = false ∧
    give.refutes ⟨[⟨[], .brcond 9 0 [] 0 []⟩], by decide⟩ (entryRegs enter) (.stop 1) (.cycle 0 1 [(1, 9)]) = true := by
  decide +kernel
/-- Source UB refutes nothing, whatever the target does. -/
example : trapping.refutes give (entryRegs enter) (.stop 1) (.stop 1) = false ∧
    trapping.refutes climb (entryRegs enter) (.stop 1) (.cycle 1 1 []) = false := by decide +kernel
/-- Target UB refutes, also if the source diverges. -/
example : give.refutes trapping (entryRegs enter) (.stop 1) (.stop 1) = true ∧
    climb.refutes trapping (entryRegs enter) (.cycle 1 1 []) (.stop 1) = true := by decide +kernel

end RefuteTotal

#print axioms GMIR.Program.not_total_of_refutes
#print axioms GMIR.Program.diverges_of_cycles
#print axioms GMIR.Program.fate_sound
#print axioms GMIR.Rule.valid_iff
#print axioms RefuteTotal.climbs
#print axioms RefuteTotal.new_divergence
#print axioms RefuteTotal.lost_divergence
#print axioms GMIR.DefinedOn.of_entryRegs
#print axioms RegionTotalTest.give_not_spin
#print axioms RegionTotalTest.spin_not_give
#print axioms RegionTotalTest.trap_direction
#print axioms RegionTotalTest.count_mask_chain
#print axioms RegionTotalTest.invalid_no_verdict
#print axioms RegionTotalTest.trapping_cause
#print axioms GMIR.Program.refines_of_blocks
#print axioms GMIR.Program.not_refines_of_refutes
#print axioms GMIR.Program.refinesOn_iff
#print axioms GMIR.Program.total_iff
#print axioms GMIR.Program.Refines.trans
#print axioms GMIR.Program.reaches_block
#print axioms GMIR.Program.undefined_cause
