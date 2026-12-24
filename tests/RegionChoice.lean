import GMIR.ChoiceRegion
import GMIR.Freeze

/-!
Nondeterministic values (Phase 2.6, C01): universal proofs at 32 bits.

Each positive item holds for every input, poison included, and for every new
choice. tests/test_region_choice.py gives the refutations: it makes one Lean
theorem `¬ old.Refines new` for each wrong pair in tests/choice_cases.py.
-/

namespace RegionChoiceTest
open GMIR RegionCore

/-! ## Local claims -/

/-- One freeze with two reads. -/
def sharedOld : List ChoiceInst :=
  [.freeze 32 3 0, .det ⟨32, 4, .bin .xor (.input 3) (.input 3)⟩]
def zeroNew : List ChoiceInst := [.det ⟨32, 4, .lit 0⟩]

/-- C03: both reads give the same value, so the XOR is zero. -/
theorem shared_valid : ChoiceValid sharedOld zeroNew [] [(32, 4, 4)] := by
  refine ChoiceValid.of_coins fun so sn _ _ _ ns => ⟨[], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o ho
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (bxor (GMIR.freeze (so 32 0) (BitVec.ofNat 32 0))
    (GMIR.freeze (so 32 0) (BitVec.ofNat 32 0))) (.val 0#32)
  cases so 32 0 <;> simp [GMIR.freeze, bxor, strict, GMIR.Refines]

def twoFreezes : List ChoiceInst := [.freeze 32 1 0, .freeze 32 2 0]
def oneFreeze : List ChoiceInst := [.freeze 32 1 0, .det ⟨32, 2, .input 1⟩]

/-- C15: two independent choices can take one common value. The claim has both
    outputs, and one choice of the old side serves them together. -/
theorem merge_valid :
    ChoiceValid twoFreezes oneFreeze [(32, 0, 0)] [(32, 1, 1), (32, 2, 2)] := by
  refine ChoiceValid.of_coins fun so sn hin _ _ ns => ?_
  have h : GMIR.Refines (so 32 0) (sn 32 0) := hin (32, 0, 0) (List.mem_singleton.2 rfl)
  obtain ⟨m, r⟩ := freeze_match h (ns.headD 0)
  refine ⟨[m, m], ?_⟩
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o ho
  rcases List.mem_cons.1 ho with rfl | ho
  · exact r
  · obtain rfl := List.mem_singleton.1 ho
    exact r

/-! ## The local freeze model (`GMIR/Freeze.lean`, `integration/frozen.py`) -/

/-- One freeze of a definition: the local readings without a live-in are the
    values that the runs give. -/
theorem local_freeze (s : Regs) (w : Nat) (env : Nat → Value w) (v : Value w) :
    (∃ t, Runs [.pick w 0, .freeze w 1 0] s (some t) ∧ t w 1 = v) ↔
      ∃ c : Nat → BitVec w, Freeze.observe env c ⟨none, 0⟩ = v := by
  constructor
  · rintro ⟨t, h, rfl⟩
    cases h with
    | cons e h =>
      simp only [ChoiceInst.run, Option.some.injEq] at e
      subst e
      cases h with
      | cons e h =>
        simp only [ChoiceInst.run, Option.some.injEq] at e
        subst e
        cases h
        rename_i n m
        exact ⟨fun _ => BitVec.ofNat w n, by simp [Freeze.observe, GMIR.freeze, Regs.set]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨_, .cons (n := (c 0).toNat) rfl (.cons (n := 0) rfl (.nil _)), ?_⟩
    simp [Freeze.observe, GMIR.freeze, Regs.set]

/-- A freeze of a live-in is the same function in both models. -/
theorem local_input (s : Regs) (w i n : Nat) (t : Regs)
    (h : (ChoiceInst.freeze w 1 i).run s n = some t) :
    t w 1 = Freeze.observe (s w) (fun _ => BitVec.ofNat w n) ⟨some i, 0⟩ := by
  simp only [ChoiceInst.run, Option.some.injEq] at h
  subst h
  simp [Freeze.observe, Regs.set]

/-- Two freezes of one definition read one value in `ChoiceProgram`. -/
theorem shared_definition (s t : Regs) (w : Nat)
    (h : Runs [.pick w 0, .freeze w 1 0, .freeze w 2 0] s (some t)) : t w 1 = t w 2 := by
  cases h with
  | cons e h =>
    simp only [ChoiceInst.run, Option.some.injEq] at e
    subst e
    cases h with
    | cons e h =>
      simp only [ChoiceInst.run, Option.some.injEq] at e
      subst e
      cases h with
      | cons e h =>
        simp only [ChoiceInst.run, Option.some.injEq] at e
        subst e
        cases h
        simp [GMIR.freeze, Regs.set]

/-- Two local readings without a live-in can differ, so they do not model a
    shared definition. -/
theorem local_splits : ∃ c : Nat → BitVec 32, ∀ env,
    Freeze.observe env c ⟨none, 0⟩ ≠ Freeze.observe env c ⟨none, 1⟩ :=
  ⟨fun i => if i = 0 then 0 else 1, fun env => by simp [Freeze.observe, GMIR.freeze]⟩

def keepNarrow : List ChoiceInst := [.det ⟨16, 2, .input 0⟩]
def extendTruncate : List ChoiceInst :=
  [.anyext 16 32 1 0, .det ⟨16, 2, .resize false (.input 1 : Expr 32)⟩]

theorem truncate_anyext {v w : Nat} (le : v ≤ w) (x : BitVec v) (c : BitVec w) :
    (x.setWidth w ||| (c &&& ~~~((BitVec.allOnes v).setWidth w))).setWidth v = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i < w := Nat.lt_of_lt_of_le hi le
  simp [hi, h]

/-- C08: the unspecified high bits do not reach the output. -/
theorem truncated_valid :
    ChoiceValid keepNarrow extendTruncate [(16, 0, 0)] [(16, 2, 2)] := by
  refine ChoiceValid.of_coins fun so sn hin _ _ ns => ⟨[], ?_⟩
  have h : GMIR.Refines (so 16 0) (sn 16 0) := hin (16, 0, 0) (List.mem_singleton.2 rfl)
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o ho
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (so 16 0)
    (resizeVal false (GMIR.anyext (sn 16 0) (BitVec.ofNat 32 (ns.headD 0))) : Value 16)
  rcases refines_iff.1 h with p | p
  · rw [p]; exact True.intro
  · rw [p]
    cases sn 16 0 with
    | poison => exact True.intro
    | val x =>
      have e := truncate_anyext (v := 16) (w := 32) (by decide) x (BitVec.ofNat 32 (ns.headD 0))
      simp only [GMIR.anyext, resizeVal, GMIR.Refines, Bool.false_eq_true, ite_false]
      exact e.symm

/-- Two uses of one `IMPLICIT_DEF` register: each use has its own choice. -/
def eachUse : List ChoiceInst := [.pick 32 4, .pick 32 5]
/-- One value for the definition, as for `G_IMPLICIT_DEF`. -/
def oneValue : List ChoiceInst := [.pick 32 4, .det ⟨32, 5, .input 4⟩]

/-- C15: one common value for all uses is one of the permitted results. The
    other direction is false: `c15_def_to_use` in tests/choice_cases.py. -/
theorem each_use_valid : ChoiceValid eachUse oneValue [] [(32, 4, 4), (32, 5, 5)] := by
  refine ChoiceValid.of_coins fun so sn _ _ _ ns => ⟨[ns.headD 0, ns.headD 0], ?_⟩
  have r : GMIR.Refines (Value.val (BitVec.ofNat 32 (ns.headD 0)))
    (Value.val (BitVec.ofNat 32 (ns.headD 0))) := GMIR.Refines.refl _
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o ho
  rcases List.mem_cons.1 ho with rfl | ho
  · exact r
  · obtain rfl := List.mem_singleton.1 ho
    exact r

/-- The mask is a constant of the context: register 9 holds 65535 on both sides. -/
def maskZext : List ChoiceInst :=
  [.det ⟨32, 1, .resize false (.input 0 : Expr 16)⟩, .det ⟨32, 2, .bin .and (.input 1) (.input 9)⟩]
def maskAnyext : List ChoiceInst :=
  [.anyext 16 32 1 0, .det ⟨32, 2, .bin .and (.input 1) (.input 9)⟩]
def maskFact : List (Nat × Nat × Nat) := [(32, 9, 65535)]

theorem hidden {w : Nat} (x c m : BitVec w) : (x ||| (c &&& ~~~m)) &&& m = x &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases c.getLsbD i <;> cases m.getLsbD i <;> rfl

/-- C11: the mask hides the high bits, for each choice of the new side. -/
theorem masked_valid : ChoiceValid maskZext maskAnyext [(16, 0, 0)] [(32, 2, 2)] maskFact maskFact := by
  refine ChoiceValid.of_coins fun so sn hin ho hn ns => ⟨[], ?_⟩
  have h : GMIR.Refines (so 16 0) (sn 16 0) := hin (16, 0, 0) (List.mem_singleton.2 rfl)
  have mo : so 32 9 = .val 65535#32 := ho 32 9 65535 (List.mem_singleton.2 rfl)
  have mn : sn 32 9 = .val 65535#32 := hn 32 9 65535 (List.mem_singleton.2 rfl)
  show ∃ tn, _ ∧ _
  refine ⟨_, rfl, ?_⟩
  intro o m
  obtain rfl := List.mem_singleton.1 m
  show GMIR.Refines (band (resizeVal false (so 16 0)) (so 32 9))
    (band (GMIR.anyext (sn 16 0) (BitVec.ofNat 32 (ns.headD 0))) (sn 32 9))
  rw [mo, mn]
  rcases refines_iff.1 h with p | p
  · rw [p]; exact True.intro
  · rw [p]
    cases sn 16 0 with
    | poison => exact True.intro
    | val x =>
      have mask : 65535#32 = (BitVec.allOnes 16).setWidth 32 := by decide
      simp only [GMIR.anyext, resizeVal, band, strict, GMIR.Refines, Bool.false_eq_true, ite_false, mask]
      exact (hidden _ _ _).symm

/-- The source choice of a fixed region: the unspecified bits copy the sign bit. -/
def anyextAdd : List ChoiceInst :=
  [.pick 32 5, .anyext 16 32 1 0, .det ⟨32, 2, .bin .add (.input 1) (.input 5)⟩]
def sextOnly : List Inst := [⟨32, 2, .resize true (.input 0 : Expr 16)⟩]
def sextAdd : List Inst :=
  [⟨32, 5, .lit 0#32⟩, ⟨32, 1, .resize true (.input 0 : Expr 16)⟩, ⟨32, 2, .bin .add (.input 1) (.input 5)⟩]

/-- An ordinary local certificate, without a choice. -/
theorem sext_local : (regionRule sextAdd sextOnly [(16, 0, 0)] [] [] [(32, 2, 2)]).Valid := by
  intro e _ _ o ho
  obtain rfl := List.mem_singleton.1 ho
  show GMIR.Refines (add (resizeVal true (e.read 16 0)) (.val 0#32)) (resizeVal true (e.read 16 0))
  cases e.read 16 0 <;> simp [resizeVal, add, strict, GMIR.Refines]

/-- C09 and C13: an undefined value becomes 0 and an `anyext` becomes a sign
    extension, with a local certificate that has no choice. -/
theorem fixed_sim : ChoicesSim {} anyextAdd (sextOnly.map ChoiceInst.det) { kill := killSet [1, 5] } :=
  .fixed (fs := [.lit 0, .extend true, .keep]) (A' := sextAdd) rfl (.region sext_local (by decide))

/-- A freeze has no fixed value: its operand can be poison. -/
example : fixAll [.freeze 32 1 0] [.keep] = none ∧ fixAll [.freeze 32 1 0] [.lit 0] = none := ⟨rfl, rfl⟩

/-! ## Whole programs -/

def ret (w r : Nat) : Jump := .ret "ret" [(w, r)]
def none' : Nat → Rel := fun _ => {}

/-- One block with the claimed register relation at its end. -/
theorem oneBlock {A B : List ChoiceInst} {D : Rel} {j : Jump}
    {ha : closedTerms ([(⟨A, j⟩ : ChoiceBlock)].map ChoiceBlock.term) = true}
    {hb : closedTerms ([(⟨B, j⟩ : ChoiceBlock)].map ChoiceBlock.term) = true}
    (sim : ChoicesSim {} A B D) (term : termOK none' D j j = true) :
    (⟨[⟨A, j⟩], ha⟩ : ChoiceProgram).Refines ⟨[⟨B, j⟩], hb⟩ :=
  ChoiceProgram.refines_of_blocks none' (by decide) (.cons (.mk sim term) (.nil _))

def freezeOld : ChoiceProgram := ⟨[⟨[.freeze 32 1 0], ret 32 1⟩], by decide⟩
def pickOld : ChoiceProgram := ⟨[⟨[.pick 32 1], ret 32 1⟩], by decide⟩
def anyextOld : ChoiceProgram := ⟨[⟨[.anyext 16 32 1 0], ret 32 1⟩], by decide⟩
def zextNew : ChoiceProgram :=
  ⟨[⟨[.det ⟨32, 1, .resize false (.input 0 : Expr 16)⟩], ret 32 1⟩], by decide⟩

/-- C02: a freeze refines itself, also for a poison operand. -/
theorem freeze_refines : freezeOld.Refines freezeOld :=
  oneBlock (.freeze (D' := {}) (by decide) (by decide)) (by decide)

/-- C14: an undefined value of the source permits a freeze. -/
theorem undefined_to_freeze : pickOld.Refines freezeOld :=
  oneBlock (.pickFreeze (D' := {}) (by decide)) (by decide)

/-- C09: a zero extension is one of the permitted results. -/
theorem anyext_to_zext : anyextOld.Refines zextNew :=
  oneBlock (.anyextZext (D' := {}) (by decide) (by decide)) (by decide)

/-- A use of a register that has a value on some paths only. Register 2 is the flag. -/
def useOld : ChoiceProgram := ⟨[⟨[.use 32 1 0 2], ret 32 1⟩], by decide⟩

theorem use_refines : useOld.Refines useOld :=
  oneBlock (.use (D' := {}) (by decide) (by decide) (by decide)) (by decide)

/-! ## A loop

Registers: 0 input, 1 counter, 2 sum, 3 and 5 frozen values, 4 the changed
value, 6 and 9 the next sum, 7 the next counter, 8 the exit condition. Both
choice sites run again in each iteration. -/

def rest : List Inst :=
  [⟨32, 6, .bin .xor (.input 2) (.input 5)⟩, ⟨32, 9, .bin .xor (.input 6) (.input 4)⟩,
   ⟨32, 7, .bin .sub (.input 1) (.lit 1)⟩, ⟨1, 8, .cmp .eq (.input 7 : Expr 32) (.lit 0)⟩]
def bodyOld : List ChoiceInst := sharedOld ++ ([.freeze 32 5 0] ++ rest.map ChoiceInst.det)
def bodyNew : List ChoiceInst := zeroNew ++ ([.freeze 32 5 0] ++ rest.map ChoiceInst.det)
def enter : Jump := .br 1 [⟨32, 1, .input 10⟩, ⟨32, 2, .lit 0⟩]
def latch : Jump := .brcond 8 2 [] 1 [⟨32, 1, .input 7⟩, ⟨32, 2, .input 9⟩]

/-- The inputs are physical locations. -/
def start : List Inst :=
  [⟨32, 0, .input firstLocation⟩, ⟨32, 10, .input (firstLocation + 1)⟩]

def loopOld : ChoiceProgram := ⟨[⟨start.map ChoiceInst.det, enter⟩, ⟨bodyOld, latch⟩, ⟨[], ret 32 9⟩], by decide⟩
def loopNew : ChoiceProgram := ⟨[⟨start.map ChoiceInst.det, enter⟩, ⟨bodyNew, latch⟩, ⟨[], ret 32 9⟩], by decide⟩

/-- Register 3 exists on the old side only. -/
def K : Rel := { kill := killSet [3] }
def Γ : Nat → Rel := fun i => if i = 0 then {} else K

theorem body_sim : ChoicesSim K bodyOld bodyNew K :=
  .append (D₁ := K) (.region shared_valid (by decide))
    (.append (D₁ := K) (.freeze (by decide) (by decide)) (.det (.same (by decide))))

/-- C06: the function theorem for a loop with two choice sites. It covers each
    number of iterations and a loop that does not end. -/
theorem loop_refines : loopOld.Refines loopNew :=
  ChoiceProgram.refines_of_blocks Γ (by decide)
    (.cons (.mk (.det (.same (D := {}) (by decide))) (by decide)) (.cons (.mk body_sim (by decide))
      (.cons (.mk (.nil _) (by decide)) (.nil _))))

/-- The same loop with two uses of an `IMPLICIT_DEF` register in each iteration. -/
def usesOld : List ChoiceInst := eachUse ++ rest.map ChoiceInst.det
def usesNew : List ChoiceInst := oneValue ++ rest.map ChoiceInst.det
def loopUsesOld : ChoiceProgram := ⟨[⟨[], enter⟩, ⟨usesOld, latch⟩, ⟨[], ret 32 9⟩], by decide⟩
def loopUsesNew : ChoiceProgram := ⟨[⟨[], enter⟩, ⟨usesNew, latch⟩, ⟨[], ret 32 9⟩], by decide⟩

theorem uses_sim : ChoicesSim {} usesOld usesNew {} :=
  .append (D₁ := {}) (.region each_use_valid (by decide)) (.det (.same (by decide)))

/-- C06 and C15: the uses in each iteration are new dynamic uses. -/
theorem loop_uses_refines : loopUsesOld.Refines loopUsesNew :=
  ChoiceProgram.refines_of_blocks none' (by decide)
    (.cons (.mk (.nil _) (by decide)) (.cons (.mk uses_sim (by decide))
      (.cons (.mk (.nil _) (by decide)) (.nil _))))

/-! ## The numbers and the block order of the claim -/

/-- Registers 4 and 11 change places. The table is its own inverse. -/
def swap : Shifts :=
  .node 5 (.node 4 (.leaf 0 0) (.leaf 4 11)) (.node 11 (.leaf 5 5) (.node 12 (.leaf 11 4) (.leaf 12 12)))

/-- The new side of the loop in another form: the exit block is before the loop,
    and the changed value has the number 11. -/
def loopMoved : ChoiceProgram := (loopNew.relabel [0, 2, 1] [0, 2, 1]).rename (tableMap 16 swap)

theorem loop_moved : loopOld.Refines loopMoved :=
  (loop_refines.relabel (by decide +kernel)).rename (x := ⟨16, 0, .node 8 (.leaf (33, 0)) (.node 9 (.leaf (2, 0))
    (.node 11 (.leaf (33, 0)) (.leaf (0, 0)))), .node 1 (.leaf ⟨0, 0, 0, 0, 0⟩) (.node 2 (.leaf ⟨0, 0, 0, 0, 0x407⟩)
      (.leaf ⟨0, 0, 0, 0, 0x7ff⟩))⟩) (by decide +kernel) (by decide +kernel) rfl

/-- A program that reads an unwritten register does not pass the test. -/
example : freezeOld.readsOK ⟨16, 0, .leaf (33, 0), .leaf ⟨0, 0, 0, 0, 0⟩⟩ = false := by decide +kernel

/-! ## Refutation at real widths

The source has 256 results: only the high bits of an `anyext` are free. -/

def sharedHigh : ChoiceProgram := ⟨[⟨[.anyext 8 16 1 0], .ret "ret" [(16, 1), (16, 1)]⟩], by decide⟩
def splitHigh : ChoiceProgram :=
  ⟨[⟨[.anyext 8 16 1 0, .anyext 8 16 2 0], .ret "ret" [(16, 1), (16, 2)]⟩], by decide⟩

/-- C12: two extensions can have different high bits. No choice of the one
    extension gives two different values. -/
theorem split_high : ¬ sharedHigh.Refines splitHigh :=
  ChoiceProgram.not_refines_of_refutes (z := entryRegs [(8, 0, 5)]) (fuel := 1) (coins := [[0, 256]])
    (by decide +kernel)

def zextOld : ChoiceProgram :=
  ⟨[⟨[.det ⟨32, 1, .resize false (.input 0 : Expr 16)⟩], ret 32 1⟩], by decide⟩

/-- C10 at 32 bits. -/
theorem zext_to_anyext : ¬ zextOld.Refines anyextOld :=
  ChoiceProgram.not_refines_of_refutes (z := entryRegs [(16, 0, 5)]) (fuel := 1) (coins := [[65536]])
    (by decide +kernel)

/-! ## Audit -/

#print axioms loop_moved
#print axioms masked_valid
#print axioms sext_local
#print axioms fixed_sim
#print axioms ChoicesSim.fixed
#print axioms split_high
#print axioms zext_to_anyext
#print axioms ChoiceProgram.Refines.relabel
#print axioms ChoiceProgram.Refines.rename
#print axioms ChoiceInst.run_mem

#print axioms runs_iff
#print axioms runs_det_iff
#print axioms Program.withChoices_refinesOn
#print axioms ChoicesSim.append
#print axioms ChoicesSim.det
#print axioms ChoicesSim.pick
#print axioms ChoicesSim.freeze
#print axioms ChoicesSim.pickFreeze
#print axioms ChoicesSim.anyext
#print axioms ChoicesSim.anyextZext
#print axioms ChoicesSim.oldOnly
#print axioms ChoicesSim.newOnly
#print axioms ChoicesSim.region
#print axioms ChoicesSim.planned
#print axioms plan_sound
#print axioms coined_runs
#print axioms ChoiceValid.of_coins
#print axioms ChoiceProgram.refines_of_blocks
#print axioms ChoiceProgram.Refines.trans
#print axioms ChoiceProgram.not_refines_of_allDone
#print axioms ChoiceProgram.not_refines_of_refutes
#print axioms shared_valid
#print axioms merge_valid
#print axioms truncated_valid
#print axioms freeze_refines
#print axioms undefined_to_freeze
#print axioms anyext_to_zext
#print axioms loop_refines
#print axioms ChoicesSim.use
#print axioms each_use_valid
#print axioms use_refines
#print axioms loop_uses_refines
#print axioms local_freeze
#print axioms local_input
#print axioms shared_definition
#print axioms local_splits

end RegionChoiceTest
