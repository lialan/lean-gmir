import GMIR

/-!
Contextual facts (A01): what a fact says, where it holds, and a complete program that needs one.
`tests/test_facts.py` makes Lean check this file.
-/

namespace RegionFacts
open GMIR RegionCore

/-! ## Definedness -/

def poisoned : Regs := fun _ _ => .poison

/-- `y = y &&& 255` in register 7: the high bits are zero. -/
def narrow : Inst := ⟨32, 7, .bin .and (.input 7) (.lit 255)⟩

/-- A fact about bits holds for poison. It does not prove that the value is defined. -/
theorem bits_do_not_define : ∃ s : Regs, FactsOn s [narrow] ∧ s 32 7 = .poison :=
  ⟨poisoned, fun f m => by simp only [List.mem_singleton] at m; subst m; rfl, rfl⟩

/-- The condition of an edge is defined, and its value is that of the edge. -/
theorem edge_defines {s : Regs} {c : Nat} {b : Bool} (h : (Inst.edge c b).On s) : s 1 c = .val (BitVec.ofBool b) :=
  Inst.edge_on.1 h

/-- The two edges of one branch exclude each other. -/
theorem edges_differ {s : Regs} {c : Nat} (h : (Inst.edge c true).On s) : ¬ (Inst.edge c false).On s := by
  intro g
  have := (Inst.edge_on.1 h).symm.trans (Inst.edge_on.1 g)
  revert this
  decide

/-! ## 27A03: `y = x OR 8` gives `y OR 8 = y`, and says nothing about `x` -/

def eight : Expr 32 := .lit 8
def producer : Inst := ⟨32, 7, .bin .or (.input 100) eight⟩
def again : Inst := ⟨32, 5, .bin .or (.input 7) eight⟩
def copy : Inst := ⟨32, 5, .input 7⟩

theorem or_twice (x m : BitVec 32) : x ||| m ||| m = x ||| m := by rw [BitVec.or_assoc, BitVec.or_self]

/-- Register 7 is the result of `producer`. The input of the statement is register 100. -/
def context : Context := ⟨[producer], [], [(32, 100)]⟩
def outs : List (Bool × Nat × Nat × Nat) := [(false, 32, 5, 5)]

theorem or_rule : (context.rule [again] [copy] [(32, 7, 7)] [] [] outs).Valid := by
  intro e _ _ o ho
  have ho : o = _ := List.mem_singleton.1 ho
  subst ho
  show Refines (Op.or.eval (Op.or.eval (e.read 32 0) (.val 8)) (.val 8)) (Op.or.eval (e.read 32 0) (.val 8))
  cases e.read 32 0 with
  | poison => trivial
  | val x => exact or_twice x 8

/-- Without the fact the same region is wrong: register 7 is then a free input. -/
theorem or_rule_needs_the_fact :
    ¬ ((⟨[], [], [(32, 7)]⟩ : Context).rule [again] [copy] [(32, 7, 7)] [] [] outs).Valid := by
  intro h
  have g := h (plainEnv fun _ _ => .val 0) (plainEnv_sound _) rfl _ (List.mem_singleton.2 rfl)
  exact absurd (show (0 : BitVec 32) ||| 8 = 0 from g) (by decide)

/-- The fact about `y` gives no fact about `x`: bit 3 of `x` can be zero. -/
theorem or_says_nothing_of_input : ∃ s : Regs, FactsOn s [producer] ∧ s 32 100 = .val 0 :=
  ⟨fun w i => if i = 7 then .val (BitVec.ofNat w 8) else .val 0,
   fun f m => by simp only [List.mem_singleton] at m; subst m; rfl, rfl⟩

def one (insts : List Inst) : Program := ⟨[⟨insts, .ret "ret" [(32, 5)]⟩], rfl⟩
/-- Registers 5 and 7 are the only ones that change. -/
def D : Rel := ⟨1 <<< 5, [], [], [], []⟩
def D' : Rel := ⟨1 <<< 5, [(32, 5, 5)], [], [], []⟩

/-- The producer is outside the changed region. -/
theorem or_removed : (one [producer, again]).Refines (one [producer, copy]) :=
  Program.refines_of_factBlocks (fun _ => []) (fun _ => D) rfl (by decide)
    (.cons (.mk (D' := D')
      (InstsSimOn.append (gs := [producer])
        (.step ((InstsSim.same (c := [producer]) (by decide)).under _) (.mk [.made 0] (by decide) rfl))
        (.step (.context (C := context) (qs := [0]) (is := []) (us := []) (ks := []) (outs := outs)
            rfl (.plain or_rule) rfl (by decide))
          (.mk [] (by decide) rfl)))
      trivial (by decide)) (.nil _))

/-! ## Scope -/

/-- After another value goes to register 7, the equation of `producer` can be false. The checker rejects it. -/
theorem fact_dies : Origin.ok [producer] [⟨32, 7, .lit 0⟩] none [] (.before 0) = false ∧
    ¬ FactFlow [producer] [⟨32, 7, .lit 0⟩] none [] [producer] := by
  refine ⟨by decide, fun h => ?_⟩
  have g := h (fun w i => if i = 7 then .val (BitVec.ofNat w 8) else .val 0) _
    (fun f m => by simp only [List.mem_singleton] at m; subst m; rfl) rfl (fun _ e => by cases e) producer (.head _)
  revert g
  show ¬ (Value.val 0 : Value 32) = .val ((0 : BitVec 32) ||| 8)
  decide

/-- A PHI that writes the condition ends the fact of the edge. -/
theorem phi_ends_edge : Origin.ok [] [] (some (.edge 3 true)) [⟨1, 3, .input 4⟩] .edge = false := by decide

/-! ## Branch conditions on numbers -/

/-- 27A06 and 27A10: the true edge of `x <u y` gives the bound and the definedness of both operands. -/
theorem ult_edge {w : Nat} {a b : Value w} (h : compareVal .ult a b = .val 1) :
    ∃ x y, a = .val x ∧ b = .val y ∧ x.toNat < y.toNat := by
  cases a with
  | poison => cases b <;> simp [compareVal] at h
  | val x =>
    cases b with
    | poison => simp [compareVal] at h
    | val y =>
      refine ⟨x, y, rfl, rfl, ?_⟩
      have h : BitVec.ofBool (x.ult y) = 1#1 := by simpa [compareVal] using h
      exact (FactFolds.ult_iff x y).1 ((ofBool_iff _).1 h)

/-- 27A04: one bit string, and two answers. -/
theorem signedness : (0x80 : BitVec 8).ult 128 = false ∧ (0x80 : BitVec 8).slt 0 = true := by decide

/-- 27A05: every value of the two ranges. The first sum stays in [4, 9]. The second one takes 255 and 0. -/
theorem sum_250 : ∀ x : BitVec 8, (250 : BitVec 8).ule x = true → (4 : BitVec 8).ule (x + 10) = true ∧ (x + 10).ule 9 = true := by
  decide +kernel
theorem sum_245 : (245 : BitVec 8) + 10 = 255 ∧ (246 : BitVec 8) + 10 = 0 := by decide

/-- 27A06: below 255 the increment does not wrap. At 255 it does. -/
theorem increment_fits (x : BitVec 8) (h : x.toNat < 255) : (x + 1).toNat = x.toNat + 1 := by
  simp only [BitVec.toNat_add]
  have : (1 : BitVec 8).toNat = 1 := rfl
  omega
theorem increment_wraps : ((255 : BitVec 8) + 1).toNat = 0 := by decide

/-- 27A09: zero passes the test for a power of two or zero. Three does not, and its mask is wrong at five. -/
theorem power_or_zero : (0 : BitVec 32) &&& (0 - 1) = 0 ∧ (3 : BitVec 32) &&& (3 - 1) ≠ 0 := by decide
theorem three_is_no_mask : (5 : BitVec 32) % 3 ≠ 5 &&& (3 - 1) := by decide

end RegionFacts

#print axioms RegionFacts.bits_do_not_define
#print axioms RegionFacts.edges_differ
#print axioms RegionFacts.or_rule
#print axioms RegionFacts.or_rule_needs_the_fact
#print axioms RegionFacts.or_says_nothing_of_input
#print axioms RegionFacts.or_removed
#print axioms RegionFacts.fact_dies
#print axioms RegionFacts.phi_ends_edge
#print axioms RegionFacts.ult_edge
#print axioms RegionFacts.sum_250
#print axioms RegionFacts.increment_fits
#print axioms RegionFacts.power_or_zero
#print axioms GMIR.FactsOn.append
#print axioms GMIR.FactsOn.subset
#print axioms GMIR.FactFlow.mk
#print axioms GMIR.FactFlow.derive
#print axioms GMIR.Jump.Carries.next
#print axioms GMIR.InstsSimUnder.context
#print axioms GMIR.Program.refines_of_factBlocks
#print axioms GMIR.FactFolds.umod_power
#print axioms GMIR.FactFolds.and_low
