import GMIR.ChoiceReading
import GMIR.Interval

/-!
The range condition of a function claim (Phase 2.7, B2 and B3).

LLVM gives a bit field, a fixed-point product and a fixed-point quotient a result on a range of
operands only. The pin does not say what an execution outside the range does. A claim about such a
function is thus a claim about its executions in the range, and it must say why there are no other ones.

* `ChoiceProgram.InRange`: in each execution from each entry state, each such operation has operands in
  the range, or a poison operand. A saturating operation has no range. A zero divisor is undefined
  behavior that LLVM states, so it is not an operand outside the range.
* `Program.RefinesInRange` and `ChoiceProgram.RefinesInRange` are the claims of a proof: the contract in
  each reading of a poison operand (GMIR/Reading.lean, GMIR/ChoiceReading.lean), and `InRange` for BOTH sides.
* `Program.RefutedInRange` and `ChoiceProgram.RefutedInRange` are the claims of a refutation. They name the entry state of
  the counterexample, and with choices also the target execution: the contract for this state holds in no reading, and in
  the counterexample each such operation of BOTH sides has defined operands in the range. So no unspecified result
  takes part in it. Each claim denies the contract for all states (`Program.RefutedInRange.not_refines`).

`rangesOK` decides `InRange` with a certificate: for each block, bounds of registers and comparisons that
hold at its entry. The search proposes them. The kernel computes the bounds after each instruction, also
from the condition of a branch, and compares them with the certificate of the next block.
-/

namespace GMIR
open RegionCore

/-! ## The range of one operation -/

/-- Both rounding directions fit, so the result fits in each reading of the pin. -/
def FixOp.fitsBoth (op : FixOp) (w scale : Nat) (x y : Int) : Bool :=
  fitsIn w op.signed (op.rounded scale false x y) && fitsIn w op.signed (op.rounded scale true x y)

def FixOp.inRange {w : Nat} (op : FixOp) (scale : Nat) : Value w → Value w → Bool
  | .val a, .val b => op.sat || (op.div && readInt op.signed b == 0) ||
      op.fitsBoth w scale (readInt op.signed a) (readInt op.signed b)
  | _, _ => true

def fieldInRange {v : Nat} (w : Nat) : Value v → Value v → Bool
  | .val o, .val s => fieldRange w o.toNat s.toNat
  | _, _ => true

def Value.isVal {w : Nat} : Value w → Bool
  | .val _ => true
  | .poison => false

/-- A truth value in a wide register: 0 and 1 have a meaning. GenericOpcode.md says "zero or non-zero", and the boolean
    content of a target can define bit 0 only, so the pin does not decide another value. -/
def truthInRange {v : Nat} : Value v → Bool
  | .val x => decide (x.toNat ≤ 1)
  | .poison => true

/-- The operands are in the range that LLVM defines, or one of them is poison. Only the operation of the
    instruction itself is examined, which is the only place the renderer puts one. -/
def Expr.inRange (e : Env) : {w : Nat} → Expr w → Bool
  | w, .field _ _ _ o k => fieldInRange w (o.eval e) (k.eval e)
  | w, .bfx _ _ o k => fieldRange w o.toNat k.toNat
  | _, .fix op scale _ _ a b _ => op.inRange scale (a.eval e) (b.eval e)
  | _, .truth a => truthInRange (a.eval e)
  | _, .requireBit _ a => a.inRange e
  | _, _ => true

/-- The operands are defined and in the range. A saturating operation has a result for all operands. A poison truth value
    is a poison condition, which LLVM defines. -/
def Expr.decided (e : Env) : {w : Nat} → Expr w → Bool
  | w, .field _ _ _ o k => fieldRuns w (o.eval e) (k.eval e)
  | w, .bfx _ _ o k => fieldRange w o.toNat k.toNat
  | _, .fix op scale _ _ a b _ =>
    op.sat || ((a.eval e).isVal && (b.eval e).isVal && op.inRange scale (a.eval e) (b.eval e))
  | _, .truth a => truthInRange (a.eval e)
  | _, .requireBit _ a => a.decided e
  | _, _ => true

/-- The operation has a range. -/
def Expr.ranged : {w : Nat} → Expr w → Bool
  | _, .field .. | _, .bfx .. | _, .fix .. | _, .truth .. => true
  | _, .requireBit _ a => a.ranged
  | _, _ => false

theorem Expr.decided_of_unranged (e : Env) {w : Nat} (x : Expr w) : x.ranged = false → x.decided e = true := by
  induction x using Expr.flagInduction with
  | flag c a ih => simpa only [Expr.ranged, Expr.decided] using ih
  | other x no => cases x <;> simp [Expr.ranged, Expr.decided] <;> exact absurd rfl (no _ _)

def ChoiceInst.inRange (s : Regs) : ChoiceInst → Bool
  | .det i => i.e.inRange s.env
  | _ => true

def ChoiceInst.decided (s : Regs) : ChoiceInst → Bool
  | .det i => i.e.decided s.env
  | _ => true

def ChoiceInst.ranged : ChoiceInst → Bool
  | .det i => i.e.ranged
  | _ => false

/-! ## The claims -/

/-- `P` holds for each instruction in the state in which it runs, for all choices. -/
def EachRun (P : Regs → ChoiceInst → Bool) : List ChoiceInst → Regs → Prop
  | [], _ => True
  | i :: rest, s => P s i = true ∧ ∀ n t, i.run s n = some t → EachRun P rest t

def Jump.phis : Jump → List Inst
  | .br _ xs => xs
  | .brcond _ _ xs _ ys => xs ++ ys
  | .ret _ _ => []

/-- In each execution from `z`, `P` holds for each instruction that runs. -/
def ChoiceProgram.Always (p : ChoiceProgram) (P : Regs → ChoiceInst → Bool) (z : Regs) : Prop :=
  ∀ c, p.machine.Reaches (Program.init z) c → ∀ b, p.blocks[c.pc]? = some b → EachRun P b.insts c.regs

/-- No PHI computes an operation with a range. -/
def ChoiceProgram.plainEdges (p : ChoiceProgram) : Bool :=
  p.blocks.all fun b => b.term.phis.all fun i => !i.e.ranged

/-- The program executes no operation outside its range, from any entry state. -/
def ChoiceProgram.InRange (p : ChoiceProgram) : Prop :=
  p.plainEdges = true ∧ ∀ z, p.Always (fun s i => i.inRange s) z

/-- In each execution from `z`, each operation with a range has defined operands in it. -/
def ChoiceProgram.DecidedAt (p : ChoiceProgram) (z : Regs) : Prop :=
  p.plainEdges = true ∧ p.Always (fun s i => i.decided s) z

/-- The claim of a proof. -/
def ChoiceProgram.RefinesInRange (old new : ChoiceProgram) : Prop :=
  old.RefinesInEach new ∧ old.InRange ∧ new.InRange

def Program.RefinesInRange (old new : Program) : Prop :=
  old.RefinesInEach new ∧ old.withChoices.InRange ∧ new.withChoices.InRange

theorem Program.RefinesInRange.refines {old new : Program} (h : old.RefinesInRange new) : old.Refines new :=
  h.1.refines

theorem ChoiceProgram.RefinesInRange.refines {old new : ChoiceProgram} (h : old.RefinesInRange new) :
    old.Refines new := h.1.refines

/-- The claim of a refutation at the entry state `z`. -/
def Program.RefutedInRange (old new : Program) (z : Regs) : Prop :=
  ¬ old.RefinesInSomeAt new z ∧ old.withChoices.DecidedAt z ∧ new.withChoices.DecidedAt z

/-- The claim of a refutation of the total conclusion. `z` is an admissible input. -/
def Program.TotalRefutedInRange (old new : Program) (adm : Regs → Prop) (z : Regs) : Prop :=
  adm z ∧ ¬ old.TotalInSomeAt new z ∧ old.withChoices.DecidedAt z ∧ new.withChoices.DecidedAt z

/-- A counterexample at one entry state denies the contract in each reading. -/
theorem Program.RefutedInRange.not_refines {old new : Program} {z : Regs} (h : old.RefutedInRange new z) (r : Reading) :
    ¬ (old.read r).Refines (new.read r) := fun g => h.1 ⟨r, by
  intro x e
  cases e
  exact g _ trivial⟩

theorem Program.TotalRefutedInRange.not_total {old new : Program} {adm : Regs → Prop} {z : Regs}
    (h : old.TotalRefutedInRange new adm z) (r : Reading) : ¬ (old.read r).Total (new.read r) adm := fun g => h.2.1 ⟨r, by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨z, rfl⟩, ?_⟩
    intro x e
    cases e
    exact g.1.2 _ h.1
  · intro x e
    cases e
    exact g.2 _ h.1⟩

/-! ## Bounds and comparisons -/

inductive RangeFact where
  /-- The register has no integer outside the span. -/
  | span (w i : Nat) (p : ValueSpan)
  /-- If the condition `c` is defined, it is this comparison of two registers. -/
  | test (c : Nat) (p : Pred) (w a b : Nat)

def RangeFact.Holds (s : Regs) : RangeFact → Prop
  | .span w i p => p.Bounds (s w i)
  | .test c p w a b => ∀ x, s 1 c = .val x → compareVal p (s w a) (s w b) = .val x

def HoldRanges (F : List RangeFact) (s : Regs) : Prop := ∀ f ∈ F, f.Holds s

/-- The first span of a register, or the complete range. -/
def lookSpan : List RangeFact → (w i : Nat) → ValueSpan
  | [], w, _ => .full w
  | .span w' i' p :: F, w, i => if w' = w ∧ i' = i then p else lookSpan F w i
  | .test .. :: F, w, i => lookSpan F w i

theorem lookSpan_sound {F : List RangeFact} {s : Regs} (h : HoldRanges F s) (w i : Nat) : (lookSpan F w i).Bounds (s w i) := by
  induction F with
  | nil => exact fun a _ => ValueSpan.full_has a
  | cons f F ih =>
    have rest := ih fun g m => h g (.tail _ m)
    cases f with
    | span w' i' p =>
      simp only [lookSpan]
      split
      · rename_i e
        obtain ⟨rfl, rfl⟩ := e
        exact h _ (.head _)
      · exact rest
    | test => exact rest

/-- The fact reads none of the registers. -/
def RangeFact.free (ds : List (Nat × Nat)) : RangeFact → Bool
  | .span w i _ => !ds.contains (w, i)
  | .test c _ w a b => !ds.contains (1, c) && !ds.contains (w, a) && !ds.contains (w, b)

theorem RangeFact.free_holds {ds : List (Nat × Nat)} {s t : Regs} (same : ∀ w r, (w, r) ∉ ds → t w r = s w r)
    {f : RangeFact} (ok : f.free ds = true) (h : f.Holds s) : f.Holds t := by
  cases f with
  | span w i p =>
    simp only [RangeFact.free, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
    simp only [RangeFact.Holds] at h ⊢
    rw [same w i ok]; exact h
  | test c p w a b =>
    simp only [RangeFact.free, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
    simp only [RangeFact.Holds] at h ⊢
    rw [same 1 c ok.1.1, same w a ok.1.2, same w b ok.2]; exact h

/-- The comparison that an instruction writes to `d`. -/
def Expr.testOf (d : Nat) : {w : Nat} → Expr w → List RangeFact
  | _, @Expr.cmp n p (.input a) (.input b) => [.test d p n a b]
  | _, .requireBit _ a => a.testOf d
  | _, _ => []

theorem Expr.testOf_eval {d : Nat} {e : Env} {w : Nat} (x : Expr w) :
    ∀ f ∈ x.testOf d, ∃ p n a b, f = .test d p n a b ∧ (w = 1) ∧
      ∀ v : BitVec w, x.eval e = .val v → HEq (compareVal p (e.read n a) (e.read n b)) (Value.val v) := by
  induction x using Expr.flagInduction with
  | flag c a ih =>
    intro f m
    obtain ⟨p, n, x, y, e1, e2, h⟩ := ih f m
    refine ⟨p, n, x, y, e1, e2, fun v g => h v ?_⟩
    simp only [Expr.eval, GMIR.requireBit, choose] at g
    split at g
    · split at g
      · exact g
      · cases g
    · cases g
  | other x no =>
    intro f m
    cases x <;> try (simp only [Expr.testOf, List.not_mem_nil] at m)
    case requireBit c a => exact absurd rfl (no _ _)
    case cmp n p a b =>
      cases a <;> cases b <;> simp only [Expr.testOf, List.not_mem_nil, List.mem_singleton] at m
      subst m
      exact ⟨_, _, _, _, rfl, rfl, fun v g => by simp only [Expr.eval] at g; rw [g]⟩

/-! ## One instruction -/

/-- The facts after an instruction. Only the registers of `T` get new facts. -/
def ChoiceInst.after (T : List (Nat × Nat)) (F : List RangeFact) : ChoiceInst → List RangeFact
  | .det i => (if T.contains (i.w, i.dst) then
      .span i.w i.dst (i.e.span (lookSpan F)) :: (i.e.testOf i.dst).filter (fun
        | .test _ _ w a b => !(w == i.w && (a == i.dst || b == i.dst))
        | _ => false)
      else []) ++ F.filter (·.free [(i.w, i.dst)])
  | i => F.filter (·.free [i.def])

theorem ChoiceInst.after_sound {T : List (Nat × Nat)} {F : List RangeFact} {i : ChoiceInst} {s t : Regs} {n : Nat}
    (h : HoldRanges F s) (run : i.run s n = some t) : HoldRanges (i.after T F) t := by
  have keep : HoldRanges (F.filter (·.free [i.def])) t := by
    intro f m
    obtain ⟨m, ok⟩ := List.mem_filter.1 m
    exact RangeFact.free_holds (fun w r no => ChoiceInst.run_keep run (by simpa using no)) ok (h f m)
  cases i with
  | det i =>
    intro f m
    rcases List.mem_append.1 m with m | m
    · have run : i.exec s = some t := run
      have value : t = s.set i.w i.dst (i.e.eval s.env) := by
        simp only [Inst.exec] at run
        split at run
        · cases run
        · exact (Option.some.inj run).symm
      split at m
      · rcases List.mem_cons.1 m with rfl | m
        · simp only [RangeFact.Holds]
          rw [value, Regs.set_same]
          exact Expr.span_sound (e := s.env) (lookSpan_sound h) i.e
        · obtain ⟨m, ok⟩ := List.mem_filter.1 m
          obtain ⟨p, k, a, b, rfl, one, ev⟩ := Expr.testOf_eval (e := s.env) i.e f m
          obtain ⟨w, d, x⟩ := i
          dsimp only at one ev ok value
          subst one
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ok
          intro v g
          rw [value, Regs.set_same] at g
          rw [value, Regs.set_other _ _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; simp at ok),
            Regs.set_other _ _ _ _ _ _ (by rintro ⟨rfl, rfl⟩; simp at ok)]
          exact eq_of_heq (ev v g)
      · cases m
    · exact keep f m
  | _ => exact keep

/-! ## Operands in the range -/

/-- Each corner of the box fits, for both rounding directions. -/
def FixOp.corners (op : FixOp) (w scale : Nat) (xl xh yl yh : Int) : Bool :=
  op.fitsBoth w scale xl yl && op.fitsBoth w scale xl yh && op.fitsBoth w scale xh yl && op.fitsBoth w scale xh yh

def ValueSpan.low (p : ValueSpan) (signed : Bool) : Int := if signed then p.slo else p.ulo
def ValueSpan.high (p : ValueSpan) (signed : Bool) : Int := if signed then p.shi else p.uhi

/-- A quotient has one box for the negative divisors and one for the positive divisors. -/
def FixOp.boxOK (op : FixOp) (w scale : Nat) (p q : ValueSpan) : Bool :=
  let xl := p.low op.signed
  let xh := p.high op.signed
  let yl := q.low op.signed
  let yh := q.high op.signed
  op.sat || if op.div then
      (decide (0 ≤ yl) || op.corners w scale xl xh yl (min yh (-1))) &&
        (decide (yh ≤ 0) || op.corners w scale xl xh (max yl 1) yh)
    else op.corners w scale xl xh yl yh

theorem ValueSpan.read_bounds {w : Nat} {p : ValueSpan} {x : BitVec w} (h : p.Has x) (signed : Bool) :
    p.low signed ≤ readInt signed x ∧ readInt signed x ≤ p.high signed := by
  obtain ⟨a, b, c, d⟩ := h
  cases signed <;> simp only [ValueSpan.low, ValueSpan.high, readInt, Bool.false_eq_true, ite_false, ite_true] <;> exact ⟨by assumption, by assumption⟩

/-- `x * k / d` fits if it fits at the two limits of `x`. -/
theorem fits_line {lo hi x k d L H : Int} (hd : d ≠ 0) (h : lo ≤ x) (g : x ≤ hi) (up : Bool)
    (a : L ≤ roundInt up (lo * k) d ∧ roundInt up (lo * k) d ≤ H)
    (b : L ≤ roundInt up (hi * k) d ∧ roundInt up (hi * k) d ≤ H) :
    L ≤ roundInt up (x * k) d ∧ roundInt up (x * k) d ≤ H := by
  rcases round_between (k := k) hd h g up with r | r <;> omega

theorem roundFdiv_antitone {n d d' : Int} (hn : 0 ≤ n) (hd : 0 < d) (le : d ≤ d') : n.fdiv d' ≤ n.fdiv d := by
  have a := round_floor (n := n) (d := d') (by omega)
  have b := round_floor (n := n) hd
  simp only [roundInt, Bool.false_eq_true, ite_false] at a b
  have q : 0 ≤ n.fdiv d' := Int.fdiv_nonneg hn (by omega)
  have m := Int.mul_le_mul_of_nonneg_left le q
  have : n.fdiv d' * d < (n.fdiv d + 1) * d := by rw [Int.add_mul]; omega
  have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
  omega

theorem roundFdiv_monotone {n d d' : Int} (hn : n ≤ 0) (hd : 0 < d) (le : d ≤ d') : n.fdiv d ≤ n.fdiv d' := by
  have a := round_floor (n := n) hd
  have b := round_floor (n := n) (d := d') (by omega)
  simp only [roundInt, Bool.false_eq_true, ite_false] at a b
  have q : n.fdiv d ≤ 0 := by
    have : n.fdiv d * d < 1 * d := by omega
    have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hd)
    omega
  have m := Int.mul_le_mul_of_nonpos_left q le
  have : n.fdiv d * d' < (n.fdiv d' + 1) * d' := by rw [Int.add_mul]; omega
  have := Int.lt_of_mul_lt_mul_right this (by omega)
  omega

/-- A quotient fits if it fits at two divisors of one sign around the divisor. -/
theorem fits_divisor {n lo hi y L H : Int} (sign : 0 < lo ∨ hi < 0) (h : lo ≤ y) (g : y ≤ hi) (up : Bool)
    (a : L ≤ roundInt up n lo ∧ roundInt up n lo ≤ H) (b : L ≤ roundInt up n hi ∧ roundInt up n hi ≤ H) :
    L ≤ roundInt up n y ∧ roundInt up n y ≤ H := by
  have pos : ∀ {n lo hi y : Int}, 0 < lo → lo ≤ y → y ≤ hi →
      (L ≤ roundInt up n lo ∧ roundInt up n lo ≤ H) → (L ≤ roundInt up n hi ∧ roundInt up n hi ≤ H) →
      L ≤ roundInt up n y ∧ roundInt up n y ≤ H := by
    intro n lo hi y p h g a b
    cases up
    · simp only [roundInt, Bool.false_eq_true, ite_false] at a b ⊢
      rcases Int.le_total 0 n with s | s
      · have := roundFdiv_antitone s p h
        have := roundFdiv_antitone s (by omega) g
        omega
      · have := roundFdiv_monotone s p h
        have := roundFdiv_monotone s (by omega) g
        omega
    · simp only [roundInt, ite_true] at a b ⊢
      rcases Int.le_total 0 (-n) with s | s
      · have := roundFdiv_antitone s p h
        have := roundFdiv_antitone s (by omega) g
        omega
      · have := roundFdiv_monotone s p h
        have := roundFdiv_monotone s (by omega) g
        omega
  rcases sign with p | p
  · exact pos p h g a b
  · have := pos (n := -n) (lo := -hi) (hi := -lo) (y := -y) (by omega) (by omega) (by omega)
      (by rw [round_neg]; exact b) (by rw [round_neg]; exact a)
    rwa [round_neg] at this

theorem FixOp.fitsBoth_iff {op : FixOp} {w scale : Nat} {x y : Int} : op.fitsBoth w scale x y = true ↔
    ∀ up, lowest w op.signed ≤ op.rounded scale up x y ∧ op.rounded scale up x y ≤ highest w op.signed := by
  simp only [FixOp.fitsBoth, fitsIn, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h up => ?_, fun h => ⟨h false, h true⟩⟩
  cases up
  · exact h.1
  · exact h.2

theorem FixOp.corners_fit {op : FixOp} {w scale : Nat} {xl xh yl yh x y : Int} (hx : xl ≤ x) (gx : x ≤ xh)
    (hy : yl ≤ y) (gy : y ≤ yh) (sign : op.div = true → 0 < yl ∨ yh < 0)
    (ok : op.corners w scale xl xh yl yh = true) : op.fitsBoth w scale x y = true := by
  simp only [FixOp.corners, Bool.and_eq_true, FixOp.fitsBoth_iff] at ok
  obtain ⟨⟨⟨ll, lh⟩, hl⟩, hh⟩ := ok
  refine FixOp.fitsBoth_iff.2 fun up => ?_
  have p : (2 : Int) ^ scale ≠ 0 := Int.pow_ne_zero (by decide)
  have ll := ll up
  have lh := lh up
  have hl := hl up
  have hh := hh up
  cases d : op.div with
  | false =>
    simp only [FixOp.rounded, FixOp.ratio, d, Bool.false_eq_true, ite_false] at ll lh hl hh ⊢
    have a := fits_line p hx gx up ll hl
    have b := fits_line p hx gx up lh hh
    rw [Int.mul_comm] at a b ⊢
    exact fits_line p hy gy up a b
  | true =>
    simp only [FixOp.rounded, FixOp.ratio, d, ite_true] at ll lh hl hh ⊢
    have s := sign d
    have a := fits_line (d := yl) (by omega) hx gx up ll hl
    have b := fits_line (d := yh) (by omega) hx gx up lh hh
    exact fits_divisor s hy gy up a b

theorem FixOp.boxOK_sound {op : FixOp} {w scale : Nat} {p q : ValueSpan} (ok : op.boxOK w scale p q = true)
    {a b : Value w} (ha : p.Bounds a) (hb : q.Bounds b) : op.inRange scale a b = true := by
  cases a with
  | poison => rfl
  | val a =>
    cases b with
    | poison => rfl
    | val b =>
      have x := ValueSpan.read_bounds (ha a rfl) op.signed
      have y := ValueSpan.read_bounds (hb b rfl) op.signed
      simp only [FixOp.boxOK, Bool.or_eq_true] at ok
      simp only [FixOp.inRange, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases ok with ok | ok
      · exact .inl (.inl ok)
      cases d : op.div with
      | false =>
        simp only [d, Bool.false_eq_true, ite_false] at ok
        exact .inr (FixOp.corners_fit x.1 x.2 y.1 y.2 (by simp [d]) ok)
      | true =>
        simp only [d, ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
        rcases Int.lt_trichotomy (readInt op.signed b) 0 with s | s | s
        · rcases ok.1 with n | n
          · omega
          · exact .inr (FixOp.corners_fit x.1 x.2 y.1 (by omega) (fun _ => .inr (by omega)) n)
        · exact .inl (.inr ⟨rfl, s⟩)
        · rcases ok.2 with n | n
          · omega
          · exact .inr (FixOp.corners_fit x.1 x.2 (by omega) y.2 (fun _ => .inl (by omega)) n)

/-- The spans of the registers show that the operands are in the range. -/
def Expr.rangeOK (r : (w i : Nat) → ValueSpan) : {w : Nat} → Expr w → Bool
  | w, .field _ _ _ o k => decide (1 ≤ (k.span r).ulo) && decide ((o.span r).uhi + (k.span r).uhi ≤ w)
  | w, .bfx _ _ o k => fieldRange w o.toNat k.toNat
  | w, .fix op scale _ _ a b _ => op.boxOK w scale (a.span r) (b.span r)
  | _, .truth a => decide ((a.span r).uhi ≤ 1)
  | _, .requireBit _ a => a.rangeOK r
  | _, _ => true

theorem Expr.rangeOK_sound {r : (w i : Nat) → ValueSpan} {e : Env} (h : ∀ w i, (r w i).Bounds (e.read w i)) {w : Nat}
    (x : Expr w) : x.rangeOK r = true → x.inRange e = true := by
  induction x using Expr.flagInduction with
  | flag c a ih => simpa only [Expr.rangeOK, Expr.inRange] using ih
  | other x no =>
    intro ok
    cases x
    case requireBit c a => exact absurd rfl (no _ _)
    case bfx => exact ok
    case truth a =>
      simp only [Expr.rangeOK, decide_eq_true_eq] at ok
      simp only [Expr.inRange]
      cases ea : a.eval e with
      | poison => rfl
      | val y =>
        obtain ⟨_, le, _, _⟩ := Expr.span_sound h a y ea
        exact decide_eq_true (by omega)
    case fix op scale edge ub up a b => exact FixOp.boxOK_sound ok (Expr.span_sound h _) (Expr.span_sound h _)
    case field signed ub o k a =>
      simp only [Expr.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [Expr.inRange]
      have ho := Expr.span_sound h o
      have hk := Expr.span_sound h k
      cases eo : o.eval e with
      | poison => rfl
      | val y =>
        cases ek : k.eval e with
        | poison => rfl
        | val z =>
          obtain ⟨_, o2, _, _⟩ := ho y eo
          obtain ⟨k1, k2, _, _⟩ := hk z ek
          exact fieldRange_iff.2 (by omega)
    all_goals rfl

def ChoiceInst.rangeOK (F : List RangeFact) : ChoiceInst → Bool
  | .det i => i.e.rangeOK (lookSpan F)
  | _ => true

theorem ChoiceInst.rangeOK_sound {F : List RangeFact} {s : Regs} (h : HoldRanges F s) {i : ChoiceInst}
    (ok : i.rangeOK F = true) : i.inRange s = true := by
  cases i with
  | det i => exact Expr.rangeOK_sound (e := s.env) (lookSpan_sound h) i.e ok
  | _ => rfl

/-! ## Instruction lists -/

/-- The facts after a list, if each operation is in its range. -/
def rangeInsts (T : List (Nat × Nat)) : List ChoiceInst → List RangeFact → Option (List RangeFact)
  | [], F => some F
  | i :: rest, F => if i.rangeOK F then rangeInsts T rest (i.after T F) else none

theorem rangeInsts_sound {T : List (Nat × Nat)} : ∀ {A : List ChoiceInst} {F G : List RangeFact} {s : Regs},
    HoldRanges F s → rangeInsts T A F = some G →
      EachRun (fun s i => i.inRange s) A s ∧ ∀ t, Runs A s (some t) → HoldRanges G t
  | [], F, G, s, h, e => by
    cases e
    exact ⟨True.intro, fun t r => by cases r; exact h⟩
  | i :: A, F, G, s, h, e => by
    simp only [rangeInsts] at e
    split at e
    · rename_i ok
      refine ⟨⟨ChoiceInst.rangeOK_sound h ok, fun n t run => (rangeInsts_sound (ChoiceInst.after_sound h run) e).1⟩, ?_⟩
      intro t r
      cases r with
      | cons run rest => exact (rangeInsts_sound (ChoiceInst.after_sound h run) e).2 t rest
    · cases e

/-! ## Branches -/

def Pred.negate : Pred → Pred
  | .eq => .ne | .ne => .eq | .slt => .sge | .sge => .slt | .sgt => .sle | .sle => .sgt
  | .ult => .uge | .uge => .ult | .ugt => .ule | .ule => .ugt

/-- The spans of both operands after the comparison is true. -/
def Pred.cut (p : Pred) (w : Nat) (a b : ValueSpan) : ValueSpan × ValueSpan :=
  match p with
  | .eq => (a.meet b, a.meet b)
  | .ne => (a.meet (.ofUnsigned w (if b.ulo = b.uhi ∧ a.ulo = b.ulo then a.ulo + 1 else a.ulo)
      (if b.ulo = b.uhi ∧ a.uhi = b.ulo then a.uhi - 1 else a.uhi)), b)
  | .ult => (a.meet (.ofUnsigned w a.ulo (b.uhi - 1)), b.meet (.ofUnsigned w (a.ulo + 1) b.uhi))
  | .ule => (a.meet (.ofUnsigned w a.ulo b.uhi), b.meet (.ofUnsigned w a.ulo b.uhi))
  | .ugt => (a.meet (.ofUnsigned w (b.ulo + 1) a.uhi), b.meet (.ofUnsigned w b.ulo (a.uhi - 1)))
  | .uge => (a.meet (.ofUnsigned w b.ulo a.uhi), b.meet (.ofUnsigned w b.ulo a.uhi))
  | .slt => (a.meet (.ofSigned w a.slo (b.shi - 1)), b.meet (.ofSigned w (a.slo + 1) b.shi))
  | .sle => (a.meet (.ofSigned w a.slo b.shi), b.meet (.ofSigned w a.slo b.shi))
  | .sgt => (a.meet (.ofSigned w (b.slo + 1) a.shi), b.meet (.ofSigned w b.slo (a.shi - 1)))
  | .sge => (a.meet (.ofSigned w b.slo a.shi), b.meet (.ofSigned w b.slo a.shi))

theorem Pred.negate_sound {w : Nat} (p : Pred) (x y : BitVec w) (h : compareVal p (.val x) (.val y) = .val 0#1) :
    compareVal p.negate (.val x) (.val y) = .val 1#1 := by
  have bit : ∀ b : Bool, BitVec.ofBool b = 0#1 → b = false := by decide
  simp only [compareVal, Value.val.injEq] at h
  have h := bit _ h
  have one : ∀ b : Bool, b = true → (Value.val (BitVec.ofBool b) : Value 1) = .val 1#1 := by rintro _ rfl; rfl
  cases p <;> refine one _ ?_ <;>
    simp only [Pred.negate, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq,
      beq_eq_false_iff_ne, beq_iff_eq, bne_iff_ne, bne_eq_false_iff_eq, ne_eq] at h ⊢ <;>
    first | exact h | omega

theorem Pred.cut_sound {w : Nat} (p : Pred) {x y : BitVec w} {a b : ValueSpan} (ha : a.Has x) (hb : b.Has y)
    (h : compareVal p (.val x) (.val y) = .val 1#1) : (p.cut w a b).1.Has x ∧ (p.cut w a b).2.Has y := by
  have bit : ∀ b : Bool, BitVec.ofBool b = 1#1 → b = true := by decide
  simp only [compareVal, Value.val.injEq] at h
  have h := bit _ h
  have fa := ha
  have fb := hb
  obtain ⟨a1, a2, a3, a4⟩ := fa
  obtain ⟨b1, b2, b3, b4⟩ := fb
  cases p <;> simp only [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  case eq => subst h; exact ⟨ValueSpan.meet_has ha hb, ValueSpan.meet_has ha hb⟩
  case ne =>
    have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    refine ⟨ValueSpan.meet_has ha (ValueSpan.ofUnsigned_has ?_ ?_), hb⟩ <;> split <;> omega
  case ult | ule | ugt | uge =>
    exact ⟨ValueSpan.meet_has ha (ValueSpan.ofUnsigned_has (by omega) (by omega)), ValueSpan.meet_has hb (ValueSpan.ofUnsigned_has (by omega) (by omega))⟩
  case slt | sle | sgt | sge =>
    exact ⟨ValueSpan.meet_has ha (ValueSpan.ofSigned_has (by omega) (by omega)), ValueSpan.meet_has hb (ValueSpan.ofSigned_has (by omega) (by omega))⟩

/-- The facts on an edge whose condition `c` has the value `v`. -/
def assumeTest (F : List RangeFact) (c : Nat) (v : Bool) : List RangeFact :=
  F.flatMap (fun
    | .test c' p w a b => if c' = c then
        let s := (if v then p else p.negate).cut w (lookSpan F w a) (lookSpan F w b)
        [.span w a s.1, .span w b s.2] else []
    | _ => []) ++ F

theorem assumeTest_sound {F : List RangeFact} {s : Regs} (h : HoldRanges F s) {c : Nat} {v : Bool}
    (e : s 1 c = .val (BitVec.ofBool v)) : HoldRanges (assumeTest F c v) s := by
  intro f m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨g, mg, mf⟩ := List.mem_flatMap.1 m
    cases g with
    | span => cases mf
    | test c' p w a b =>
      simp only at mf
      split at mf
      · rename_i same
        subst same
        have t := h _ mg _ e
        have la := lookSpan_sound h w a
        have lb := lookSpan_sound h w b
        cases ea : s w a with
        | poison => rw [ea] at t; cases t
        | val x =>
          cases eb : s w b with
          | poison => rw [ea, eb] at t; cases t
          | val y =>
            rw [ea, eb] at t
            have cut := Pred.cut_sound (if v then p else p.negate) (la x ea) (lb y eb) (by
              cases v
              · exact Pred.negate_sound p x y t
              · exact t)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mf
            rcases mf with rfl | rfl
            · intro z g; rw [ea] at g; cases g; exact cut.1
            · intro z g; rw [eb] at g; cases g; exact cut.2
      · cases mf
  · exact h f m

def ValueSpan.within (p q : ValueSpan) : Bool :=
  decide (q.ulo ≤ p.ulo) && decide (p.uhi ≤ q.uhi) && decide (q.slo ≤ p.slo) && decide (p.shi ≤ q.shi)

theorem ValueSpan.within_has {w : Nat} {p q : ValueSpan} (ok : p.within q = true) {x : Value w} (h : p.Bounds x) : q.Bounds x := by
  intro a e
  obtain ⟨h1, h2, h3, h4⟩ := h a e
  simp only [ValueSpan.within, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [ValueSpan.Has]
  omega

/-- The same comparison. -/
def RangeFact.isTest (c : Nat) (p : Pred) (w a b : Nat) : RangeFact → Bool
  | .test c' p' w' a' b' => c' == c && p'.name == p.name && w' == w && a' == a && b' == b
  | _ => false

theorem Pred.name_inj {p q : Pred} (h : p.name = q.name) : p = q := by
  cases p <;> cases q <;> first | rfl | (exfalso; revert h; decide)

/-- The facts `F` before an edge with the PHIs `xs` give the facts `D` of the next block. -/
def edgeRange (F : List RangeFact) (xs : List Inst) (D : List RangeFact) : Bool :=
  decide (xs.map Inst.def).Nodup && xs.all (fun i => !i.e.ranged) && D.all fun
    | .span w i p => match xs.find? (fun x => x.w == w && x.dst == i) with
      | some x => (x.e.span (lookSpan F)).within p
      | none => (lookSpan F w i).within p
    | .test c p w a b => (RangeFact.test c p w a b).free (xs.map Inst.def) && F.any (·.isTest c p w a b)

theorem edgeRange_sound {F D : List RangeFact} {xs : List Inst} {s : Regs} (h : HoldRanges F s)
    (ok : edgeRange F xs D = true) : HoldRanges D (transfer xs s) := by
  simp only [edgeRange, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨once, _⟩, all⟩ := ok
  intro f m
  have ok := all f m
  cases f with
  | span w i p =>
    simp only at ok
    simp only [RangeFact.Holds]
    cases e : xs.find? (fun x => x.w == w && x.dst == i) with
    | some x =>
      rw [e] at ok
      have mx := List.mem_of_find?_eq_some e
      have eq := List.find?_some e
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [transfer_get s once mx]
      exact ValueSpan.within_has ok (Expr.span_sound (e := s.env) (lookSpan_sound h) x.e)
    | none =>
      rw [e] at ok
      rw [transfer_keep xs s w i (by
        intro m
        obtain ⟨x, mx, eq⟩ := List.mem_map.1 m
        have := List.find?_eq_none.1 e x mx
        simp only [Inst.def, Prod.mk.injEq] at eq
        simp [eq.1, eq.2] at this)]
      exact ValueSpan.within_has ok (lookSpan_sound h w i)
  | test c p w a b =>
    simp only [Bool.and_eq_true, List.any_eq_true] at ok
    obtain ⟨free, g, mg, same⟩ := ok
    refine RangeFact.free_holds (transfer_keep xs s) free ?_
    cases g with
    | span => cases same
    | test c' p' w' a' b' =>
      simp only [RangeFact.isTest, Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨⟨⟨⟨rfl, n⟩, rfl⟩, rfl⟩, rfl⟩ := same
      rw [← Pred.name_inj n]
      exact h _ mg

/-! ## Programs -/

def termRange (Γ : List (List RangeFact)) (F : List RangeFact) : Jump → Bool
  | .br t xs => edgeRange F xs (Γ.getD t [])
  | .brcond c t xs f ys => edgeRange (assumeTest F c true) xs (Γ.getD t []) && edgeRange (assumeTest F c false) ys (Γ.getD f [])
  | .ret _ _ => true

def blockRange (T : List (Nat × Nat)) (Γ : List (List RangeFact)) (F : List RangeFact) (b : ChoiceBlock) : Bool :=
  match rangeInsts T b.insts F with
  | some G => termRange Γ G b.term
  | none => false

def blocksRange (T : List (Nat × Nat)) (Γ : List (List RangeFact)) : Nat → List ChoiceBlock → Bool
  | _, [] => true
  | i, b :: bs => blockRange T Γ (Γ.getD i []) b && blocksRange T Γ (i+1) bs

/-- The kernel test of `InRange`. `T` names the registers that get facts, and `Γ` has the facts of each block. -/
def ChoiceProgram.rangesOK (p : ChoiceProgram) (T : List (Nat × Nat)) (Γ : List (List RangeFact)) : Bool :=
  (Γ.getD 0 []).isEmpty && blocksRange T Γ 0 p.blocks

theorem blocksRange_get {T : List (Nat × Nat)} {Γ : List (List RangeFact)} : ∀ {bs : List ChoiceBlock} {i k : Nat}
    {b : ChoiceBlock}, blocksRange T Γ i bs = true → bs[k]? = some b → blockRange T Γ (Γ.getD (i + k) []) b = true
  | [], _, _, _, _, g => by simp at g
  | x :: xs, i, 0, b, h, g => by
    simp only [blocksRange, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at g
    subst g
    exact h.1
  | x :: xs, i, k+1, b, h, g => by
    simp only [blocksRange, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at g
    have := blocksRange_get h.2 g
    rwa [Nat.add_assoc, Nat.add_comm 1 k] at this

theorem termRange_sound {Γ : List (List RangeFact)} {F : List RangeFact} {j : Jump} {s : Regs} {c : Config}
    (h : HoldRanges F s) (ok : termRange Γ F j = true) (e : j.exec s = .next c) : HoldRanges (Γ.getD c.pc []) c.regs := by
  cases j with
  | ret => cases e
  | br t xs => cases e; exact edgeRange_sound h ok
  | brcond r t xs f ys =>
    simp only [termRange, Bool.and_eq_true] at ok
    simp only [Jump.exec] at e
    cases v : s 1 r with
    | poison => rw [v] at e; cases e
    | val x =>
      rw [v] at e
      simp only at e
      split at e
      · rename_i one
        cases e
        exact edgeRange_sound (assumeTest_sound (v := true) h (by rw [v, one]; rfl)) ok.1
      · rename_i zero
        cases e
        have : x = 0#1 := (BitVec.eq_zero_or_eq_one x).resolve_right zero
        exact edgeRange_sound (assumeTest_sound (v := false) h (by rw [v, this]; rfl)) ok.2

theorem ChoiceProgram.inRange_of_rangesOK {p : ChoiceProgram} {T : List (Nat × Nat)} {Γ : List (List RangeFact)}
    (ok : p.rangesOK T Γ = true) : p.InRange := by
  simp only [ChoiceProgram.rangesOK, Bool.and_eq_true, List.isEmpty_iff] at ok
  obtain ⟨start, ok⟩ := ok
  have at_block : ∀ {k b}, p.blocks[k]? = some b → blockRange T Γ (Γ.getD k []) b = true := fun g => by
    have := blocksRange_get ok g
    rwa [Nat.zero_add] at this
  refine ⟨?_, fun z c reach b g => ?_⟩
  · simp only [ChoiceProgram.plainEdges, List.all_eq_true]
    intro b mb i mi
    obtain ⟨k, g⟩ := List.getElem?_of_mem mb
    have h := at_block g
    simp only [blockRange] at h
    split at h
    · cases t : b.term with
      | ret => rw [t] at mi; cases mi
      | br _ xs =>
        rw [t] at h mi
        simp only [termRange, edgeRange, Bool.and_eq_true, List.all_eq_true] at h
        exact h.1.2 i mi
      | brcond _ _ xs _ ys =>
        rw [t] at h mi
        simp only [termRange, edgeRange, Bool.and_eq_true, List.all_eq_true] at h
        rcases List.mem_append.1 mi with m | m
        · exact h.1.1.2 i m
        · exact h.2.1.2 i m
    · cases h
  · have inv : ∀ {n : Nat} {a c : Config}, p.machine.Steps n a c → HoldRanges (Γ.getD a.pc []) a.regs →
        HoldRanges (Γ.getD c.pc []) c.regs := by
      intro n
      induction n with
      | zero => intro a c st h; cases NMachine.Steps.zero_eq st; exact h
      | succ n ih =>
        intro a c st h
        obtain ⟨u, step, rest⟩ := NMachine.Steps.succ_cases st
        refine ih rest ?_
        rcases step with ⟨_, e⟩ | ⟨b, m, g, run, e⟩
        · cases e
        · have ok := at_block g
          simp only [blockRange] at ok
          split at ok
          · rename_i G eG
            cases m with
            | none => cases e
            | some t => exact termRange_sound ((rangeInsts_sound h eG).2 t run) ok e.symm
          · cases ok
    obtain ⟨n, st⟩ := reach
    have h := inv st (by show HoldRanges (Γ.getD 0 []) z; rw [start]; intro f m; cases m)
    have ok := at_block g
    simp only [blockRange] at ok
    split at ok
    · rename_i G eG
      exact (rangeInsts_sound h eG).1
    · cases ok

/-! ## Refutation -/

/-- The decision of `EachRun`, over every result of each instruction. -/
def eachRunB (P : Regs → ChoiceInst → Bool) : List ChoiceInst → Regs → Bool
  | [], _ => true
  | i :: rest, s => P s i && (i.outcomes s).all fun
    | none => true
    | some t => eachRunB P rest t

theorem eachRunB_sound {P : Regs → ChoiceInst → Bool} : ∀ {A : List ChoiceInst} {s : Regs},
    eachRunB P A s = true → EachRun P A s
  | [], _, _ => True.intro
  | i :: A, s, h => by
    simp only [eachRunB, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1, fun n t run => ?_⟩
    have := h.2 _ (i.run_mem s n)
    rw [run] at this
    exact eachRunB_sound this

/-- The program has no operation with a range, or each execution from `c` ends within the fuel and
    each such operation that runs is decided. -/
def ChoiceProgram.decidedB (p : ChoiceProgram) : Nat → Config → Bool
  | 0, _ => false
  | n+1, c => match p.blocks[c.pc]? with
    | none => true
    | some b => eachRunB (fun s i => i.decided s) b.insts c.regs && (allRuns b.insts c.regs).all fun m =>
      match Jump.after b.term m with
      | .next d => ChoiceProgram.decidedB p n d
      | _ => true

def ChoiceProgram.unranged (p : ChoiceProgram) : Bool := p.blocks.all fun b => b.insts.all fun i => !i.ranged

def ChoiceProgram.decides (p : ChoiceProgram) (z : Regs) (fuel : Nat) : Bool :=
  p.plainEdges && (p.unranged || p.decidedB fuel (Program.init z))

theorem ChoiceProgram.decidedB_sound {p : ChoiceProgram} : ∀ {n : Nat} {a : Config}, p.decidedB n a = true →
    ∀ c, p.machine.Reaches a c → ∀ b, p.blocks[c.pc]? = some b → EachRun (fun s i => i.decided s) b.insts c.regs
  | 0, _, h => by cases h
  | n+1, a, h => by
    rintro c ⟨k, st⟩ b g
    cases k with
    | zero =>
      cases NMachine.Steps.zero_eq st
      simp only [ChoiceProgram.decidedB, g, Bool.and_eq_true] at h
      exact eachRunB_sound h.1
    | succ k =>
      obtain ⟨u, step, rest⟩ := NMachine.Steps.succ_cases st
      rcases step with ⟨_, e⟩ | ⟨b', m, g', run, e⟩
      · cases e
      · simp only [ChoiceProgram.decidedB, g', Bool.and_eq_true, List.all_eq_true] at h
        have := h.2 m run.mem_allRuns
        rw [← e] at this
        exact ChoiceProgram.decidedB_sound this c ⟨k, rest⟩ b g

theorem ChoiceProgram.decidedAt_of_decides {p : ChoiceProgram} {z : Regs} {fuel : Nat} (h : p.decides z fuel = true) :
    p.DecidedAt z := by
  simp only [ChoiceProgram.decides, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨h.1, fun c reach b g => ?_⟩
  rcases h.2 with u | d
  · simp only [ChoiceProgram.unranged, List.all_eq_true, Bool.not_eq_true'] at u
    have all := u b (List.mem_of_getElem? g)
    have go : ∀ (A : List ChoiceInst) (s : Regs), (∀ i ∈ A, i.ranged = false) → EachRun (fun s i => i.decided s) A s := by
      intro A
      induction A with
      | nil => intro s _; exact True.intro
      | cons i A ih =>
        intro s h
        refine ⟨?_, fun n t _ => ih t fun j m => h j (.tail _ m)⟩
        have r := h i (.head _)
        cases i with
        | det i => exact Expr.decided_of_unranged s.env i.e r
        | _ => rfl
    exact go _ _ all
  · exact ChoiceProgram.decidedB_sound d c reach b g

/-- Each operation with a range is decided in the execution that `coins` gives, until it ends. -/
def ChoiceProgram.decidedAlong (p : ChoiceProgram) : List (List Nat) → Config → Bool
  | [], _ => false
  | ns :: rest, c => match p.blocks[c.pc]? with
    | none => true
    | some b => alongInsts b.insts ns c.regs && match p.next ns c with
      | .next d => ChoiceProgram.decidedAlong p rest d
      | _ => true
where
  alongInsts : List ChoiceInst → List Nat → Regs → Bool
    | [], _, _ => true
    | i :: A, ns, s => i.decided s && match i.run s (ns.headD 0) with
      | none => true
      | some t => alongInsts A ns.tail t

/-- The claim of a refutation at the entry state `z`. Each source execution is examined, and the target
    execution with the choices `coins`. No source execution allows what this target execution shows. -/
def ChoiceProgram.RefutedInRange (old new : ChoiceProgram) (z : Regs) (coins : List (List Nat)) : Prop :=
  ¬ old.AllowsInSomeAt new z coins ∧ old.DecidedAt z ∧ new.plainEdges = true ∧
    new.decidedAlong coins (Program.init z) = true

theorem ChoiceProgram.RefutedInRange.not_refines {old new : ChoiceProgram} {z : Regs} {coins : List (List Nat)}
    (h : old.RefutedInRange new z coins) : ¬ old.RefinesInSome new := fun g => h.1 (g.allows z coins)

/-- The registers that a straight program writes. `rangesOK` can keep a fact about each of them. -/
def definedRegisters (A : List Inst) : List (Nat × Nat) := A.map fun i => (i.w, i.dst)

/-- The rule for the search of a counterexample. Each output of the old side also needs that each operation of BOTH sides
    has a result. A failing input of this rule thus fails the original rule with operands in the range. -/
def Rule.decided (r : Rule) (old new : List Inst) (ins : List (Nat × Nat × Nat)) : Rule :=
  let needs := (oldNeeds old ins [] ++ newNeeds new ins []).map (·.2)
  { r with outputs := r.outputs.map fun o => ⟨o.width, needs.foldl (fun a c => .requireBit c a) o.src, o.dst⟩ }

end GMIR
