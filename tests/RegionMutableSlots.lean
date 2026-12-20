import GMIR.Program
import RegionCore.Simulation

/-!
The no-PHI comparison of plan 3.6, and the small tests B03, B05/B06 and B08.

`G` is the real old `count_mask` GMIR program. `M` is a machine with two
mutable 32-bit slots `A` and `B` and no PHIs. The slots are parameters, so both
slot permutations are instances of one theorem. The header relation is

  `R_H : k = read(M, A) ∧ a = read(M, B)`

with `k` = register (32, 5) and `a` = register (32, 7) of `G` at block 1. At the
exit only the result is compared: `M` overwrites `A` with `B`, so `k = A` does
not survive the exit write and is not claimed there.
-/

namespace RegionMutableSlotsTest
open GMIR RegionCore RegionCore.Machine

/-! ## The GMIR program -/

def r (n : Nat) : Expr 32 := .input n
def k (n : Nat) : Expr 32 := .lit (BitVec.ofNat 32 n)
def i32 (d : Nat) (e : Expr 32) : Inst := ⟨32, d, e⟩

def countMask : Program := ⟨[
  ⟨[i32 0 (r 1000), i32 1 (k 0), i32 2 (k 1), i32 3 (k 255), i32 4 (k 15)],
    .br 1 [i32 5 (r 0), i32 7 (r 1)]⟩,
  ⟨[⟨1, 9, .cmp .eq (r 5) (r 1)⟩], .brcond 9 3 [] 2 []⟩,
  ⟨[i32 10 (.bin .and (r 5) (r 3)), i32 11 (.bin .and (r 10) (r 4)), i32 12 (.bin .add (r 7) (r 11)),
    i32 8 (.bin .add (r 12) (r 1)), i32 6 (.bin .sub (r 5) (r 2))],
    .br 1 [i32 5 (r 6), i32 7 (r 8)]⟩,
  ⟨[i32 1000 (r 7)], .ret "S_ENDPGM:0" [(32, 1000)]⟩], by decide⟩

/-- The registers that the loop header of `G` needs: the constants, `k` and `a`. -/
def Hdr (s : Regs) (A B : BitVec 32) : Prop :=
  s 32 1 = .val 0 ∧ s 32 2 = .val 1 ∧ s 32 3 = .val 255 ∧ s 32 4 = .val 15 ∧
  s 32 5 = .val A ∧ s 32 7 = .val B

section Blocks
attribute [local simp] Program.step countMask Block.exec execInsts Inst.exec Expr.traps
  Expr.eval Regs.env i32 r k Jump.exec transfer Regs.set Hdr

/-- Block 0: the entry copies the input and goes to the header with `k = n`, `a = 0`. -/
theorem block0 (s : Regs) (n : BitVec 32) (h : s 32 1000 = .val n) :
    ∃ t, countMask.step ⟨0, s⟩ = .next ⟨1, t⟩ ∧ Hdr t n 0 := by
  simp [h]

/-- Block 1: the header compares `k` with zero. -/
theorem block1 (s : Regs) (A B : BitVec 32) (h : Hdr s A B) :
    ∃ t, countMask.step ⟨1, s⟩ = .next ⟨if A = 0 then 3 else 2, t⟩ ∧ Hdr t A B := by
  simp only [Hdr] at h
  obtain ⟨h1, h2, h3, h4, h5, h7⟩ := h
  by_cases hA : A = 0
  · simp [h1, h2, h3, h4, h5, h7, hA, compareVal]
  · have hb : (A == 0#32) = false := by simpa using hA
    have hA' : ¬A = 0#32 := hA
    simp [h1, h2, h3, h4, h5, h7, hA', hb, compareVal]

/-- Block 2: the body. The new `a` reads `k` before the decrement. -/
theorem block2 (s : Regs) (A B : BitVec 32) (h : Hdr s A B) :
    ∃ t, countMask.step ⟨2, s⟩ = .next ⟨1, t⟩ ∧ Hdr t (A - 1) (B + (A &&& 15)) := by
  simp only [Hdr] at h
  obtain ⟨h1, h2, h3, h4, h5, h7⟩ := h
  simp [h1, h2, h3, h4, h5, h7, Op.eval, band, add, sub, strict]
  rw [BitVec.and_assoc]; rfl

/-- Block 3: the exit copies `a` to the input location and observes it. -/
theorem block3 (s : Regs) (B : BitVec 32) (h : s 32 7 = .val B) :
    countMask.step ⟨3, s⟩ = .done ⟨"S_ENDPGM:0", [⟨32, 1000, .val B⟩]⟩ := by
  simp [h]

end Blocks

/-! ## The two-slot machine without PHIs -/

structure MState where
  pc : Nat
  mem : Nat → BitVec 32

def upd (mem : Nat → BitVec 32) (x : Nat) (v : BitVec 32) : Nat → BitVec 32 :=
  fun y => if y = x then v else mem y

/-- Slots `a` (A) and `b` (B). `early` decrements A before the accumulation. -/
abbrev slotM (a b : Nat) (early : Bool := false) : Machine where
  State := MState
  Obs := BitVec 32
  step s := match s.pc with
    | 0 => .next ⟨1, upd s.mem b 0⟩
    | 1 => if s.mem a = 0 then .next ⟨3, s.mem⟩ else .next ⟨2, s.mem⟩
    | 2 => if early then .next ⟨4, upd s.mem a (s.mem a - 1)⟩
           else .next ⟨4, upd s.mem b (s.mem b + (s.mem a &&& 15))⟩
    | 4 => if early then .next ⟨1, upd s.mem b (s.mem b + (s.mem a &&& 15))⟩
           else .next ⟨1, upd s.mem a (s.mem a - 1)⟩
    | 3 => .next ⟨5, upd s.mem a (s.mem b)⟩
    | _ => .done (s.mem a)

/-- The defined input value of `G`, and the admissible inputs. -/
def inputVal (z : Regs) : BitVec 32 :=
  match z 32 1000 with
  | .val n => n
  | .poison => 0

def Defined (z : Regs) : Prop := ∃ n, z 32 1000 = .val n

def mInit (a : Nat) (z : Regs) : MState := ⟨0, upd (fun _ => 0) a (inputVal z)⟩

/-- The observation relation: `G` observes the single location `(32, 1000)`
    with the defined value that `M` returns. -/
def ObsRel (o : Obs) (m : BitVec 32) : Prop :=
  o = ⟨"S_ENDPGM:0", [⟨32, 1000, .val m⟩]⟩

/-- The relation at each pair of block-aligned points. At block 1 and 2 it is
    `R_H`; at the exit block it is only the result slot. -/
def Rel (a b : Nat) (so : Config) (sn : MState) : Prop :=
  (so.pc = 0 ∧ sn.pc = 0 ∧ so.regs 32 1000 = .val (sn.mem a)) ∨
  (so.pc = 1 ∧ sn.pc = 1 ∧ Hdr so.regs (sn.mem a) (sn.mem b)) ∨
  (so.pc = 2 ∧ sn.pc = 2 ∧ Hdr so.regs (sn.mem a) (sn.mem b)) ∨
  (so.pc = 3 ∧ sn.pc = 3 ∧ so.regs 32 7 = .val (sn.mem b))

theorem upd_same (mem : Nat → BitVec 32) (x : Nat) (v : BitVec 32) : upd mem x v x = v := by
  simp [upd]

theorem upd_other (mem : Nat → BitVec 32) {x y : Nat} (v : BitVec 32) (h : y ≠ x) :
    upd mem x v y = mem y := by
  simp [upd, h]

theorem mstep (c : Config) : countMask.machine.step c = countMask.step c := rfl

/-- The lock-step obligation: each block of `G` is matched by one or two steps of `M`. -/
theorem slot_lockstep (a b : Nat) (hab : a ≠ b) :
    ∀ so sn, Rel a b so sn → ∀ o, countMask.machine.Returns so o →
      ∃ o', (slotM a b).Returns sn o' ∧ ObsRel o o' := by
  have hba : b ≠ a := fun e => hab e.symm
  refine returns_of_lockstep (Mo := countMask.machine) (Mn := slotM a b) (R := Rel a b) ?_
  rintro ⟨pc, s⟩ ⟨pcn, mem⟩ (⟨h0, hn, hin⟩ | ⟨h0, hn, hdr⟩ | ⟨h0, hn, hdr⟩ | ⟨h0, hn, h7⟩) <;>
    simp only at h0 hn <;> subst h0 hn
  · -- entry: `B := 0` on M, the COPY and the edge PHIs on G
    obtain ⟨t, hs, hdr⟩ := block0 s (mem a) hin
    rw [mstep, hs]
    refine ⟨⟨1, upd mem b 0⟩, Reaches.step rfl, .inr (.inl ⟨rfl, rfl, ?_⟩)⟩
    simpa [upd_same, upd_other _ _ hab] using hdr
  · -- header
    obtain ⟨t, hs, hdr'⟩ := block1 s _ _ hdr
    by_cases hA : mem a = 0
    · simp only [hA, ite_true] at hs
      have hA' : mem a = 0#32 := hA
      rw [mstep, hs]
      refine ⟨⟨3, mem⟩, Reaches.step (M := slotM a b) (s := ⟨1, mem⟩)
        (by simp [slotM, hA']),
        .inr (.inr (.inr ⟨rfl, rfl, ?_⟩))⟩
      exact hdr'.2.2.2.2.2
    · simp only [hA, ite_false] at hs
      have hA' : ¬mem a = 0#32 := hA
      rw [mstep, hs]
      exact ⟨⟨2, mem⟩, Reaches.step (M := slotM a b) (s := ⟨1, mem⟩)
        (by simp [slotM, hA']),
        .inr (.inr (.inl ⟨rfl, rfl, hdr'⟩))⟩
  · -- body: G takes one block, M takes two steps (accumulate, then decrement)
    obtain ⟨t, hs, hdr'⟩ := block2 s _ _ hdr
    let mem' := upd mem b (mem b + (mem a &&& 15))
    rw [mstep, hs]
    refine ⟨⟨1, upd mem' a (mem' a - 1)⟩, ⟨2, rfl⟩, .inr (.inl ⟨rfl, rfl, ?_⟩)⟩
    simpa [mem', upd_same, upd_other _ _ hab, upd_other _ _ hba] using hdr'
  · -- exit: compare only the result, not `k = A`
    rw [mstep, block3 s _ h7]
    refine ⟨upd mem a (mem b) a, ⟨2, rfl⟩, ?_⟩
    simp [ObsRel, upd_same]

/-- The no-PHI comparison for every defined input and both slots distinct. -/
theorem count_mask_slots (a b : Nat) (hab : a ≠ b) :
    FunctionRefines countMask.machine (slotM a b) Program.init (mInit a) Defined ObsRel := by
  intro z ⟨n, hn⟩ o ho
  refine slot_lockstep a b hab _ _ (.inl ⟨rfl, rfl, ?_⟩) o ho
  simp [Program.init, mInit, inputVal, hn, upd_same]

/-- The two slot permutations. -/
theorem count_mask_slots_AB :
    FunctionRefines countMask.machine (slotM 0 1) Program.init (mInit 0) Defined ObsRel :=
  count_mask_slots 0 1 (by decide)

theorem count_mask_slots_BA :
    FunctionRefines countMask.machine (slotM 1 0) Program.init (mInit 1) Defined ObsRel :=
  count_mask_slots 1 0 (by decide)

/-! ### Negative: decrement before the accumulation -/

/-- The input `n = 1`: every register holds 1. -/
def one : Regs := fun w _ => .val (BitVec.ofNat w 1)

/-- `G` returns 1 at `n = 1`, from the block lemmas. -/
theorem g_one : countMask.machine.Returns (Program.init one) ⟨"S_ENDPGM:0", [⟨32, 1000, .val 1⟩]⟩ := by
  obtain ⟨t0, s0, h0⟩ := block0 one 1 rfl
  obtain ⟨t1, s1, h1⟩ := block1 t0 _ _ h0
  obtain ⟨t2, s2, h2⟩ := block2 t1 _ _ h1
  obtain ⟨t3, s3, h3⟩ := block1 t2 _ _ h2
  have e1 : (if (1 : BitVec 32) = 0 then 3 else 2) = 2 := by decide
  have e3 : (if (1 - 1 : BitVec 32) = 0 then 3 else 2) = 3 := by decide
  rw [e1] at s1
  rw [e3] at s3
  have r4 := block3 t3 _ h3.2.2.2.2.2
  have : (0 : BitVec 32) + (1 &&& 15) = 1 := by decide
  rw [this] at r4
  exact Returns.of_reaches (Reaches.step s0) <| Returns.of_reaches (Reaches.step s1) <|
    Returns.of_reaches (Reaches.step s2) <| Returns.of_reaches (Reaches.step s3) <|
    Returns.of_step r4

/-- The early variant returns 0 at `n = 1`. -/
theorem early_one : (slotM 0 1 true).run 9 (mInit 0 one) = .done 0 := by
  simp only [mInit, inputVal, one]
  rfl

theorem early_rejected :
    ¬ FunctionRefines countMask.machine (slotM 0 1 true) Program.init (mInit 0) Defined ObsRel := by
  intro h
  obtain ⟨o', ho', rel⟩ := h one ⟨1, rfl⟩ _ g_one
  have := Returns.unique ho' ⟨9, early_one⟩
  subst this
  simp only [ObsRel, Obs.mk.injEq, List.cons.injEq, Seen.mk.injEq, heq_eq_eq,
    and_true, true_and] at rel
  exact absurd rel (by decide)

/-- Negative: `A` and `B` bound to the same slot. The entry write `B := 0`
    destroys the input, so the result is 0 where `G` gives 1. -/
theorem same_slot_one : (slotM 0 0).run 4 (mInit 0 one) = .done 0 := by
  simp only [mInit, inputVal, one]
  rfl

theorem same_slot_rejected :
    ¬ FunctionRefines countMask.machine (slotM 0 0) Program.init (mInit 0) Defined ObsRel := by
  intro h
  obtain ⟨o', ho', rel⟩ := h one ⟨1, rfl⟩ _ g_one
  have := Returns.unique ho' ⟨4, same_slot_one⟩
  subst this
  simp only [ObsRel, Obs.mk.injEq, List.cons.injEq, Seen.mk.injEq, heq_eq_eq,
    and_true, true_and] at rel
  exact absurd rel (by decide)

/-! ## B03: parallel swap against a swap through a temporary -/

namespace Swap

structure S where
  pc : Nat
  x : BitVec 32
  y : BitVec 32
  t : BitVec 32

/-- Old: one parallel assignment `(x, y) := (y, x)`. -/
abbrev parM : Machine where
  State := S
  Obs := BitVec 32 × BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, x := s.y, y := s.x }
    | _ => .done (s.x, s.y)

/-- New: `t := x; x := y; y := t`. `wrong` writes `y := x` (a sequential swap). -/
abbrev tmpM (wrong : Bool := false) : Machine where
  State := S
  Obs := BitVec 32 × BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, t := s.x }
    | 1 => .next { s with pc := 2, x := s.y }
    | 2 => .next { s with pc := 3, y := if wrong then s.x else s.t }
    | _ => .done (s.x, s.y)

def init (z : BitVec 32 × BitVec 32) : S := ⟨0, z.1, z.2, 0⟩

theorem swap_refines : FunctionRefines parM (tmpM) init init (fun _ => True) (· = ·) := by
  intro z _ o ho
  have := Returns.unique ho ⟨2, (rfl : parM.run 2 (init z) = .done (z.2, z.1))⟩
  subst this
  exact ⟨_, ⟨4, rfl⟩, rfl⟩

theorem swap_wrong_rejected :
    ¬ FunctionRefines parM (tmpM true) init init (fun _ => True) (· = ·) := by
  intro h
  obtain ⟨o', ho', e⟩ := h (1, 2) trivial _ ⟨2, (rfl : parM.run 2 (init (1, 2)) = .done (2, 1))⟩
  have := Returns.unique ho' ⟨4, (rfl : (tmpM true).run 4 (init (1, 2)) = .done (2, 2))⟩
  subst this
  exact absurd e (by decide)

end Swap

/-! ## B05/B06: partial write under a mask or a bit field -/

namespace Partial

structure S where
  pc : Nat
  x : BitVec 32
  v : BitVec 32
  m : BitVec 32

/-- Old: one masked write `x := (x & ~m) | (v & m)`. -/
abbrev oneM : Machine where
  State := S
  Obs := BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, x := (s.x &&& ~~~s.m) ||| (s.v &&& s.m) }
    | _ => .done s.x

/-- New: clear the field, then OR in the written bits. `wrong` zeroes the bits
    that are not written. -/
abbrev twoM (wrong : Bool := false) : Machine where
  State := S
  Obs := BitVec 32
  step s := match s.pc with
    | 0 => .next { s with pc := 1, x := if wrong then 0 else s.x &&& ~~~s.m }
    | 1 => .next { s with pc := 2, x := s.x ||| (s.v &&& s.m) }
    | _ => .done s.x

def init (z : BitVec 32 × BitVec 32 × BitVec 32) : S := ⟨0, z.1, z.2.1, z.2.2⟩

/-- The bits outside the mask keep the old value; the bits inside come from `v`. -/
theorem keep_unwritten (x v m : BitVec 32) :
    ((x &&& ~~~m) ||| (v &&& m)) &&& ~~~m = x &&& ~~~m ∧
    ((x &&& ~~~m) ||| (v &&& m)) &&& m = v &&& m := by
  constructor <;> (ext i; simp; cases x[i] <;> cases m[i] <;> simp)

theorem partial_refines : FunctionRefines oneM (twoM) init init (fun _ => True) (· = ·) := by
  intro z _ o ho
  have := Returns.unique ho ⟨2, rfl⟩
  subst this
  exact ⟨_, ⟨3, rfl⟩, rfl⟩

/-- B06: a bit field of `size` bits at `off` is a mask; the rule above applies. -/
def field (off size : Nat) : BitVec 32 := (BitVec.allOnes 32 >>> (32 - size)) <<< off

theorem field_keeps (x v : BitVec 32) (off size : Nat) :
    ((x &&& ~~~field off size) ||| (v &&& field off size)) &&& ~~~field off size =
      x &&& ~~~field off size :=
  (keep_unwritten x v _).1

theorem partial_wrong_rejected :
    ¬ FunctionRefines oneM (twoM true) init init (fun _ => True) (· = ·) := by
  intro h
  obtain ⟨o', ho', e⟩ := h (0xFF, 0, 0x0F) trivial _ ⟨2, rfl⟩
  have := Returns.unique ho' ⟨3, (rfl : (twoM true).run 3 (init (0xFF, 0, 0x0F)) = .done 0)⟩
  subst this
  exact absurd e (by decide)

end Partial

/-! ## B08: one side has an extra block between cut points -/

namespace Extra

structure S where
  pc : Nat
  k : BitVec 32
  acc : BitVec 32

/-- Old: one block per iteration. -/
abbrev oneM : Machine where
  State := S
  Obs := BitVec 32
  step s := if s.k = 0 then .done s.acc else .next ⟨0, s.k - 1, s.acc + s.k⟩

/-- New: the iteration is split over two blocks. -/
abbrev twoM : Machine where
  State := S
  Obs := BitVec 32
  step s := match s.pc with
    | 0 => if s.k = 0 then .done s.acc else .next ⟨1, s.k, s.acc + s.k⟩
    | _ => .next ⟨0, s.k - 1, s.acc⟩

def init (n : BitVec 32) : S := ⟨0, n, 0⟩

/-- The cut relation: the new side is at its header and the values agree. -/
def V (_ : Unit) (so sn : S) : Prop := sn.pc = 0 ∧ sn.k = so.k ∧ sn.acc = so.acc

theorem cuts : CutObligation oneM twoM V (fun _ => 0) (· = ·) := by
  rintro _ ⟨pco, ko, acco⟩ ⟨pcn, kn, accn⟩ ⟨hp, hk, ha⟩ n o hn
  simp only at hp hk ha
  subst hp hk ha
  by_cases h0 : kn = 0
  · have h0' : kn = 0#32 := h0
    have := Returns.unique ⟨n, hn⟩ (Returns.of_step (M := oneM) (s := ⟨pco, kn, accn⟩)
      (o := accn) (by simp [oneM, h0']))
    exact .inl ⟨accn, Returns.of_step (by simp [twoM, h0]), this⟩
  · have h0' : ¬kn = 0#32 := h0
    refine .inr (.inl ⟨1, ⟨0, kn - 1, accn + kn⟩, ⟨0, kn - 1, accn + kn⟩, (), Nat.one_pos,
      by rw [run_one]; simp [oneM, h0'], ⟨2, by simp [run_succ, twoM, h0']⟩, rfl, rfl, rfl⟩)

theorem extra_refines : FunctionRefines oneM twoM init init (fun _ => True) (· = ·) :=
  functionRefines_of_cuts (fun _ _ => ⟨(), rfl, rfl, rfl⟩) cuts

end Extra

end RegionMutableSlotsTest

#print axioms RegionMutableSlotsTest.count_mask_slots
#print axioms RegionMutableSlotsTest.count_mask_slots_AB
#print axioms RegionMutableSlotsTest.count_mask_slots_BA
#print axioms RegionMutableSlotsTest.early_rejected
#print axioms RegionMutableSlotsTest.same_slot_rejected
#print axioms RegionMutableSlotsTest.Swap.swap_refines
#print axioms RegionMutableSlotsTest.Swap.swap_wrong_rejected
#print axioms RegionMutableSlotsTest.Partial.partial_refines
#print axioms RegionMutableSlotsTest.Partial.keep_unwritten
#print axioms RegionMutableSlotsTest.Partial.partial_wrong_rejected
#print axioms RegionMutableSlotsTest.Extra.extra_refines
