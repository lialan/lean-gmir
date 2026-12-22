import GMIR.Facts
import GMIR.FPBlock

/-!
The rewrite flags `contract`, `reassoc`, `arcp` and `afn` (Phase 2.9, C2, 29C11 to 29C15).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Rewrite-based flags". A rewrite flag changes no
result. It permits another expression, and "it is necessary that all of the instructions have the necessary
rewrite-based flag present on them". The new instructions have the intersection of the flags.

`Step` has the rewrites that the text states with their exact form:

* `contract`: `a * b + c` becomes a fused operation. Both instructions need `contract`.
* `reassoc`: `(a + b) + c` becomes `a + (b + c)`. Both instructions need `reassoc`.
* `arcp`: `a / b` becomes `a * (1 / b)`.

**Value flags on a rewritten instruction.** `nnan` and `ninf` are poison conditions of the ORIGINAL instruction. The
text of the pin: "Whether or not a flag like `nnan` is present on any or all of the rewritten instructions is based on
whether or not it is possible for said instruction to have a NaN input or output, given the original flags." The new
expression can give a NaN or an infinity where the original one gives a number: +0 / 2^-149 is +0, and
+0 * (1 / 2^-149) is a NaN. So the tests of the import must not read the new value. An instruction with such tests has
the mark `checked`. Its rewrite (`Put.guarded`) keeps the instruction and its tests, and only the last G_SELECT returns
the new value. The result is then poison exactly if the original result was poison.

No rule exists for `afn`, because no text of the pin gives an accuracy. There is also no rule for the other
"algebraically equivalent transformations" of `reassoc`. Thus there are two claims, and a gap between them:

* `Permitted`: some rewrites of the old function, then an ordinary refinement. No flag of the new function permits more.
* `Forbidden`: the old function has no flag that permits something (`idle`), and the new function is wrong.

A pair with neither claim gets no verdict. `idle` is conservative: it is false for each `reassoc` and each `afn`.

WAITS FOR 2.6 C2: a production verdict, and functions with more than one block.
-/

namespace GMIR.Licence
open RegionCore

/-- The rewrite flags of one instruction. -/
structure Flags where
  contract : Bool := false
  reassoc : Bool := false
  arcp : Bool := false
  afn : Bool := false
  /-- Not a permission: the instruction also has a value flag, so tests of the import read its result. -/
  checked : Bool := false
  deriving DecidableEq, Repr

/-- The flags of a new instruction. No value flag moves to it, so it is not `checked`. -/
def Flags.inter (F G : Flags) : Flags :=
  ⟨F.contract && G.contract, F.reassoc && G.reassoc, F.arcp && G.arcp, F.afn && G.afn, false⟩

/-- The instructions of a function with one block, each one with its flags. -/
abbrev Flagged := List (FPInst × Flags)

def erase (A : Flagged) : List FPInst := A.map Prod.fst

/-! ## Registers -/

/-- The registers that a floating-point site reads. -/
def uses : FPInst → List (Nat × Nat)
  | .base _ => []
  | .cast a _ _ src _ | .castIn _ _ a _ _ src _ => [(a.width, src)]
  | .canonIn _ _ f _ src _ => [(f.width, src)]
  | .canon f _ src _ | .root f _ src _ | .flip f _ src _ => [(f.width, src)]
  | .arith _ f _ a b _ | .extreme _ f _ a b _ => [(f.width, a), (f.width, b)]
  | .fused _ f _ a b c _ => [(f.width, a), (f.width, b), (f.width, c)]

/-- The instruction does not read or write the register. A choice site of 2.6 has no reading here. -/
def clear (r : Nat × Nat) : FPInst → Bool
  | .base (.det i) => i.clear [r]
  | .base _ => false
  | i => !decide (r ∈ i.defs) && !decide (r ∈ uses i)

/-- A new register: no instruction and no observation has it. -/
def fresh (obs : List (Nat × Nat)) (A : Flagged) (r : Nat × Nat) : Bool :=
  !decide (r ∈ obs) && A.all fun x => clear r x.1

/-- The instructions write none of the registers. -/
def keeps (A : Flagged) (rs : List (Nat × Nat)) : Bool := A.all fun x => x.1.defs.all fun d => !decide (d ∈ rs)

/-! ## Rewrites -/

/-- The last instruction of a value flag: register `r` is `d`, or poison if the condition `g` is poison. -/
def select (w r g d : Nat) : FPInst × Flags := (.base (.det ⟨w, r, .select (.input g) (.input d) (.input d)⟩), {})

/-- After `mid`, register `x` stands for the value that `m` had before it. The value can go through the tests of a value
    flag, or through the choice of `nsz`, which includes the sign of `m`. -/
inductive Link (f : FPFormat) : Nat → Flagged → Nat → Prop where
  | here {m : Nat} {mid : Flagged} (same : keeps mid [(f.width, m)] = true) : Link f m mid m
  | select {m y g x : Nat} {chk mid : Flagged} (same : keeps chk [(f.width, m)] = true) (rest : Link f y mid x) :
    Link f m (chk ++ select f.width y g m :: mid) x
  | flip {m y t x : Nat} {chk mid : Flagged} (same : keeps chk [(f.width, m)] = true) (rest : Link f y mid x) :
    Link f m (chk ++ (.flip f y m t, {}) :: mid) x

/-- The instructions `new r` write a permitted value of `old` to register `r`. `old` writes register `d`. -/
inductive Put (obs : List (Nat × Nat)) (A : Flagged) (w d : Nat) (old : FPInst × Flags) (new : Nat → Flagged) :
    Flagged → Flagged → Prop where
  /-- No test reads the value, so the new instructions replace the old one. -/
  | plain {post : Flagged} (free : old.2.checked = false) : Put obs A w d old new (old :: post) (new d ++ post)
  /-- The old instruction stays for its tests `chk`. Only the result of the tests has the new value. -/
  | guarded {chk post : Flagged} {r g e : Nat} (has : old.2.checked = true) (same : keeps chk [(w, d)] = true)
    (unused : fresh obs A (w, e) = true) :
    Put obs A w d old new (old :: (chk ++ select w r g d :: post)) (new e ++ old :: (chk ++ select w r g e :: post))

/-- One permitted rewrite. The first instruction stays, because it can have other uses. -/
inductive Step (obs : List (Nat × Nat)) : Flagged → Flagged → Prop where
  /-- `a * b + c` with one rounding. The pin does not name the rounding of a fused operation in bf16. -/
  | contract {pre mid tail tail' A : Flagged} {f : FPFormat} {m a b c d x t u v : Nat} {F G : Flags}
    (at_ : A = pre ++ (.arith .mul f m a b t, F) :: (mid ++ tail))
    (put : Put obs A f.width d (.arith .add f d x c u, G) (fun r => [(.fused .fma f r a b c v, F.inter G)]) tail tail')
    (format : f ∈ [FPFormat.half, .single, .double]) (all : F.contract = true ∧ G.contract = true)
    (same : m ≠ a ∧ m ≠ b ∧ keeps mid [(f.width, a), (f.width, b)] = true) (link : Link f m mid x)
    (new : fresh obs A (f.coins, v) = true) :
    Step obs A (pre ++ (.arith .mul f m a b t, F) :: (mid ++ tail'))
  /-- `(a + b) + c` to `a + (b + c)`. -/
  | reassoc {pre mid tail tail' A : Flagged} {f : FPFormat} {s a b c d x s' t u v v' : Nat} {F G : Flags}
    (at_ : A = pre ++ (.arith .add f s a b t, F) :: (mid ++ tail))
    (put : Put obs A f.width d (.arith .add f d x c u, G)
      (fun r => [(.arith .add f s' b c v, F.inter G), (.arith .add f r a s' v', F.inter G)]) tail tail')
    (format : f ∈ FPFormat.all) (all : F.reassoc = true ∧ G.reassoc = true)
    (same : s ≠ a ∧ s ≠ b ∧ keeps mid [(f.width, a), (f.width, b)] = true) (link : Link f s mid x)
    (new : fresh obs A (f.width, s') = true ∧ fresh obs A (f.coins, v) = true ∧ fresh obs A (f.coins, v') = true) :
    Step obs A (pre ++ (.arith .add f s a b t, F) :: (mid ++ tail'))
  /-- `a / b` to `a * (1 / b)`. -/
  | reciprocal {pre tail tail' A : Flagged} {f : FPFormat} {a b d k q t v v' : Nat} {F : Flags}
    (at_ : A = pre ++ tail)
    (put : Put obs A f.width d (.arith .div f d a b t, F)
      (fun r => [(.base (.det ⟨f.width, k, .lit (BitVec.ofNat f.width f.oneBits)⟩), {}),
        (.arith .div f q k b v, F.inter F), (.arith .mul f r a q v', F.inter F)]) tail tail')
    (format : f ∈ FPFormat.all) (all : F.arcp = true) (ne : k ≠ q)
    (new : fresh obs A (f.width, k) = true ∧ fresh obs A (f.width, q) = true ∧ fresh obs A (f.coins, v) = true ∧
      fresh obs A (f.coins, v') = true) :
    Step obs A (pre ++ tail')

inductive Steps (obs : List (Nat × Nat)) : Flagged → Flagged → Prop where
  | refl (A : Flagged) : Steps obs A A
  | step {A B C : Flagged} : Step obs A B → Steps obs B C → Steps obs A C

/-! ## Functions without a permission -/

def product : FPInst → Bool
  | .arith .mul .. | .fused .. => true
  | _ => false
def sum : FPInst → Bool
  | .arith .add .. | .arith .sub .. | .fused .. => true
  | _ => false
def quotient : FPInst → Bool
  | .arith .div .. => true
  | _ => false

def marked (A : Flagged) : Flagged := A.filter fun x => x.2.contract

/-- Two instructions with `contract` that one operation could replace. -/
def pairs (A : Flagged) : Bool :=
  decide (2 ≤ (marked A).length) && (marked A).any (fun x => product x.1) && (marked A).any (fun x => sum x.1)

/-- No flag permits anything. `contract` needs a product and a sum, and `arcp` needs a division. -/
def idle (A : Flagged) : Bool :=
  A.all (fun x => !x.2.reassoc && !x.2.afn && !(x.2.arcp && quotient x.1)) && !pairs A

theorem pairs_of {pre mid post : Flagged} {x y : FPInst × Flags} (hx : x.2.contract = true) (hy : y.2.contract = true)
    (p : product x.1 = true) (s : sum y.1 = true) : pairs (pre ++ x :: (mid ++ y :: post)) = true := by
  have e : marked (pre ++ x :: (mid ++ y :: post)) = marked pre ++ x :: (marked mid ++ y :: marked post) := by
    simp only [marked, List.filter_append, List.filter_cons, hx, hy, ite_true]
  simp only [pairs, e, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨⟨by simp only [List.length_append, List.length_cons]; omega, x, by simp, p⟩, y, by simp, s⟩

theorem not_idle {A : Flagged} {x : FPInst × Flags} (mem : x ∈ A)
    (bad : (!x.2.reassoc && !x.2.afn && !(x.2.arcp && quotient x.1)) = false) : idle A = false := by
  have : A.all (fun x => !x.2.reassoc && !x.2.afn && !(x.2.arcp && quotient x.1)) = false :=
    List.all_eq_false.2 ⟨x, mem, by rw [bad]; decide⟩
  rw [idle, this, Bool.false_and]

theorem Put.head {obs : List (Nat × Nat)} {A tail tail' : Flagged} {w d : Nat} {old : FPInst × Flags}
    {new : Nat → Flagged} (h : Put obs A w d old new tail tail') : ∃ post, tail = old :: post := by
  cases h with
  | plain => exact ⟨_, rfl⟩
  | guarded => exact ⟨_, rfl⟩

theorem Step.not_idle {obs : List (Nat × Nat)} {A B : Flagged} (h : Step obs A B) : idle A = false := by
  cases h with
  | contract at_ put _ all =>
    obtain ⟨_, rfl⟩ := put.head
    subst at_; rw [idle, pairs_of all.1 all.2 rfl rfl, Bool.not_true, Bool.and_false]
  | reassoc at_ put _ all =>
    subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [all.1])
  | reciprocal at_ put _ all =>
    obtain ⟨_, rfl⟩ := put.head
    subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [all, quotient])

theorem Steps.of_idle {obs : List (Nat × Nat)} {A B : Flagged} (h : Steps obs A B) (i : idle A = true) : B = A := by
  cases h with
  | refl => rfl
  | step s _ => rw [s.not_idle] at i; cases i

/-! ## The tests of a value flag -/

theorem Put.checked {obs : List (Nat × Nat)} {A tail tail' : Flagged} {w d : Nat} {old : FPInst × Flags}
    {new : Nat → Flagged} (h : Put obs A w d old new tail tail') {x : FPInst × Flags} (c : x.2.checked = true)
    (mem : x ∈ tail) : x ∈ tail' := by
  cases h with
  | plain free =>
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [free] at c; cases c
    · exact List.mem_append_right _ mem
  | guarded =>
    have other {r g e : Nat} : x ≠ select w r g e := by rintro rfl; cases c
    simp only [List.mem_cons, List.mem_append, other, false_or] at mem ⊢
    exact .inr mem

/-- No rewrite removes or changes an instruction that has a value flag. Its tests thus read the original result. -/
theorem Step.checked {obs : List (Nat × Nat)} {A B : Flagged} (h : Step obs A B) {x : FPInst × Flags}
    (c : x.2.checked = true) (mem : x ∈ A) : x ∈ B := by
  cases h with
  | contract at_ put =>
    subst at_
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right (.imp_right (.imp_right (put.checked c)))
  | reassoc at_ put =>
    subst at_
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    exact mem.imp_right (.imp_right (.imp_right (put.checked c)))
  | reciprocal at_ put =>
    subst at_
    simp only [List.mem_append] at mem ⊢
    exact mem.imp_right (put.checked c)

theorem Steps.checked {obs : List (Nat × Nat)} {A B : Flagged} (h : Steps obs A B) {x : FPInst × Flags}
    (c : x.2.checked = true) (mem : x ∈ A) : x ∈ B := by
  induction h with
  | refl => exact mem
  | step s _ ih => exact ih (s.checked c mem)

/-! ## Claims -/

/-- The flags of the old function permit the new function. -/
def Permitted (tag : String) (obs : List (Nat × Nat)) (A B : Flagged) : Prop :=
  idle B = true ∧ ∃ P, Steps obs A P ∧ (oneBlock tag obs (erase P)).Refines (oneBlock tag obs (erase B))

/-- The flags of the old function permit nothing, and a function that the new flags permit is wrong. -/
def Forbidden (tag : String) (obs : List (Nat × Nat)) (A B : Flagged) : Prop :=
  idle A = true ∧ ∃ P, Steps obs B P ∧ (oneBlock tag obs (erase A)).Refuted (oneBlock tag obs (erase P))

theorem Permitted.not_forbidden {tag : String} {obs : List (Nat × Nat)} {A B : Flagged} (h : Permitted tag obs A B) :
    ¬ Forbidden tag obs A B := by
  rintro ⟨ia, Q, sb, no⟩
  obtain ⟨ib, P, sa, yes⟩ := h
  rw [sa.of_idle ia] at yes
  rw [sb.of_idle ib] at no
  exact no.not_refines yes

/-- A flag is not an obligation: the same operations are permitted without a flag that permits more. -/
theorem Permitted.ignore (tag : String) (obs : List (Nat × Nat)) {A B : Flagged} (same : erase A = erase B)
    (i : idle B = true) : Permitted tag obs A B :=
  ⟨i, A, .refl A, by rw [same]; exact fun _ => ChoiceProgram.Refines.refl _⟩

end GMIR.Licence
