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
  deriving DecidableEq, Repr

def Flags.inter (F G : Flags) : Flags :=
  ⟨F.contract && G.contract, F.reassoc && G.reassoc, F.arcp && G.arcp, F.afn && G.afn⟩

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

/-- One permitted rewrite. The first instruction stays, because it can have other uses. -/
inductive Step (obs : List (Nat × Nat)) : Flagged → Flagged → Prop where
  /-- `a * b + c` with one rounding. The pin does not name the rounding of a fused operation in bf16. -/
  | contract {pre mid post A : Flagged} {f : FPFormat} {m a b c d t u v : Nat} {F G : Flags}
    (at_ : A = pre ++ (.arith .mul f m a b t, F) :: (mid ++ (.arith .add f d m c u, G) :: post))
    (format : f ∈ [FPFormat.half, .single, .double]) (all : F.contract = true ∧ G.contract = true)
    (same : m ≠ a ∧ m ≠ b ∧ keeps mid [(f.width, a), (f.width, b), (f.width, m)] = true)
    (new : fresh obs A (f.coins, v) = true) :
    Step obs A (pre ++ (.arith .mul f m a b t, F) :: (mid ++ (.fused .fma f d a b c v, F.inter G) :: post))
  /-- `(a + b) + c` to `a + (b + c)`. -/
  | reassoc {pre mid post A : Flagged} {f : FPFormat} {s a b c d s' t u v v' : Nat} {F G : Flags}
    (at_ : A = pre ++ (.arith .add f s a b t, F) :: (mid ++ (.arith .add f d s c u, G) :: post))
    (format : f ∈ FPFormat.all) (all : F.reassoc = true ∧ G.reassoc = true)
    (same : s ≠ a ∧ s ≠ b ∧ keeps mid [(f.width, a), (f.width, b), (f.width, s)] = true)
    (new : fresh obs A (f.width, s') = true ∧ fresh obs A (f.coins, v) = true ∧ fresh obs A (f.coins, v') = true) :
    Step obs A (pre ++ (.arith .add f s a b t, F) ::
      (mid ++ (.arith .add f s' b c v, F.inter G) :: (.arith .add f d a s' v', F.inter G) :: post))
  /-- `a / b` to `a * (1 / b)`. -/
  | reciprocal {pre post A : Flagged} {f : FPFormat} {a b d k q t v v' : Nat} {F : Flags}
    (at_ : A = pre ++ (.arith .div f d a b t, F) :: post)
    (format : f ∈ FPFormat.all) (all : F.arcp = true) (ne : k ≠ q)
    (new : fresh obs A (f.width, k) = true ∧ fresh obs A (f.width, q) = true ∧ fresh obs A (f.coins, v) = true ∧
      fresh obs A (f.coins, v') = true) :
    Step obs A (pre ++ (.base (.det ⟨f.width, k, .lit (BitVec.ofNat f.width f.oneBits)⟩), {}) ::
      (.arith .div f q k b v, F) :: (.arith .mul f d a q v', F) :: post)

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

theorem Step.not_idle {obs : List (Nat × Nat)} {A B : Flagged} (h : Step obs A B) : idle A = false := by
  cases h with
  | contract at_ _ all => subst at_; rw [idle, pairs_of all.1 all.2 rfl rfl, Bool.not_true, Bool.and_false]
  | reassoc at_ _ all => subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [all.1])
  | reciprocal at_ _ all => subst at_; exact Licence.not_idle (List.mem_append_right _ (.head _)) (by simp [all, quotient])

theorem Steps.of_idle {obs : List (Nat × Nat)} {A B : Flagged} (h : Steps obs A B) (i : idle A = true) : B = A := by
  cases h with
  | refl => rfl
  | step s _ => rw [s.not_idle] at i; cases i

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
