import GMIR.Reassoc

/-!
The permitted rewrites of a function.

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Rewrite-based flags": "it is necessary that all of the
instructions have the necessary rewrite-based flag present on them, and the rewritten instructions will generally have the
intersection of the flags present on the input instruction".

`Licensed flags P old new` is the statement of an answer that needs fast-math flags. `old` is the original function: its
instructions, and a mark with the rewrite flags of each instruction (GMIR/FPFlag.lean). It has no other expression. The
statement is: there is an extension `A` of `old`, and `new` refines `A`.

`Extends flags obs old A` says that `A` has the instructions of `old` and some more:

* A site is a G_SELECT between a second expression and the value of an instruction of `old`. Its condition is a new `pick 1`.
* The flag of the site permits the second expression (`Permitted`). Lean reads the two expressions from the instructions of
  `A`. Each register of `A` has one definition, and it is before each use (`ordered`). So a register is one value.
* Without the sites and the new instructions, `A` is `old` (`original`). No instruction of `old` reads a new register, except
  through a site, and a new instruction has no undefined behavior.
* `flags` has the flags of the sites and no other one.

| Flag | First expression | Second expression |
|---|---|---|
| `contract` | `x * y + z`, `x * y - z`, `z - x * y` | `fma(x, y, z)`, `fma(x, y, -z)`, `fma(-x, y, z)` |
| `arcp` | `x / y` | `x * (1 / y)` |
| `arcp` | `x * (1 / y)` | `x / y` |
| `reassoc` | a sum or a product | each expression that `Reassoc.Steps` permits. To move a negation into or out of a sum, each instruction needs `nsz` |

Each instruction of the first expression has the flag. A new instruction has a rewrite flag, or `nsz`, only if each instruction
of the first expression has it. `nnan` and `ninf` are stricter, because a new result between the instructions can be a NaN or
infinite: see `fused`, `reciprocal`, `quotient` and `regrouped`.
-/

namespace GMIR.Permit
open RegionCore GMIR.Reassoc

/-! ## The expression that defines a register

The functions in this section read an expression from the instructions. A part that a reader does not use must not be able to
change a value. Each reader states which parts these are, and why this is correct.
-/

/-- The instruction that defines the register. `ordered` shows that there is only one. -/
def defOf (A : List FPInst) (w r : Nat) : Option FPInst := A.find? (·.def == (w, r))

/-- The register that the value comes from through copies, and true if there is a `flip` on the way. A copy has no other part than
its operand. A `flip` is the flag `nsz` on an operand: it can change the sign of a zero. Its format is not used, because the
zeros of the two formats with 16 bits have the same bits. -/
def source (A : List FPInst) (w : Nat) : Nat → Nat → Nat × Bool
  | 0, r => (r, false)
  | fuel + 1, r => match defOf A w r with
    | some (.base (.det ⟨_, _, .input x⟩)) => source A w fuel x
    | some (.mark (.flip _) _ x) => ((source A w fuel x).1, true)
    | _ => (r, false)

/-- `base` and `same` do not see a `flip`. Each user has its own condition for `flipped`:
* `first`: the first expression of a site has no `flip`.
* `Permitted`: the two expressions of a site have no `flip`.
* The operands of a new instruction (`Node.inherits`): a `flip` needs `nsz` on each old instruction.
* The operands of an old instruction: a `flip` gives the old function more results. So the new expression can be without it.
* `negates`: the operand of the negation has no `flip`.
* `constant`: a `flip` changes only a zero. The users compare with 1, or need a normal reciprocal.
* The tests of `nnan` and `ninf`: the sign of a zero does not change the result of a permitted test (`Node.testsOK`). -/
def base (A : List FPInst) (w r : Nat) : Nat := (source A w A.length r).1
def flipped (A : List FPInst) (w r : Nat) : Bool := (source A w A.length r).2
def same (A : List FPInst) (w a b : Nat) : Bool := base A w a == base A w b

/-- The first expression of a site. `S` has the registers of the sites. The condition and the second expression are not used: each
site has its own proof that its flag permits the second expression in place of the first one. If the first expression has a
`flip`, the result is the site, and then `nodeOf` has no instruction. -/
def first (A : List FPInst) (S : List (Nat × Nat)) (w : Nat) : Nat → Nat → Nat
  | 0, r => base A w r
  | fuel + 1, r =>
    let r := base A w r
    if S.contains (w, r) then match defOf A w r with
      | some (.base (.det ⟨_, _, .select _ _ (.input y)⟩)) => if flipped A w y then r else first A S w fuel y
      | _ => r
    else r

inductive Operation where
  | arith (op : FPArithOp)
  | fma
  deriving DecidableEq

def Operation.key : Operation → String
  | .arith op => op.key
  | .fma => "G_FMA"

/-- One instruction with rewrite flags. -/
structure Node where
  op : Operation
  f : FPFormat
  /-- The input mode and the output mode, if the function does not have the default ones. -/
  mode : Option (Flush × Flush)
  flags : List FPPermit
  /-- The tests of `nnan` and `ninf`: a width, a class mask and a register. -/
  tests : List (Nat × Nat × Nat)
  args : List Nat
  /-- The result before the tests. -/
  value : Nat

/-- The tests, and the register that they return. An expression of another form has no register. `FPBits.classify` selects the
format from the width, see `nodeOf`. -/
def testsOf : Expr n → List (Nat × Nat × Nat) × Option Nat
  | .requireBit (.fpClass (n := k) m (.input r)) e => ((k, m, r) :: (testsOf e).1, (testsOf e).2)
  | .input x => ([], some x)
  | _ => ([], none)

/-- The operation, its format, its modes and its operands. An operation with modes has three operands (GMIR/FPWide.lean). For an
arithmetic operation the third one has no use as a number, but the result is poison if it is poison. So it must be the first
operand again. -/
def operationOf : FPInst → Option (Operation × FPFormat × Option (Flush × Flush) × List Nat)
  | .arith op f _ a b => some (.arith op, f, none, [a, b])
  | .wide (.fma f) _ a b c => some (.fma, f, none, [a, b, c])
  | .wide (.moded i o (.arith op) f) _ a b c => if c == a then some (.arith op, f, some (i, o), [a, b]) else none
  | .wide (.moded i o .fma f) _ a b c => some (.fma, f, some (i, o), [a, b, c])
  | _ => none

/-- The instruction that gives the value of `r`: the operation, the tests of `nnan` and `ninf`, and the mark with the rewrite flags.
The name and the format of the mark must be the ones of the operation. A test of 16 bits uses the format `f16`, so an
operation of `bf16` has no tests. A `flip` on `r` itself is not visible here, see `base`. -/
def nodeOf (A : List FPInst) (S : List (Nat × Nat)) (w r : Nat) : Option Node :=
  match defOf A w (first A S w A.length r) with
  | some (.mark (.hole L g) _ s) =>
    let (tests, value) := match defOf A w s with
      | some (.base (.det ⟨_, _, .requireBit c e⟩)) => testsOf (.requireBit c e)
      | _ => ([], some s)
    value.bind fun v => (defOf A w v).bind fun i => (operationOf i).bind fun (op, f, mode, args) =>
      if L.op == op.key && g == f && f.width == w && (tests.isEmpty || f != .bfloat) then some ⟨op, f, mode, L.flags, tests, args, v⟩ else none
  | _ => none

namespace Node

def has (n : Node) (p : FPPermit) : Bool := n.flags.contains p

/-- The operands and the result. -/
def tested (n : Node) : List Nat := n.value :: n.args

/-- Each operand and the result have a test that excludes the classes of `mask`. A test can read the operand before a `flip`. -/
def excludes (A : List FPInst) (n : Node) (mask : Nat) : Bool :=
  n.tested.all fun r => n.tests.any fun t => t.1 == n.f.width && same A n.f.width t.2.2 r && t.2.1 &&& mask == 0

/-- The bits 0 and 1 of a class mask are the NaNs. -/
def nnan (A : List FPInst) (n : Node) : Bool := n.excludes A 3

/-- The bits 2 and 9 are the infinities. -/
def ninf (A : List FPInst) (n : Node) : Bool := n.excludes A 516

def nsz (A : List FPInst) (n : Node) : Bool := n.args.all (flipped A n.f.width)

/-- The tests of the instruction are the ones of `nnan` and `ninf`, and only of the ones that are permitted here. -/
def testsOK (A : List FPInst) (n : Node) (nnan ninf : Bool) : Bool :=
  n.tests.all fun t => t.1 == n.f.width && n.tested.any (same A n.f.width t.2.2) && t.2.1 ||| 519 == 1023 &&
    (nnan || t.2.1 &&& 3 == 3) && (ninf || t.2.1 &&& 516 == 516)

/-- The new instruction `n` has the format and the mode of the old instructions, and only their common rewrite flags. -/
def inherits (A : List FPInst) (n : Node) (old : List Node) (nnan ninf nsz : Bool) : Bool :=
  old.all (fun o => o.f == n.f && o.mode == n.mode && n.flags.all o.has) && n.testsOK A nnan ninf &&
    (nsz || !n.args.any (flipped A n.f.width))

end Node

/-! ## `contract` -/

/-- `a` is the negation of `b`. -/
def negates (A : List FPInst) (w a b : Nat) : Bool :=
  match defOf A w (base A w a) with
  | some (.base (.det ⟨_, _, .fpSign true (.input x)⟩)) => same A w x b && !flipped A w x
  | _ => false

/-- The product is the operand `k` of the sum `n`, and `x` is the fused operation. The fused result can be infinite if the two
separate results are finite, so it has no `ninf`. The two factors can have each order, because `G_FMUL` is commutative
(GMIR/Commute.lean). -/
def fused (A : List FPInst) (S : List (Nat × Nat)) (w : Nat) (n x : Node) (k : Bool) : Bool :=
  match n.args with
  | [a, b] => match nodeOf A S w (if k then b else a) with
    | some m => match m.args, x.args with
      | [u, v], [p, q, r] =>
        let z := if k then a else b
        let factors := fun u v => same A w q v && match n.op with
          | .arith .add => same A w p u && same A w r z
          | .arith .sub => if k then negates A w p u && same A w r z else same A w p u && negates A w r z
          | _ => false
        n.has .contract && m.has .contract && m.op == .arith .mul && x.op == .fma && (factors u v || factors v u) &&
        x.inherits A [n, m] (n.nnan A && m.nnan A) false (n.nsz A && m.nsz A)
      | _, _ => false
    | none => false
  | _ => false

/-! ## `arcp` -/

/-- The bits of a register that is a constant. -/
def constant (A : List FPInst) (w r : Nat) : Option Nat :=
  match defOf A w (base A w r) with
  | some (.base (.det ⟨_, _, .lit x⟩)) => some x.toNat
  | _ => none

/-- The bits of the number 1. -/
def oneBits (f : FPFormat) : Nat := (2 ^ (f.width - f.frac - 2) - 1) * 2 ^ f.frac

/-- The magnitude of the reciprocal, if the divisor is a constant and the reciprocal is a normal number. -/
def normalInverse (A : List FPInst) (f : FPFormat) (r : Nat) : Option Nat :=
  (constant A f.width r).bind fun c => (f.arithExact .div (oneBits f) c).bind fun q =>
    let m := q % 2 ^ (f.width - 1)
    if 2 ^ f.frac ≤ m ∧ m < f.inf 0 then some m else none

/-- From `a / b` to `a * (1 / b)`. Zero times an infinite reciprocal is a NaN. So the product has `nnan` and `nsz` only if the
reciprocal is a normal constant, and `ninf` only if it is not larger than 1 also. The reciprocal can be infinite. -/
def reciprocal (A : List FPInst) (S : List (Nat × Nat)) (w : Nat) (n x : Node) : Bool :=
  match n.args, x.args with
  | [a, b], [p, q] => match nodeOf A S w q with
    | some i => match i.args with
      | [u, v] =>
        let normal := normalInverse A n.f b
        n.has .arcp && n.op == .arith .div && x.op == .arith .mul && i.op == .arith .div && same A w p a &&
        constant A w u == some (oneBits n.f) && same A w v b &&
        i.inherits A [n] (n.nnan A) false (n.nsz A) &&
        x.inherits A [n] (n.nnan A && normal.isSome) (n.ninf A && normal.any (· ≤ oneBits n.f)) (n.nsz A && normal.isSome)
      | _ => false
    | none => false
  | _, _ => false

/-- From `a * (1 / b)` to `a / b`. The reciprocal is the operand `k` of the product. -/
def quotient (A : List FPInst) (S : List (Nat × Nat)) (w : Nat) (n x : Node) (k : Bool) : Bool :=
  match n.args, x.args with
  | [a, b], [p, q] => match nodeOf A S w (if k then b else a) with
    | some i => match i.args with
      | [u, v] =>
        n.has .arcp && i.has .arcp && n.op == .arith .mul && i.op == .arith .div && x.op == .arith .div &&
        constant A w u == some (oneBits n.f) && same A w p (if k then a else b) && same A w q v &&
        x.inherits A [n, i] (n.nnan A && i.nnan A) false (n.nsz A && i.nsz A)
      | _ => false
    | none => false
  | _, _ => false

/-! ## `reassoc` -/

/-- The operation belongs to a sum, or to a product. -/
def fits (sum : Bool) : Operation → Bool
  | .arith .add | .arith .sub => sum
  | .arith .mul => !sum
  | _ => false

/-- The expression of `r` in the largest chain of one kind in which each instruction has the flag, and the instructions. -/
def read (A : List FPInst) (S : List (Nat × Nat)) (w : Nat) (sum : Bool) : Nat → Nat → Reassoc.Term × List Node
  | 0, r => (.leaf (base A w r), [])
  | fuel + 1, r => match nodeOf A S w r with
    | some n => match n.args with
      | [a, b] =>
        if n.has .reassoc && fits sum n.op then
          let (a, xs) := read A S w sum fuel a
          let (b, ys) := read A S w sum fuel b
          (match n.op with | .arith .sub => .add a (.neg b) | .arith .mul => .mul a b | _ => .add a b, n :: xs ++ ys)
        else (.leaf (base A w r), [])
      | _ => (.leaf (base A w r), [])
    | none => (.leaf (base A w r), [])

/-- A new sum can be infinite or a NaN if the old ones are finite. So a new instruction has no `nnan` and no `ninf`. -/
def regrouped (A : List FPInst) (old new : List Node) : Bool :=
  !old.isEmpty && new.all fun n => n.inherits A old false false (old.all (Node.nsz A))

/-! ## Sites -/

/-- What an instruction of the extension is. -/
inductive Act where
  /-- An instruction of the original function. -/
  | keep
  /-- A new instruction. -/
  | new
  /-- A G_SELECT between two expressions. If `outer` is false, only new instructions and sites read it. -/
  | site (flag : FPPermit) (outer : Bool)
  deriving DecidableEq

/-- The flag permits the expression `x` for the value `y`, if none of them has a free sign of a zero. -/
def Rewrites (A : List FPInst) (S : List (Nat × Nat)) (w x y : Nat) : FPPermit → Prop
  | .contract => ∃ n z, nodeOf A S w y = some n ∧ nodeOf A S w x = some z ∧ ∃ k, fused A S w n z k = true
  | .arcp => ∃ n z, nodeOf A S w y = some n ∧ nodeOf A S w x = some z ∧
      (reciprocal A S w n z = true ∨ ∃ k, quotient A S w n z k = true)
  | .reassoc => ∃ sum, Steps ((read A S w sum A.length y).2.all (Node.nsz A)) (read A S w sum A.length y).1
        (read A S w sum A.length x).1 ∧
      regrouped A (read A S w sum A.length y).2 (read A S w sum A.length x).2 = true
  | .afn => False

/-- The flag permits the expression `x` for the value `y`. The flag `nsz` changes the sign of a zero only for the operands of an
instruction, and not for its result. -/
def Permitted (A : List FPInst) (S : List (Nat × Nat)) (w x y : Nat) (p : FPPermit) : Prop :=
  flipped A w x = false ∧ flipped A w y = false ∧ Rewrites A S w x y p

def rewrites (A : List FPInst) (S : List (Nat × Nat)) (w x y : Nat) (p : FPPermit) : Bool :=
  let regroups := fun sum => sameLeaves ((read A S w sum A.length y).2.all (Node.nsz A)) sum (read A S w sum A.length y).1
      (read A S w sum A.length x).1 &&
    regrouped A (read A S w sum A.length y).2 (read A S w sum A.length x).2
  match p, nodeOf A S w y, nodeOf A S w x with
  | .contract, some n, some z => fused A S w n z false || fused A S w n z true
  | .arcp, some n, some z => reciprocal A S w n z || quotient A S w n z true || quotient A S w n z false
  | .reassoc, _, _ => regroups true || regroups false
  | _, _, _ => false

def permits (A : List FPInst) (S : List (Nat × Nat)) (w x y : Nat) (p : FPPermit) : Bool :=
  !flipped A w x && !flipped A w y && rewrites A S w x y p

theorem rewrites_sound {A : List FPInst} {S : List (Nat × Nat)} {w x y : Nat} {p : FPPermit}
    (h : rewrites A S w x y p = true) : Rewrites A S w x y p := by
  unfold rewrites at h
  dsimp only at h
  split at h
  · next n z hn hz =>
    simp only [Bool.or_eq_true] at h
    exact ⟨n, z, hn, hz, h.elim (⟨_, ·⟩) (⟨_, ·⟩)⟩
  · next n z hn hz =>
    simp only [Bool.or_eq_true] at h
    exact ⟨n, z, hn, hz, h.elim (·.imp id (⟨_, ·⟩)) (.inr ⟨_, ·⟩)⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => ⟨_, sameLeaves_steps h.1, h.2⟩) (fun h => ⟨_, sameLeaves_steps h.1, h.2⟩)
  · cases h

theorem permits_sound {A : List FPInst} {S : List (Nat × Nat)} {w x y : Nat} {p : FPPermit}
    (h : permits A S w x y p = true) : Permitted A S w x y p := by
  simp only [permits, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, rewrites_sound h.2⟩

/-! ## Extensions -/

/-- Each register has one definition, and no instruction reads it before the definition. -/
def ordered : List FPInst → Bool
  | [] => true
  | i :: A => i.readsOn (fun w r => (w, r) != i.def && !(A.map FPInst.def).contains (w, r)) &&
      !(A.map FPInst.def).contains i.def && ordered A

def marked (A : List FPInst) (acts : List Act) (p : Act → Bool) : List FPInst :=
  ((A.zip acts).filter fun x => p x.2).map (·.1)

def Act.isNew : Act → Bool | .new => true | _ => false
def Act.isSite : Act → Bool | .site .. => true | _ => false
def Act.isInner : Act → Bool | .site _ false => true | _ => false

def isPick : FPInst → Bool
  | .base (.pick ..) => true
  | _ => false

/-- The first expression of a chain of the sites `I`. -/
def under (A : List FPInst) (I : List (Nat × Nat)) (w : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r => if I.contains (w, r) then match defOf A w r with
      | some (.base (.det ⟨_, _, .select _ _ (.input y)⟩)) => under A I w fuel y
      | _ => r
    else r

/-- The instruction without the second expression. -/
def withoutSite (g : Nat → Nat → Nat) : FPInst → FPInst
  | .base (.det ⟨w, d, .select _ _ (.input y)⟩) => .base (.det ⟨w, d, .input (g w y)⟩)
  | i => i

/-- The function without the new instructions and without the second expressions. -/
def erase (g : Nat → Nat → Nat) : List FPInst → List Act → List FPInst
  | i :: A, .keep :: as => i :: erase g A as
  | i :: A, .site _ true :: as => withoutSite g i :: erase g A as
  | _ :: A, _ :: as => erase g A as
  | _, _ => []

def original (A : List FPInst) (acts : List Act) : List FPInst :=
  erase (fun w => under A ((marked A acts Act.isInner).map FPInst.def) w A.length) A acts

/-- The new registers. The instructions of the original function do not read them. -/
def fresh (A : List FPInst) (acts : List Act) : List (Nat × Nat) :=
  (marked A acts fun a => a.isNew || a.isInner).map FPInst.def

/-- The conditions of the sites. Only sites read them. -/
def picks (A : List FPInst) (acts : List Act) : List (Nat × Nat) :=
  ((marked A acts Act.isNew).filter isPick).map FPInst.def

def siteList (A : List FPInst) (acts : List Act) : List (Nat × Nat) := (marked A acts Act.isSite).map FPInst.def

/-- The new parts do not change the instructions of the original function. -/
def separate (obs : List (Nat × Nat)) (A : List FPInst) (acts : List Act) : Bool :=
  A.length == acts.length && ordered A &&
  (original A acts).all (·.readsOn fun w r => !(fresh A acts).contains (w, r)) &&
  obs.all (fun o => !(fresh A acts).contains o) &&
  (marked A acts Act.isNew).all fun i => i.safe && i.readsOn fun w r => !(picks A acts).contains (w, r)

/-- `i` is a G_SELECT of a site, and `P w x y` holds for its two expressions. -/
def SiteWith (A : List FPInst) (acts : List Act) (P : Nat → Nat → Nat → Prop) (i : FPInst) : Prop :=
  ∃ w d p x y, i = .base (.det ⟨w, d, .select (.input p) (.input x) (.input y)⟩) ∧ (1, p) ∈ picks A acts ∧ P w x y

/-- One of the flags permits the second expression of each site. -/
def SitesPermitted (flags : List FPPermit) (A : List FPInst) (acts : List Act) : Prop :=
  ∀ i f o, (i, Act.site f o) ∈ A.zip acts → f ∈ flags ∧ SiteWith A acts (fun w x y => Permitted A (siteList A acts) w x y f) i

/-- `A` is the function `old` with more expressions, and each of them has the permission of one of the flags. -/
def Extends (flags : List FPPermit) (obs : List (Nat × Nat)) (old A : List FPInst) : Prop :=
  ∃ acts, original A acts = old ∧ separate obs A acts = true ∧ SitesPermitted flags A acts ∧
    ∀ f ∈ flags, ∃ i o, (i, Act.site f o) ∈ A.zip acts

def siteOK (A : List FPInst) (acts : List Act) (f : FPPermit) : FPInst → Bool
  | .base (.det ⟨w, _, .select (.input p) (.input x) (.input y)⟩) =>
    (picks A acts).contains (1, p) && permits A (siteList A acts) w x y f
  | _ => false

def sitesOK (flags : List FPPermit) (A : List FPInst) (acts : List Act) : Bool :=
  (A.zip acts).all fun x => match x.2 with | .site f _ => flags.contains f && siteOK A acts f x.1 | _ => true

def usesFlag (f : FPPermit) (A : List FPInst) (acts : List Act) : Bool :=
  (A.zip acts).any fun x => match x.2 with | .site g _ => g == f | _ => false

theorem sitesOK_sound {flags : List FPPermit} {A : List FPInst} {acts : List Act} (h : sitesOK flags A acts = true) :
    SitesPermitted flags A acts := by
  intro i f o m
  have s := List.all_eq_true.1 h _ m
  simp only [Bool.and_eq_true, List.contains_iff_mem] at s
  refine ⟨s.1, ?_⟩
  have s := s.2
  unfold siteOK at s
  split at s
  · next w d p x y s =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at s
    exact ⟨w, d, p, x, y, rfl, s.1, permits_sound s.2⟩
  · cases s

theorem usesFlag_sound {f : FPPermit} {A : List FPInst} {acts : List Act} (h : usesFlag f A acts = true) :
    ∃ i o, (i, Act.site f o) ∈ A.zip acts := by
  obtain ⟨⟨i, a⟩, mem, e⟩ := List.any_eq_true.1 h
  dsimp only at e
  split at e
  · next g o => cases eq_of_beq e; exact ⟨i, o, mem⟩
  · cases e

def extendsOK (flags : List FPPermit) (obs : List (Nat × Nat)) (A : List FPInst) (acts : List Act) : Bool :=
  separate obs A acts && sitesOK flags A acts && flags.all fun f => usesFlag f A acts

theorem extends_of_check {flags : List FPPermit} {obs : List (Nat × Nat)} {old A : List FPInst} (acts : List Act)
    (same : original A acts = old) (h : extendsOK flags obs A acts = true) : Extends flags obs old A := by
  simp only [extendsOK, Bool.and_eq_true] at h
  exact ⟨acts, same, h.1.1, sitesOK_sound h.1.2, fun f m => usesFlag_sound (List.all_eq_true.1 h.2 f m)⟩

/-- **The statement of a licensed answer.** Each result of `new` is a result of `old`, or of an extension of `old` with rewrites
that `flags` permit. -/
def Licensed (flags : List FPPermit) (P : Regs → Prop) (old new : FPProgram) : Prop :=
  ∃ (tag : String) (obs : List (Nat × Nat)) (O A : List FPInst) (dO : O.all FPInst.direct = true)
    (dA : A.all FPInst.direct = true), old = oneBlock tag obs O dO ∧ Extends flags obs O A ∧
      (oneBlock tag obs A dA).RefinesOn new P

theorem licensed {flags : List FPPermit} {P : Regs → Prop} {tag : String} {obs : List (Nat × Nat)} {O A : List FPInst}
    {new : FPProgram} {dO : O.all FPInst.direct = true} {dA : A.all FPInst.direct = true} (h : Extends flags obs O A)
    (r : (oneBlock tag obs A dA).RefinesOn new P) : Licensed flags P (oneBlock tag obs O dO) new :=
  ⟨tag, obs, O, A, dO, dA, rfl, h, r⟩

/-- The new function keeps rewrite flags, so a later rewrite can change it also. Each result of the extension `B` of the new
function is a result of an extension of the old one. `f` and `g` are the flags of the two extensions. -/
def Kept (f g : List FPPermit) (tag : String) (obs : List (Nat × Nat)) (old new : List FPInst) : Prop :=
  ∃ (A B : List FPInst) (dA : A.all FPInst.direct = true) (dB : B.all FPInst.direct = true),
    Extends f obs old A ∧ Extends g obs new B ∧ (oneBlock tag obs A dA).Refines (oneBlock tag obs B dB)

end GMIR.Permit
