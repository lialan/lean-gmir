import GMIR.ChoiceRegion
import GMIR.FPRoundTrip
import GMIR.FPFusedSite
import GMIR.FPArith
import GMIR.FPFlag
import GMIR.FPMode
import GMIR.FPWide

/-!
Programs with floating-point conversions and arithmetic (Phase 2.9, A2, A3, B2, B3 and C1).

An `FPProgram` is a `ChoiceProgram` in which an instruction can also be `G_FPEXT`,
`G_FPTRUNC`, `G_FCANONICALIZE`, `G_FADD`, `G_FSUB`, `G_FMUL`, `G_FDIV`, `G_FREM` or `G_FSQRT` with
named formats, or a conversion of an integer to a named format. The last one has one result. An `FPWide` is `G_FMA`, or
a minimum or maximum operation. GMIR/FPArithRules.lean and GMIR/FPWideRules.lean have the rules for more operands. `compile` gives each of them the
meaning of one choice site, so there is one contract, `ChoiceProgram.Refines`.

The claim holds for EACH `FPEnv`, because the pin does not give the "extra" NaN
payloads and the canonical NaN of a target. A refutation holds for each one too.

The denormal modes are a part of the instruction (`castIn`, `canonIn`), so two modes give two programs and two
claims. An instruction in the default mode is `cast` or `canon`. A program cannot contain `G_FCANONICALIZE` of `bf16` in
another mode (`FPInst.direct`), so no claim and no refutation names one.

A proof is a list of steps, as for `ChoiceProgram`. `FPSim` also carries facts about
the old side: the result of an earlier site, which the old side selected.

| Fact | Use |
|---|---|
| `via` | the extension kept each bit of `x`, so the truncation can give `x` back |
| `result`, `result₂`, `wide` | the register has a permitted result, so an equal site can select it again |

An `FPMark` stands for a fast-math flag that gives an instruction more results (GMIR/FPFlag.lean). GMIR/FPFlagRules.lean has its
rules.
-/

namespace GMIR
open Lean RegionCore

/-! ## Programs -/

inductive FPInst where
  | base (i : ChoiceInst)
  /-- `G_FPEXT` or `G_FPTRUNC` from format `a` to format `b`. -/
  | cast (a b : FPFormat) (dst src : Nat)
  /-- `G_FCANONICALIZE`. -/
  | canon (f : FPFormat) (dst src : Nat)
  /-- G_FADD, G_FSUB, G_FMUL, G_FDIV or G_FREM on registers `a` and `b`. -/
  | arith (op : FPArithOp) (f : FPFormat) (dst a b : Nat)
  /-- G_FSQRT. -/
  | root (f : FPFormat) (dst src : Nat)
  /-- `G_SITOFP` or `G_UITOFP` from `v` bits to format `f`. -/
  | int (s : Bool) (v : Nat) (f : FPFormat) (dst src : Nat)
  /-- `cast` with the input mode `i` of `a` and the output mode `o` of `b`. See `castAt` for `w` and `u`. The mode is a part
      of the program, so programs of two modes are different and a proof cannot serve both. -/
  | castIn (i w u o : Flush) (a b : FPFormat) (dst src : Nat)
  /-- `canon` with an input mode and an output mode. -/
  | canonIn (i o : Flush) (f : FPFormat) (dst src : Nat)
  /-- `G_FMA` on the registers `a`, `b` and `c`, or one of the eight minimum and maximum operations on `a` and `b`. Then `c`
      is `b`. -/
  | wide (o : FPWide) (dst a b c : Nat)
  /-- An instruction that stands for a fast-math flag (GMIR/FPFlag.lean). -/
  | mark (m : FPMark) (dst src : Nat)
  /-- A result of a rewrite without a rule for the ordinary value `x` with the operands `a` and `b` (GMIR/FPFlag.lean). -/
  | rewrite (R : FPRewrite) (dst x a b : Nat)

def modeKey (ms : List Flush) : String := String.join (ms.map fun m => ":" ++ m.name)

def FPInst.compile (env : FPEnv) : FPInst → ChoiceInst
  | .base i => i
  | .cast a b dst src => .call (castKey a b) a.width b.width b.coins (castRun env a b) dst src
  | .canon f dst src => .call ("G_FCANONICALIZE:" ++ f.name) f.width f.width f.coins (canonRun env f) dst src
  | .int s v f dst src => .call (intKey s v f) v f.width 0 (fun x _ => intValue s v f x) dst src
  | .arith op f dst a b => .call₂ (arithKey op f) f.width f.width f.coins (arithRun env op f) dst a b
  | .root f dst src => .call ("G_FSQRT:" ++ f.name) f.width f.width f.coins (rootRun env f) dst src
  | .castIn i w u o a b dst src =>
    .call (castKey a b ++ modeKey [i, w, u, o]) a.width b.width b.coins (GMIR.castIn env i w u o a b) dst src
  | .canonIn i o f dst src =>
    .call ("G_FCANONICALIZE:" ++ f.name ++ modeKey [i, o]) f.width f.width f.coins (GMIR.canonIn env i o f) dst src
  | .wide o dst a b c => .call₃ o.key o.format.width o.format.width o.coins (o.run env) dst a b c
  | .mark m dst src => .call m.key m.format.width m.format.width m.coins (m.run env) dst src
  | .rewrite R dst x a b => .call₃ R.key R.f.width R.f.width R.coins (R.run env) dst x a b

def FPInst.rename (f : Nat → Nat) : FPInst → FPInst
  | .base i => .base (i.rename f)
  | .cast a b d s => .cast a b (f d) (f s)
  | .canon g d s => .canon g (f d) (f s)
  | .arith op g d a b => .arith op g (f d) (f a) (f b)
  | .root g d s => .root g (f d) (f s)
  | .int g v h d s => .int g v h (f d) (f s)
  | .castIn i w u o a b d s => .castIn i w u o a b (f d) (f s)
  | .canonIn i o g d s => .canonIn i o g (f d) (f s)
  | .wide o d a b c => .wide o (f d) (f a) (f b) (f c)
  | .mark m d s => .mark m (f d) (f s)
  | .rewrite R d x a b => .rewrite R (f d) (f x) (f a) (f b)

theorem FPInst.compile_rename (env : FPEnv) (f : Nat → Nat) (i : FPInst) :
    (i.rename f).compile env = (i.compile env).rename f := by cases i <;> rfl

def compileAll (env : FPEnv) (A : List FPInst) : List ChoiceInst := A.map (FPInst.compile env)

/-- The instruction has a meaning. `canonAt` is one operation. The pin calculates `G_FCANONICALIZE` of `bf16` as `G_FPEXT` to
    `f32`, `G_FCANONICALIZE` of `f32` and `G_FPTRUNC`, and each of the three can flush its result. `canonAt` does not have each
    result of that path, so the form is refused in a denormal mode. Stage 29-D owns it. The same is true for a minimum, maximum
    or arithmetic operation of `bf16` (`FPWide.direct`). -/
def FPInst.direct : FPInst → Bool
  | .canonIn _ _ f _ _ => decide (f ≠ .bfloat)
  | .wide o _ _ _ _ => o.direct
  | _ => true

theorem FPInst.direct_rename (f : Nat → Nat) (i : FPInst) : (i.rename f).direct = i.direct := by cases i <;> rfl

theorem FPInst.direct_append {A B : List FPInst} (a : A.all FPInst.direct = true) (b : B.all FPInst.direct = true) :
    (A ++ B).all FPInst.direct = true := by
  simp only [List.all_append, a, b, Bool.and_self]

theorem FPInst.direct_det (A : List Inst) : (A.map fun i => FPInst.base (.det i)).all FPInst.direct = true :=
  List.all_eq_true.2 fun _ m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl

/-- Closes `A.all FPInst.direct = true` for a given list, or for a list with parts that have a hypothesis. -/
syntax "fp_direct" : tactic
macro_rules
  | `(tactic| fp_direct) => `(tactic| first
      | assumption
      | rfl
      | exact FPInst.direct_det _
      | exact FPInst.direct_append (by fp_direct) (by fp_direct))

structure FPBlock where
  insts : List FPInst
  term : Jump

def FPBlock.direct (b : FPBlock) : Bool := b.insts.all FPInst.direct

theorem FPBlock.direct_one {A : List FPInst} {j : Jump} (direct : A.all FPInst.direct = true) :
    [(⟨A, j⟩ : FPBlock)].all FPBlock.direct = true := by simp [FPBlock.direct, direct]

def FPBlock.at (env : FPEnv) (b : FPBlock) : ChoiceBlock := ⟨compileAll env b.insts, b.term⟩

structure FPProgram where
  blocks : List FPBlock
  closed : closedTerms (blocks.map FPBlock.term) = true
  direct : blocks.all FPBlock.direct = true

theorem ChoiceProgram.ext {p q : ChoiceProgram} (h : p.blocks = q.blocks) : p = q := by
  cases p; cases q; cases h; rfl

def FPProgram.at (p : FPProgram) (env : FPEnv) : ChoiceProgram where
  blocks := p.blocks.map (FPBlock.at env)
  closed := by
    have h := p.closed
    rw [List.map_map]
    exact h

/-- The claim about two functions with floating-point sites. -/
def FPProgram.Refines (old new : FPProgram) : Prop := ∀ env, (old.at env).Refines (new.at env)

/-- The claim is false for each environment in which a rewrite flag of one instruction alone permits nothing
    (`FPEnv.Idle`). This is stronger than `¬ old.Refines new`. -/
def FPProgram.Refuted (old new : FPProgram) : Prop := ∀ env : FPEnv, env.Idle → ¬ (old.at env).Refines (new.at env)

/-- An environment, for tests that do not depend on it. -/
def FPEnv.none : FPEnv := ⟨fun _ _ _ => false, fun _ => .none, false, false, false, false, false, false, false, false,
  fun _ _ x _ => x, fun _ _ xs _ => xs.headD 0, false⟩

theorem FPEnv.none_idle : FPEnv.none.Idle := fun _ _ _ _ => rfl

theorem FPProgram.Refuted.not_refines {old new : FPProgram} (h : old.Refuted new) : ¬ old.Refines new :=
  fun r => h .none FPEnv.none_idle (r _)

def FPProgram.RefinesOn (old new : FPProgram) (A : Regs → Prop) : Prop :=
  ∀ env, (old.at env).RefinesOn (new.at env) A

def FPProgram.RefutedOn (old new : FPProgram) (A : Regs → Prop) : Prop :=
  ∀ env : FPEnv, env.Idle → ¬ (old.at env).RefinesOn (new.at env) A

theorem FPProgram.Refines.refl (p : FPProgram) : p.Refines p := fun _ => .refl _

theorem FPProgram.Refines.trans {a b c : FPProgram} (h : a.Refines b) (g : b.Refines c) : a.Refines c :=
  fun env => (h env).trans (g env)

/-! ## Block order and register numbers -/

def FPBlock.stop : FPBlock := ⟨[], .ret "" []⟩

def relabelFP (bs : List FPBlock) (order inv : List Nat) : List FPBlock :=
  order.map fun i => let b := (bs[i]?).getD FPBlock.stop; ⟨b.insts, b.term.retarget (fun t => inv.getD t 0)⟩

theorem relabelFP_at (env : FPEnv) (bs : List FPBlock) (order inv : List Nat) :
    (relabelFP bs order inv).map (FPBlock.at env) = relabelChoices (bs.map (FPBlock.at env)) order inv := by
  simp only [relabelFP, relabelChoices, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, List.getElem?_map]
  cases bs[i]? <;> rfl

/-- The two lists are inverse on the blocks of `p`, and the entry block stays first. -/
def FPProgram.relabelOK (p : FPProgram) (order inv : List Nat) : Bool :=
  inv.getD 0 0 == 0 && (List.range p.blocks.length).all fun i => order[inv.getD i 0]? == some i

theorem FPProgram.relabelOK_at {p : FPProgram} {order inv : List Nat} (ok : p.relabelOK order inv = true)
    (env : FPEnv) : (p.at env).relabelOK order inv = true := by
  simpa only [FPProgram.relabelOK, ChoiceProgram.relabelOK, FPProgram.at, List.length_map] using ok

theorem FPProgram.relabel_closed {p : FPProgram} {order inv : List Nat} (ok : p.relabelOK order inv = true) :
    closedTerms ((relabelFP p.blocks order inv).map FPBlock.term) = true := by
  have h := ChoiceProgram.relabel_closed (FPProgram.relabelOK_at ok .none)
  have e : (relabelFP p.blocks order inv).map FPBlock.term =
      ((relabelFP p.blocks order inv).map (FPBlock.at .none)).map ChoiceBlock.term := by
    rw [List.map_map]; rfl
  rw [e, relabelFP_at]
  exact h

theorem FPProgram.relabel_direct (p : FPProgram) (order inv : List Nat) :
    (relabelFP p.blocks order inv).all FPBlock.direct = true := by
  simp only [relabelFP, List.all_map, List.all_eq_true]
  intro i _
  show FPBlock.direct ((p.blocks[i]?).getD FPBlock.stop) = true
  cases e : p.blocks[i]? with
  | none => rfl
  | some b => exact List.all_eq_true.1 p.direct b (List.mem_of_getElem? e)

def FPProgram.relabel (p : FPProgram) (order inv : List Nat)
    (ok : p.relabelOK order inv = true := by decide +kernel) : FPProgram :=
  ⟨relabelFP p.blocks order inv, FPProgram.relabel_closed ok, p.relabel_direct order inv⟩

/-- The claim does not depend on the block order of the new side. -/
theorem FPProgram.Refines.relabel {old new : FPProgram} {order inv : List Nat}
    (h : old.Refines new) (ok : new.relabelOK order inv = true) : old.Refines (new.relabel order inv ok) := by
  intro env
  have e : (new.relabel order inv ok).at env = (new.at env).relabel order inv (FPProgram.relabelOK_at ok env) :=
    ChoiceProgram.ext (relabelFP_at env new.blocks order inv)
  rw [e]
  exact (h env).relabel _

def FPBlock.rename (f : Nat → Nat) (b : FPBlock) : FPBlock := ⟨b.insts.map (FPInst.rename f), b.term.rename f⟩

theorem FPBlock.rename_at (env : FPEnv) (f : Nat → Nat) (b : FPBlock) :
    (b.rename f).at env = (b.at env).rename f := by
  simp only [FPBlock.at, FPBlock.rename, ChoiceBlock.rename, compileAll, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => i.compile_rename env f

theorem FPProgram.rename_closed (p : FPProgram) (f : Nat → Nat) :
    closedTerms ((p.blocks.map (FPBlock.rename f)).map FPBlock.term) = true := by
  have h := (p.at .none).rename_closed f
  simp only [FPProgram.at, List.map_map] at h ⊢
  exact h

theorem FPProgram.rename_direct (p : FPProgram) (f : Nat → Nat) :
    (p.blocks.map (FPBlock.rename f)).all FPBlock.direct = true := by
  have same : FPBlock.direct ∘ FPBlock.rename f = FPBlock.direct := funext fun b => by
    simp only [Function.comp, FPBlock.direct, FPBlock.rename, List.all_map]
    exact congrArg (b.insts.all ·) (funext fun i => i.direct_rename f)
  rw [List.all_map, same]
  exact p.direct

def FPProgram.rename (p : FPProgram) (f : Nat → Nat) : FPProgram :=
  ⟨p.blocks.map (FPBlock.rename f), p.rename_closed f, p.rename_direct f⟩

/-- The test of `ChoiceProgram.readsOK`. It reads no environment. -/
def FPProgram.readsOK (p : FPProgram) (x : Layout) : Bool := (p.at .none).readsOK x

/-- One theorem for each block, as for a `ChoiceProgram`. -/
theorem FPProgram.readsOK_of_blocks {p : FPProgram} {x : Layout} (fresh : x.fresh = true)
    (all : ReadsAllSites x 0 (p.at .none).blocks) : p.readsOK x = true :=
  ChoiceProgram.readsOK_of_blocks fresh all

/-- As `readsSites_cut`, for the compiled lists of a block with floating-point sites. -/
theorem readsFP_cut {x : Layout} {B f n M n' M' : Nat} {k : Nat → Nat → Bool} {env : FPEnv} {g r w : List FPInst}
    (cut : Cut g r w) (part : readsSites x B f (ends n' M') (compileAll env g) n M = true)
    (rest : readsSites x B f k (compileAll env r) n' M' = true) :
    readsSites x B f k (compileAll env w) n M = true := by
  have all : compileAll env w = compileAll env g ++ (compileAll env r ++ []) := by
    rw [cut.eq, compileAll, List.map_append, List.append_nil]; rfl
  rw [all]
  have whole : Cut (compileAll env g ++ []) (compileAll env r ++ []) (compileAll env g ++ (compileAll env r ++ [])) :=
    .cons .nil
  exact readsSites_cut whole (by rwa [List.append_nil]) (by rwa [List.append_nil])

theorem FPProgram.readsOK_at (p : FPProgram) (x : Layout) (env : FPEnv) :
    (p.at env).readsOK x = p.readsOK x := by
  have insts : ∀ (B f : Nat) (k : Nat → Nat → Bool) (A : List FPInst) (n M : Nat),
      readsSites x B f k (compileAll env A) n M = readsSites x B f k (compileAll .none A) n M := by
    intro B f k A
    induction A with
    | nil => intro n M; rfl
    | cons i A ih =>
      intro n M
      show readsSites x B f k (i.compile env :: compileAll env A) n M =
        readsSites x B f k (i.compile .none :: compileAll .none A) n M
      simp only [readsSites, force_eq, ih]
      cases i <;> simp only [FPInst.compile, ChoiceInst.readsOK, ChoiceInst.def]
  have blocks : ∀ (bs : List FPBlock) (n : Nat), readsChoiceBlocks x n (bs.map (FPBlock.at env)) =
      readsChoiceBlocks x n (bs.map (FPBlock.at .none)) := by
    intro bs
    induction bs with
    | nil => intro n; rfl
    | cons b bs ih =>
      intro n
      simp only [List.map_cons, readsChoiceBlocks, ih]
      exact congrArg (· && _) (insts _ _ _ b.insts _ _)
  simp only [FPProgram.readsOK, ChoiceProgram.readsOK, FPProgram.at, blocks]

/-- The claim does not depend on the register numbers of the new side. -/
theorem FPProgram.Refines.rename {old new : FPProgram} {N : Nat} {T : Shifts} {x : Layout}
    (h : old.Refines new) (ok : renamingOK N T = true) (reads : old.readsOK x = true)
    (all : x.lim = N) : old.Refines (new.rename (tableMap N T)) := by
  intro env
  have e : (new.rename (tableMap N T)).at env = (new.at env).rename (tableMap N T) := by
    refine ChoiceProgram.ext ?_
    simp only [FPProgram.at, FPProgram.rename, ChoiceProgram.rename, List.map_map]
    exact List.map_congr_left fun b _ => b.rename_at env _
  rw [e]
  exact (h env).rename ok ((old.readsOK_at _ env).trans reads) all

/-! ## Sites -/

/-- An operation of one operand whose results are a function of the operand and a choice. -/
inductive FPOp where
  | cast (a b : FPFormat)
  | canon (f : FPFormat)
  | root (f : FPFormat)
  | int (s : Bool) (v : Nat) (f : FPFormat)
  | castIn (i w u o : Flush) (a b : FPFormat)
  | canonIn (i o : Flush) (f : FPFormat)
  deriving DecidableEq

def FPOp.inst (dst src : Nat) : FPOp → FPInst
  | .cast a b => .cast a b dst src
  | .canon f => .canon f dst src
  | .root f => .root f dst src
  | .int s v f => .int s v f dst src
  | .castIn i w u o a b => .castIn i w u o a b dst src
  | .canonIn i o f => .canonIn i o f dst src

/-- The operation in the default mode. -/
def FPOp.base : FPOp → FPOp
  | .castIn _ _ _ _ a b => .cast a b
  | .canonIn _ _ f => .canon f
  | o => o

/-- The format of the operand. An integer operand has none, and nothing reads it. -/
def FPOp.from : FPOp → FPFormat
  | .cast a _ | .castIn _ _ _ _ a _ => a
  | .canon f | .canonIn _ _ f | .root f | .int _ _ f => f

/-- The format of the result. -/
def FPOp.to : FPOp → FPFormat
  | .cast _ b | .castIn _ _ _ _ _ b => b
  | .canon f | .canonIn _ _ f | .root f | .int _ _ f => f

/-- The width of the operand. -/
def FPOp.src : FPOp → Nat
  | .cast a _ | .castIn _ _ _ _ a _ => a.width
  | .canon f | .canonIn _ _ f | .root f => f.width
  | .int _ v _ => v

def FPOp.dst : FPOp → Nat
  | .cast _ b | .castIn _ _ _ _ _ b => b.width
  | .canon f | .canonIn _ _ f | .root f | .int _ _ f => f.width

def FPOp.coins : FPOp → Nat
  | .cast _ b | .castIn _ _ _ _ _ b => b.coins
  | .canon f | .canonIn _ _ f | .root f => f.coins
  | .int .. => 0

def FPOp.run (env : FPEnv) : FPOp → Nat → Nat → Nat
  | .cast a b => castRun env a b
  | .canon f => canonRun env f
  | .root f => rootRun env f
  | .int s v f => fun x _ => intValue s v f x
  | .castIn i w u o a b => GMIR.castIn env i w u o a b
  | .canonIn i o f => GMIR.canonIn env i o f

theorem FPOp.writes (env : FPEnv) (o : FPOp) (d x : Nat) : ((o.inst d x).compile env).Writes o.dst d
    fun s n => siteValue o.dst (o.run env) (n % 2 ^ o.coins) (s o.src x) := by
  cases o <;> exact fun _ _ => rfl

theorem FPOp.step (env : FPEnv) (o : FPOp) (d x n : Nat) (s : Regs) : Runs (compileAll env [o.inst d x]) s
    (some (s.set o.dst d (siteValue o.dst (o.run env) (n % 2 ^ o.coins) (s o.src x)))) :=
  Runs.one (o.writes env d x s n)

theorem siteValue_refines {v w : Nat} {run : Nat → Nat → Nat} (n : Nat) {x y : Value v}
    (r : GMIR.Refines x y) : GMIR.Refines (siteValue w run n x) (siteValue w run n y) := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rw [p]; exact Refines.refl _

theorem siteValue₂_refines {v w : Nat} {run : Nat → Nat → Nat → Nat} (n : Nat) {x x' y y' : Value v}
    (r : GMIR.Refines x x') (s : GMIR.Refines y y') :
    GMIR.Refines (siteValue₂ w run n x y) (siteValue₂ w run n x' y') := by
  rcases refines_iff.1 r with p | p
  · rw [p]; exact True.intro
  · rcases refines_iff.1 s with q | q
    · rw [q]; cases x <;> exact True.intro
    · rw [p, q]; exact Refines.refl _

/-! ## Execution with listed choices -/

def FPInst.step (env : FPEnv) (s : Regs) (n : Nat) : FPInst → Option Regs
  | .base i => i.run s n
  | .cast a b dst src => some (siteRegs a.width b.width (castRun env a b) dst src s (n % 2 ^ b.coins))
  | .canon f dst src => some (siteRegs f.width f.width (canonRun env f) dst src s (n % 2 ^ f.coins))
  | .arith op f dst a b => some (siteRegs₂ f.width f.width (arithRun env op f) dst a b s (n % 2 ^ f.coins))
  | .root f dst src => some (siteRegs f.width f.width (rootRun env f) dst src s (n % 2 ^ f.coins))
  | .castIn i w u o a b dst src => some (siteRegs a.width b.width (GMIR.castIn env i w u o a b) dst src s (n % 2 ^ b.coins))
  | .canonIn i o f dst src => some (siteRegs f.width f.width (GMIR.canonIn env i o f) dst src s (n % 2 ^ f.coins))
  | .wide o dst a b c => some (siteRegs₃ o.format.width o.format.width (o.run env) dst a b c s (n % 2 ^ o.coins))
  | .mark m dst src => some (siteRegs m.format.width m.format.width (m.run env) dst src s (n % 2 ^ m.coins))
  | .rewrite R dst x a b => some (siteRegs₃ R.f.width R.f.width (R.run env) dst x a b s (n % 2 ^ R.coins))
  | .int g v f dst src => some (siteRegs v f.width (fun x _ => intValue g v f x) dst src s (n % 2 ^ 0))

theorem FPInst.step_run (env : FPEnv) (i : FPInst) (s : Regs) (n : Nat) :
    i.step env s n = (i.compile env).run s n := by cases i <;> rfl

/-- One choice number for each instruction. A missing number is 0. -/
def fpRun (env : FPEnv) : List FPInst → List Nat → Regs → Option Regs
  | [], _, s => some s
  | i :: rest, ns, s =>
    match i.step env s (ns.headD 0) with
    | none => none
    | some t => fpRun env rest ns.tail t

theorem fpRun_eq (env : FPEnv) : ∀ (A : List FPInst) (ns : List Nat) (s : Regs),
    fpRun env A ns s = runWith (compileAll env A) ns s
  | [], _, _ => rfl
  | i :: A, ns, s => by
    show (match i.step env s (ns.headD 0) with
        | none => none
        | some t => fpRun env A ns.tail t) =
      (match (i.compile env).run s (ns.headD 0) with
        | none => none
        | some t => runWith (compileAll env A) ns.tail t)
    rw [FPInst.step_run]
    cases (i.compile env).run s (ns.headD 0) with
    | none => rfl
    | some t => exact fpRun_eq env A ns.tail t

/-- The lists of choice numbers give all results of the instructions and no others. -/
theorem runs_fpRun {env : FPEnv} {A : List FPInst} {s : Regs} {r : Option Regs} :
    Runs (compileAll env A) s r ↔ ∃ ns, fpRun env A ns s = r := by
  simp only [fpRun_eq]
  exact runs_iff

/-! ## Facts about the old side -/

inductive OldFact where
  /-- `e` is the extension of `x` that keeps each bit of a NaN. -/
  | via (a b : FPFormat) (x e : Nat)
  /-- `e` is one result of the operation on `x`. -/
  | result (o : FPOp) (x e : Nat)
  /-- `e` is one result of the operation on `a` and `b`. -/
  | result₂ (op : FPArithOp) (f : FPFormat) (a b e : Nat)
  /-- `e` is one result of the operation on `a`, `b` and `c`. -/
  | wide (o : FPWide) (a b c e : Nat)
  deriving DecidableEq

def OldFact.Holds (env : FPEnv) (s : Regs) : OldFact → Prop
  | .via a b x e => s b.width e = siteValue b.width (fun y _ => tripVia a b y) 0 (s a.width x)
  | .result o x e => ∃ n, s o.dst e = siteValue o.dst (o.run env) (n % 2 ^ o.coins) (s o.src x)
  | .result₂ op f a b e =>
    ∃ n, s f.width e = siteValue₂ f.width (arithRun env op f) (n % 2 ^ f.coins) (s f.width a) (s f.width b)
  | .wide o a b c e => ∃ n, s o.format.width e =
      siteValue₃ o.format.width (o.run env) (n % 2 ^ o.coins) (s o.format.width a) (s o.format.width b) (s o.format.width c)

def OldFact.regs : OldFact → List (Nat × Nat)
  | .via a b x e => [(a.width, x), (b.width, e)]
  | .result o x e => [(o.src, x), (o.dst, e)]
  | .result₂ _ f a b e => [(f.width, a), (f.width, b), (f.width, e)]
  | .wide o a b c e => [(o.format.width, a), (o.format.width, b), (o.format.width, c), (o.format.width, e)]

def FPInst.def : FPInst → Nat × Nat
  | .base i => i.def
  | .cast _ b dst _ => (b.width, dst)
  | .canon f dst _ | .canonIn _ _ f dst _ | .root f dst _ | .int _ _ f dst _ => (f.width, dst)
  | .castIn _ _ _ _ _ b dst _ => (b.width, dst)
  | .arith _ f dst _ _ => (f.width, dst)
  | .wide o dst _ _ _ => (o.format.width, dst)
  | .mark m dst _ => (m.format.width, dst)
  | .rewrite R dst _ _ _ => (R.f.width, dst)

theorem compile_def (env : FPEnv) (i : FPInst) : (i.compile env).def = i.def := by cases i <;> rfl

theorem compileAll_defs (env : FPEnv) (A : List FPInst) :
    (compileAll env A).map ChoiceInst.def = A.map FPInst.def := by
  rw [compileAll, List.map_map]
  exact List.map_congr_left fun i _ => compile_def env i

/-- The facts that the instructions `A` do not change. -/
def keepFacts (A : List FPInst) (F : List OldFact) : List OldFact :=
  F.filter fun f => f.regs.all fun r => decide (r ∉ A.map FPInst.def)

def FactsHold (env : FPEnv) (F : List OldFact) (s : Regs) : Prop := ∀ f ∈ F, f.Holds env s

theorem OldFact.holds_congr {env : FPEnv} {s t : Regs} {f : OldFact} (h : f.Holds env s)
    (same : ∀ r ∈ f.regs, t r.1 r.2 = s r.1 r.2) : f.Holds env t := by
  cases f with
  | via a b x e =>
    have p := same (a.width, x) (by simp [OldFact.regs])
    have q := same (b.width, e) (by simp [OldFact.regs])
    simp only [OldFact.Holds] at h ⊢
    rw [q, p]; exact h
  | result o x e =>
    have p := same (o.src, x) (by simp [OldFact.regs])
    have q := same (o.dst, e) (by simp [OldFact.regs])
    simp only [OldFact.Holds] at h ⊢
    rw [q, p]; exact h
  | result₂ op g a b e =>
    have p := same (g.width, a) (by simp [OldFact.regs])
    have p' := same (g.width, b) (by simp [OldFact.regs])
    have q := same (g.width, e) (by simp [OldFact.regs])
    simp only [OldFact.Holds] at h ⊢
    rw [q, p, p']; exact h
  | wide o a b c e =>
    have p := same (o.format.width, a) (by simp [OldFact.regs])
    have p' := same (o.format.width, b) (by simp [OldFact.regs])
    have p'' := same (o.format.width, c) (by simp [OldFact.regs])
    have q := same (o.format.width, e) (by simp [OldFact.regs])
    simp only [OldFact.Holds] at h ⊢
    rw [q, p, p', p'']; exact h

theorem FactsHold.keep {env : FPEnv} {F : List OldFact} {A : List FPInst} {s t : Regs} (h : FactsHold env F s)
    (run : Runs (compileAll env A) s (some t)) : FactsHold env (keepFacts A F) t := by
  intro f m
  simp only [keepFacts, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at m
  refine OldFact.holds_congr (h f m.1) fun r mr => run.keep ?_
  rw [compileAll_defs]
  exact m.2 r mr

/-! ## Simulation -/

def FPSim (D : Rel) (F : List OldFact) (A B : List FPInst) (D' : Rel) (F' : List OldFact) : Prop :=
  ∀ env so sn, D.Holds so sn → FactsHold env F so → ∀ rn, Runs (compileAll env B) sn rn →
    Runs (compileAll env A) so none ∨
      ∃ to tn, Runs (compileAll env A) so (some to) ∧ rn = some tn ∧ D'.Holds to tn ∧ FactsHold env F' to

theorem FPSim.nil (D : Rel) (F : List OldFact) : FPSim D F [] [] D F := by
  intro env so sn h f rn r
  cases r
  exact .inr ⟨so, sn, .nil so, rfl, h, f⟩

theorem FPSim.append {D D₁ D₂ : Rel} {F F₁ F₂ : List OldFact} {A B A' B' : List FPInst}
    (h : FPSim D F A B D₁ F₁) (g : FPSim D₁ F₁ A' B' D₂ F₂) : FPSim D F (A ++ A') (B ++ B') D₂ F₂ := by
  intro env so sn hd hf rn run
  simp only [compileAll, List.map_append] at run ⊢
  rcases run.append_split with ⟨b, _⟩ | ⟨mn, b, b'⟩
  · rcases h env so sn hd hf none b with u | ⟨_, _, _, e, _⟩
    · exact .inl (u.append_none _)
    · cases e
  · rcases h env so sn hd hf (some mn) b with u | ⟨mo, tn, a, e, hm, fm⟩
    · exact .inl (u.append_none _)
    · cases e
      rcases g env mo mn hm fm rn b' with u | ⟨to, tn', a', e', ht⟩
      · exact .inl (a.append u)
      · exact .inr ⟨to, tn', a.append a', e', ht⟩

/-- The later steps need no fact. -/
theorem FPSim.forget {D D' : Rel} {F F' : List OldFact} {A B : List FPInst} (h : FPSim D F A B D' F') :
    FPSim D F A B D' [] := by
  intro env so sn hd hf rn run
  rcases h env so sn hd hf rn run with u | ⟨to, tn, a, e, ht, _⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht, fun _ m => by cases m⟩

theorem compileAll_base (env : FPEnv) (A : List ChoiceInst) : compileAll env (A.map .base) = A := by
  rw [compileAll, List.map_map]
  exact List.map_id A

/-- Each rule of `ChoicesSim` holds for instructions without a floating-point site. -/
theorem FPSim.base {D D' : Rel} {F : List OldFact} {A B : List ChoiceInst} (h : ChoicesSim D A B D') :
    FPSim D F (A.map .base) (B.map .base) D' (keepFacts (A.map .base) F) := by
  intro env so sn hd hf rn run
  rw [compileAll_base] at run
  have keep := fun t => hf.keep (A := A.map .base) (t := t)
  rw [compileAll_base] at keep ⊢
  rcases h so sn hd rn run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht, keep to a⟩

/-- One site of the old side only. The fact names the result that the proof selects. -/
theorem FPSim.old {D D' : Rel} {F : List OldFact} (o : FPOp) {d x : Nat}
    (ok : frameOK D [(o.dst, d)] [] [] [] [] D' = true) :
    FPSim D F [o.inst d x] [] D' (keepFacts [o.inst d x] F) := by
  intro env so sn hd hf rn run
  cases run
  have r := o.step env d x 0 so
  exact .inr ⟨_, sn, r, rfl,
    hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp), hf.keep r⟩

/-- One site of the new side only. -/
theorem FPSim.new {D D' : Rel} {F : List OldFact} (o : FPOp) {d x : Nat}
    (ok : frameOK D [] [(o.dst, d)] [] [] [] D' = true) : FPSim D F [] [o.inst d x] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  exact .inr ⟨so, _, .nil so, e.symm.trans (o.writes env d x sn n),
    hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) (by simp), hf⟩

/-- The facts after a site that writes `d`. The operand must not be `d`. -/
def siteFacts (o : FPOp) (d x : Nat) (F : List OldFact) : List OldFact :=
  if o.src = o.dst ∧ x = d then keepFacts [o.inst d x] F else .result o x d :: keepFacts [o.inst d x] F

theorem siteFacts_hold {env : FPEnv} {F : List OldFact} {o : FPOp} {d x n : Nat} {s : Regs}
    (h : FactsHold env F s) : FactsHold env (siteFacts o d x F)
      (s.set o.dst d (siteValue o.dst (o.run env) (n % 2 ^ o.coins) (s o.src x))) := by
  have r := o.step env d x n s
  unfold siteFacts
  split
  · exact h.keep r
  · next ne =>
    intro f m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨n, ?_⟩
      rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ ne]
    · exact h.keep r f m

/-- One site on both sides with related operands. The old choice is the new one. -/
theorem FPSim.site {D D' : Rel} {F : List OldFact} (o : FPOp) {d d' x y : Nat}
    (rel : D.related o.src x y = true)
    (ok : frameOK D [(o.dst, d)] [(o.dst, d')] [(o.dst, d, d')] [] [] D' = true) :
    FPSim D F [o.inst d x] [o.inst d' y] D' (siteFacts o d x F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  refine .inr ⟨_, _, Runs.one (o.writes env d x so n), e.symm.trans (o.writes env d' y sn n), ?_, siteFacts_hold hf⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w a b mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact siteValue_refines _ (hd.related rel)

/-- One operation on both sides. For each choice of the new one, the old one gives a related value with the same choice. -/
theorem FPSim.writes {D D' : Rel} {F : List OldFact} {i j : FPInst} {w d d' : Nat} {g h : FPEnv → Regs → Nat → Value w}
    (hi : ∀ env, (i.compile env).Writes w d (g env)) (hj : ∀ env, (j.compile env).Writes w d' (h env))
    (rel : ∀ env so sn n, D.Holds so sn → GMIR.Refines (g env so n) (h env sn n))
    (ok : frameOK D [(w, d)] [(w, d')] [(w, d, d')] [] [] D' = true) : FPSim D F [i] [j] D' (keepFacts [i] F) := by
  intro env so sn hd hf rn run
  obtain ⟨n, e⟩ := run.single
  have r : Runs (compileAll env [i]) so (some (so.set w d (g env so n))) := Runs.one (hi env so n)
  refine .inr ⟨_, _, r, e.symm.trans (hj env sn n), ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (Regs.keep_one sn _ d' _) ?_ (by simp) (by simp)
  intro w' a b mem
  simp only [List.mem_singleton, Prod.mk.injEq] at mem
  obtain ⟨rfl, rfl, rfl⟩ := mem
  simp only [Regs.set_same]
  exact rel env so sn n hd

/-- A second old site with the operand of an earlier one repeats its choice. So the new side can
    read one result two times. -/
theorem FPSim.twin {D D' : Rel} {F : List OldFact} (o : FPOp) {d x e y : Nat}
    (mem : decide (OldFact.result o x e ∈ F) = true) (rel : D.related o.dst e y = true)
    (ok : frameOK D [(o.dst, d)] [] [(o.dst, d, y)] [] [] D' = true) :
    FPSim D F [o.inst d x] [] D' (keepFacts [o.inst d x] F) := by
  intro env so sn hd hf rn run
  cases run
  obtain ⟨n, e'⟩ := hf _ (of_decide_eq_true mem)
  have r := o.step env d x n so
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  intro w a b m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, ← e']
  exact hd.related rel

/-! ## Extend, then truncate -/

/-- Each value of `a` has a conversion to `b` and back that gives the same bits. -/
def Trip (a b : FPFormat) : Prop :=
  a.width ≠ b.width ∧ 6 ≤ 2 ^ a.coins ∧ 6 ≤ 2 ^ b.coins ∧ ∀ x, x < 2 ^ a.width → tripOK a b x = true

theorem Trip.half : Trip .half .single := ⟨by decide, by decide, by decide, fun _ lt => trip_half lt⟩
theorem Trip.bfloat : Trip .bfloat .single := ⟨by decide, by decide, by decide, fun _ lt => trip_bfloat lt⟩

/-- Record a widening conversion once its result is known to be the intermediate value. -/
theorem FPSim.extendVia {D D' : Rel} {F : List OldFact} {A : List FPInst} {a b : FPFormat}
    (t : Trip a b) {e x : Nat} (ok : frameOK D [(b.width, e)] [] [] [] [] D' = true)
    (step : ∀ env so, Runs (compileAll env A) so (some (so.set b.width e
      (siteValue b.width (fun y _ => tripVia a b y) 0 (so a.width x))))) :
    FPSim D F A [] D' (.via a b x e :: keepFacts A F) := by
  intro env so sn hd hf rn run
  cases run
  have r := step env so
  refine .inr ⟨_, sn, r, rfl,
    hd.frame ok (Regs.keep_one so _ e _) (fun _ _ _ => rfl) (by simp) (by simp) (by simp), ?_⟩
  intro f m
  rcases List.mem_cons.1 m with rfl | m
  · have ne : ¬ (a.width = b.width ∧ x = e) := fun h => t.1 h.1
    simp only [OldFact.Holds]
    rw [Regs.set_same, Regs.set_other _ _ _ _ _ _ ne]
  · exact hf.keep r f m

/-- The first conversion. Its register has no related register in the new side. -/
theorem FPSim.extend {D D' : Rel} {F : List OldFact} {a b : FPFormat} (t : Trip a b) {e x : Nat}
    (ok : frameOK D [(b.width, e)] [] [] [] [] D' = true) :
    FPSim D F [.cast a b e x] [] D' (.via a b x e :: keepFacts [.cast a b e x] F) := by
  apply FPSim.extendVia t ok
  intro env so
  have ⟨n, hn⟩ : ∃ n, siteValue b.width (castRun env a b) (n % 2 ^ b.coins) (so a.width x) =
      siteValue b.width (fun y _ => tripVia a b y) 0 (so a.width x) := by
    cases v : so a.width x with
    | poison => exact ⟨0, rfl⟩
    | val y =>
      have ok := t.2.2.2 y.toNat y.isLt
      simp only [tripOK, Bool.and_eq_true] at ok
      obtain ⟨_, n, lt, eq⟩ := stepOK_run ok.1 t.2.2.1
      exact ⟨n, by simp only [siteValue, Nat.mod_eq_of_lt lt, eq]⟩
  rw [← hn]
  exact (FPOp.cast a b).step env e x n so

/-- The second conversion gives the operand of the first one, and the new side uses that operand. -/
theorem FPSim.truncate {D D' : Rel} {F : List OldFact} {a b : FPFormat} (t : Trip a b) {r e x y : Nat}
    (mem : decide (OldFact.via a b x e ∈ F) = true) (rel : D.related a.width x y = true)
    (ok : frameOK D [(a.width, r)] [] [(a.width, r, y)] [] [] D' = true) :
    FPSim D F [.cast b a r e] [] D' (keepFacts [.cast b a r e] F) := by
  intro env so sn hd hf rn run
  cases run
  have h : so b.width e = siteValue b.width (fun y _ => tripVia a b y) 0 (so a.width x) :=
    hf _ (of_decide_eq_true mem)
  have ⟨n, hn⟩ : ∃ n, siteValue a.width (castRun env b a) (n % 2 ^ a.coins) (so b.width e) = so a.width x := by
    rw [h]
    cases v : so a.width x with
    | poison => exact ⟨0, rfl⟩
    | val y =>
      have ok := t.2.2.2 y.toNat y.isLt
      simp only [tripOK, Bool.and_eq_true] at ok
      have lt' := (stepOK_run ok.1 t.2.2.1).1
      obtain ⟨_, n, lt, eq⟩ := stepOK_run ok.2 t.2.1
      refine ⟨n, ?_⟩
      simp only [siteValue, Nat.mod_eq_of_lt lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt', eq,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have run : Runs (compileAll env [.cast b a r e]) so (some (so.set a.width r
      (siteValue a.width (castRun env b a) (n % 2 ^ a.coins) (so b.width e)))) := (FPOp.cast b a).step env r e n so
  refine .inr ⟨_, sn, run, rfl, ?_, hf.keep run⟩
  refine hd.frame ok (Regs.keep_one so _ r _) (fun _ _ _ => rfl) ?_ (by simp) (by simp)
  intro w p q m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, hn]
  exact hd.related rel

/-! ## Constants -/

/-- The result of a square root that is not a NaN. -/
def FPFormat.rootExact (f : FPFormat) (x : Nat) : Option Nat := if f.isNaN x then none else f.root x

/-- `value`, or the NaN of the operands `xs` for the choice `n`, if no environment can change it. -/
def nanFixed (f : FPFormat) (value : Option Nat) (xs : List Nat) (n : Nat) : Option Nat :=
  match value with
  | some r => some r
  | none => if n / 2 % 4 = 3 then none else some (nanResult f (fun _ => false) (f.nans xs) n)

/-- The results of a conversion for an operand that is not a NaN: one for each reading of the open points. The square root
    of a negative number is a NaN, so `root` has no such list. -/
def FPOp.values (o : FPOp) (x n : Nat) : List Nat :=
  match o with
  | .cast a b => [castValue a b x]
  | .canon _ => [x]
  | .castIn i w u o a b => [castAt false false i w u o a b x n, castAt true false i w u o a b x n, castAt true true i w u o a b x n]
  | .canonIn i o f => [canonAt false false i o f x n, canonAt false true i o f x n, canonAt true false i o f x n,
      canonAt true true i o f x n]
  | .root _ => []
  | .int s v f => [intValue s v f x]

theorem FPOp.values_run {o : FPOp} (conv : ∀ f, o ≠ .root f) {x : Nat} (nan : o.from.isNaN x = false) (env : FPEnv) (n : Nat) :
    o.run env x n ∈ o.values x n := by
  cases o with
  | cast a b => have nan : a.isNaN x = false := nan; simp [FPOp.run, FPOp.values, castRun, nan]
  | canon f => have nan : f.isNaN x = false := nan; simp [FPOp.run, FPOp.values, canonRun, nan]
  | castIn i w u o a b =>
    have nan : a.isNaN x = false := nan
    simp only [FPOp.run, FPOp.values, GMIR.castIn, nan, Bool.false_eq_true, ite_false]
    cases env.widened <;> cases env.stepped <;> simp [castAt_direct true]
  | canonIn i o f =>
    have nan : f.isNaN x = false := nan
    simp only [FPOp.run, FPOp.values, GMIR.canonIn, nan, Bool.false_eq_true, ite_false]
    cases env.mandated <;> cases env.sameSign <;> simp
  | root f => exact absurd rfl (conv f)
  | int s v f => simp [FPOp.run, FPOp.values]

/-- A choice has two sides for a value that is not a NaN: keep a subnormal result, or flush it. `f64` to `bf16` can have two
    choices (`castAt`), so four numbers give each result. -/
theorem FPOp.values_mod (o : FPOp) (x n : Nat) : o.values x n = o.values x (n % 4) := by
  cases o with
  | cast | canon | root | int => rfl
  | castIn i w u o a b => simp only [FPOp.values, castAt_mod _ _ _ _ _ _ _ _ _ n]
  | canonIn i o f =>
    have same : ∀ (m : Flush) (y : Nat), m.output f y n = m.output f y (n % 4) := fun m y => by
      rw [m.output_mod _ _ n, m.output_mod _ _ (n % 4), show n % 4 % 2 = n % 2 by omega]
    simp only [FPOp.values, canonAt, Bool.false_eq_true, ite_false, ite_true, same]

/-- The results for each choice. -/
def FPOp.every (o : FPOp) (x : Nat) : List Nat := o.values x 0 ++ o.values x 1 ++ o.values x 2 ++ o.values x 3

theorem FPOp.values_all {o : FPOp} (conv : ∀ f, o ≠ .root f) {x : Nat} (nan : o.from.isNaN x = false) (env : FPEnv) (n : Nat) :
    o.run env x n ∈ o.every x := by
  have m := values_run conv nan env n
  rw [FPOp.values_mod] at m
  have d : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases d with d | d | d | d <;> rw [d] at m <;> simp [FPOp.every, m]

theorem FPOp.base_run {o : FPOp} {x : Nat} (nan : o.from.isNaN x = true) (env : FPEnv) (n : Nat) :
    o.run env x n = o.base.run env x n := by
  cases o with
  | cast | canon | root | int => rfl
  | castIn => exact castIn_nan nan n
  | canonIn => exact canonIn_nan nan n

/-- The only value of a list. -/
def single? : List Nat → Option Nat
  | [] => none
  | c :: cs => if cs.all (· == c) then some c else none

theorem single?_mem {xs : List Nat} {c y : Nat} (h : single? xs = some c) (m : y ∈ xs) : y = c := by
  cases xs with
  | nil => cases h
  | cons d ds =>
    simp only [single?] at h
    split at h
    · next a =>
      cases h
      rcases List.mem_cons.1 m with rfl | m
      · rfl
      · exact eq_of_beq (List.all_eq_true.1 a y m)
    · cases h

/-- The result for the operand `x` and the choice `n`, if no environment can change it. -/
def FPOp.fixed (o : FPOp) (x n : Nat) : Option Nat :=
  match o with
  | .cast a b => if a.isNaN x then
      (if n / 2 % 4 = 3 then none
        else some (nanResult b (fun _ => false) [(a.quietBit x, carry a b (a.payload x))] n))
    else some (castValue a b x)
  | .canon f => if f.isNaN x then none else some x
  | .root f => nanFixed f (f.rootExact x) [x] n
  | .int s v f => some (intValue s v f x)
  | .castIn _ _ _ _ a b => if a.isNaN x then
      (if n / 2 % 4 = 3 then none
        else some (nanResult b (fun _ => false) [(a.quietBit x, carry a b (a.payload x))] n))
    else single? (o.values x n)
  | .canonIn _ _ f => if f.isNaN x then none else single? (o.values x n)

theorem nanResult_fixed (f : FPFormat) (g : Nat → Bool) (ins : List (Nat × Nat)) {n : Nat} (h : n / 2 % 4 ≠ 3) :
    nanResult f g ins n = nanResult f (fun _ => false) ins n := by
  have : n / 2 % 4 < 4 := Nat.mod_lt _ (by decide)
  have d : n / 2 % 4 = 0 ∨ n / 2 % 4 = 1 ∨ n / 2 % 4 = 2 := by omega
  rcases d with d | d | d <;> simp only [nanResult, d]

theorem nanFixed_run {f : FPFormat} {value : Option Nat} {xs : List Nat} {n c : Nat} (h : nanFixed f value xs n = some c)
    (g : Nat → Bool) : (match (generalizing := false) value with | some r => r | none => nanResult f g (f.nans xs) n) = c := by
  cases value with
  | some r => simpa only [nanFixed, Option.some.injEq] using h
  | none =>
    simp only [nanFixed] at h
    split at h
    · cases h
    · next k => cases h; exact nanResult_fixed _ _ _ k

theorem FPOp.fixed_run {o : FPOp} {x n c : Nat} (h : o.fixed x n = some c) (env : FPEnv) : o.run env x n = c := by
  cases o with
  | cast a b =>
    simp only [FPOp.fixed] at h
    split at h
    · next nan =>
      split at h
      · cases h
      · next k => cases h; simp only [FPOp.run, castRun, nan, ite_true]; exact nanResult_fixed _ _ _ k
    · next nan => cases h; simp only [FPOp.run, castRun, nan, Bool.false_eq_true, ite_false]
  | canon f =>
    simp only [FPOp.fixed] at h
    split at h
    · cases h
    · next nan => cases h; simp only [FPOp.run, canonRun, nan, Bool.false_eq_true, ite_false]
  | root f => exact nanFixed_run h _
  | int s v f => simp only [FPOp.fixed, Option.some.injEq] at h; exact h
  | castIn i w u o a b =>
    simp only [FPOp.fixed] at h
    split at h
    · next nan =>
      split at h
      · cases h
      · next k =>
        cases h
        simp only [FPOp.run, castIn_nan nan, castRun, nan, ite_true]
        exact nanResult_fixed _ _ _ k
    · next nan => exact single?_mem h (FPOp.values_run (o := .castIn i w u o a b) (by rintro _ ⟨⟩) (by simpa [FPOp.from] using nan) env n)
  | canonIn i o f =>
    simp only [FPOp.fixed] at h
    split at h
    · cases h
    · next nan => exact single?_mem h (FPOp.values_run (o := .canonIn i o f) (by rintro _ ⟨⟩) (by simpa [FPOp.from] using nan) env n)

/-- The result does not depend on the choice and on the environment: it is not a NaN. -/
def FPOp.exact (o : FPOp) (x : Nat) : Option Nat :=
  match o with
  | .cast a b => if a.isNaN x then none else some (castValue a b x)
  | .canon f => if f.isNaN x then none else some x
  | .root f => f.rootExact x
  | .int s v f => some (intValue s v f x)
  | o => if o.from.isNaN x then none else single? (o.every x)

theorem FPOp.exact_run {o : FPOp} {x c : Nat} (h : o.exact x = some c) (env : FPEnv) (n : Nat) :
    o.run env x n = c := by
  cases o with
  | int s v f => simp only [FPOp.exact, Option.some.injEq] at h; exact h
  | root f =>
    simp only [FPOp.exact, FPFormat.rootExact] at h
    simp only [FPOp.run, rootRun, h]
  | cast | canon =>
    simp only [FPOp.exact] at h
    split at h <;> cases h
    rename_i nan
    simp only [FPOp.run, castRun, canonRun, nan, Bool.false_eq_true, ite_false]
  | castIn | canonIn =>
    simp only [FPOp.exact] at h
    split at h
    · cases h
    · next nan => exact single?_mem h (FPOp.values_all (by rintro _ ⟨⟩) (by simpa using nan) env n)

/-- An old conversion of a constant `n` gives the constant `c` with the choice `k`. The new side has
    `c` in each register of `ys`. -/
theorem FPSim.constant {D D' : Rel} {F : List OldFact} (o : FPOp) {d x n k c : Nat} {ys : List Nat}
    (value : (o.fixed (n % 2 ^ o.src) (k % 2 ^ o.coins) == some c) = true)
    (known : decide ((o.src, x, n) ∈ D.oldConst) = true)
    (same : (ys.all fun y => decide ((o.dst, y, c) ∈ D.newConst)) = true)
    (ok : frameOK D [(o.dst, d)] [] (ys.map fun y => (o.dst, d, y)) [(o.dst, d, c)] [] D' = true) :
    FPSim D F [o.inst d x] [] D' (keepFacts [o.inst d x] F) := by
  intro env so sn hd hf rn run
  cases run
  have r := o.step env d x k so
  have v : siteValue o.dst (o.run env) (k % 2 ^ o.coins) (so o.src x) = constVal o.dst c := by
    rw [hd.oldConst _ _ _ (of_decide_eq_true known)]
    simp only [siteValue, constVal, BitVec.toNat_ofNat, FPOp.fixed_run (eq_of_beq value) env]
  refine .inr ⟨_, sn, r, rfl, ?_, hf.keep r⟩
  refine hd.frame ok (Regs.keep_one so _ d _) (fun _ _ _ => rfl) ?_ ?_ (by simp)
  · intro w a b m
    simp only [List.mem_map, Prod.mk.injEq] at m
    obtain ⟨y, m, rfl, rfl, rfl⟩ := m
    have g := List.all_eq_true.1 same y m
    rw [Regs.set_same, v, hd.newConst _ _ _ (of_decide_eq_true g)]
    exact .refl _
  · intro w a b m
    simp only [List.mem_singleton, Prod.mk.injEq] at m
    obtain ⟨rfl, rfl, rfl⟩ := m
    rw [Regs.set_same, v]

/-- A new conversion of a constant that is not a NaN has one result. -/
theorem FPSim.newConstant {D D' : Rel} {F : List OldFact} (o : FPOp) {d y n c : Nat}
    (value : (o.exact (n % 2 ^ o.src) == some c) = true)
    (known : decide ((o.src, y, n) ∈ D.newConst) = true)
    (ok : frameOK D [] [(o.dst, d)] [] [] [(o.dst, d, c)] D' = true) :
    FPSim D F [] [o.inst d y] D' F := by
  intro env so sn hd hf rn run
  obtain ⟨k, e⟩ := run.single
  have v : siteValue o.dst (o.run env) (k % 2 ^ o.coins) (sn o.src y) = constVal o.dst c := by
    rw [hd.newConst _ _ _ (of_decide_eq_true known)]
    simp only [siteValue, constVal, BitVec.toNat_ofNat, FPOp.exact_run (eq_of_beq value) env]
  have e : rn = some (sn.set o.dst d (siteValue o.dst (o.run env) (k % 2 ^ o.coins) (sn o.src y))) :=
    e.symm.trans (o.writes env d y sn k)
  refine .inr ⟨so, _, .nil so, e, ?_, hf⟩
  refine hd.frame ok (fun _ _ _ => rfl) (Regs.keep_one sn _ d _) (by simp) (by simp) ?_
  intro w a b m
  simp only [List.mem_singleton, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  rw [Regs.set_same, v]

/-! ## Regions

The local claim of a changed region: it holds for each environment. -/

def FPValid (A B : List FPInst) (ins outs : List (Nat × Nat × Nat)) : Prop :=
  ∀ env, ChoiceValid (compileAll env A) (compileAll env B) ins outs

/-- The claim for one environment. `ns` are the new choices. One list `ms` of old choices must serve all outputs. -/
theorem ChoiceValid.of_fpRun {env : FPEnv} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (H : ∀ so sn : Regs, (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ∀ ns : List Nat,
      ∃ ms : List Nat, match fpRun env A ms so with
        | none => True
        | some to => ∃ tn, fpRun env B ns sn = some tn ∧
            ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)) :
    ChoiceValid (compileAll env A) (compileAll env B) ins outs := by
  intro so sn hin _ _ rn run
  obtain ⟨ns, e⟩ := runs_fpRun.1 run
  obtain ⟨ms, h⟩ := H so sn hin ns
  cases o : fpRun env A ms so with
  | none => exact .inl (runs_fpRun.2 ⟨ms, o⟩)
  | some to =>
    rw [o] at h
    obtain ⟨tn, en, out⟩ := h
    exact .inr ⟨to, tn, runs_fpRun.2 ⟨ms, o⟩, e.symm.trans en, out⟩

theorem FPValid.of_coins {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (H : ∀ env (so sn : Regs), (∀ x ∈ ins, GMIR.Refines (so x.1 x.2.1) (sn x.1 x.2.2)) → ∀ ns : List Nat,
      ∃ ms : List Nat, match fpRun env A ms so with
        | none => True
        | some to => ∃ tn, fpRun env B ns sn = some tn ∧
            ∀ o ∈ outs, GMIR.Refines (to o.1 o.2.1) (tn o.1 o.2.2)) : FPValid A B ins outs :=
  fun env => ChoiceValid.of_fpRun (H env)

/-- The side condition of a changed region. The kernel can decide it. -/
def fpRegionOK (D : Rel) (A B : List FPInst) (ins outs : List (Nat × Nat × Nat)) (D' : Rel) : Bool :=
  ins.all (fun x => D.related x.1 x.2.1 x.2.2) &&
  frameOK D (A.map FPInst.def) (B.map FPInst.def) outs [] [] D'

theorem ChoicesSim.fpRegion {env : FPEnv} {D D' : Rel} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (valid : ChoiceValid (compileAll env A) (compileAll env B) ins outs) (ok : fpRegionOK D A B ins outs D' = true) :
    ChoicesSim D (compileAll env A) (compileAll env B) D' := by
  refine .region valid ?_
  simp only [fpRegionOK, Bool.and_eq_true] at ok
  simp only [choiceRegionOK, compileAll_defs, ok.1, ok.2, subsetOf, List.all_nil, Bool.and_self]

theorem FPSim.region {D D' : Rel} {F : List OldFact} {A B : List FPInst} {ins outs : List (Nat × Nat × Nat)}
    (valid : FPValid A B ins outs) (ok : fpRegionOK D A B ins outs D' = true) : FPSim D F A B D' (keepFacts A F) := by
  intro env so sn hd hf rn run
  have sim : ChoicesSim D (compileAll env A) (compileAll env B) D' := .fpRegion (valid env) ok
  rcases sim so sn hd rn run with u | ⟨to, tn, a, e, ht⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht, hf.keep a⟩

/-! ## Functions -/

/-- One block. A fact about a result holds in one block only. -/
def FPBlockSim (Γ : Nat → Rel) (D : Rel) (o n : FPBlock) : Prop :=
  ∃ D' F, FPSim D [] o.insts n.insts D' F ∧ termOK Γ D' o.term n.term = true

theorem FPBlockSim.mk {Γ : Nat → Rel} {D D' : Rel} {F : List OldFact} {io inw : List FPInst} {xo xn : Jump}
    (sim : FPSim D [] io inw D' F) (term : termOK Γ D' xo xn = true) : FPBlockSim Γ D ⟨io, xo⟩ ⟨inw, xn⟩ :=
  ⟨D', F, sim, term⟩

inductive FPBlocksSim (Γ : Nat → Rel) : Nat → List FPBlock → List FPBlock → Prop where
  | nil (i : Nat) : FPBlocksSim Γ i [] []
  | cons {i : Nat} {o n : FPBlock} {os ns : List FPBlock} :
    FPBlockSim Γ (Γ i) o n → FPBlocksSim Γ (i+1) os ns → FPBlocksSim Γ i (o :: os) (n :: ns)

theorem FPBlocksSim.at {Γ : Nat → Rel} (env : FPEnv) {i : Nat} {os ns : List FPBlock} (h : FPBlocksSim Γ i os ns) :
    ChoiceBlocksSim Γ i (os.map (FPBlock.at env)) (ns.map (FPBlock.at env)) := by
  induction h with
  | nil i => exact .nil i
  | cons block _ ih =>
    obtain ⟨D', F, sim, term⟩ := block
    refine .cons (.mk (fun so sn hd rn run => ?_) term) ih
    rcases sim env so sn hd (fun _ m => by cases m) rn run with u | ⟨to, tn, a, e, ht, _⟩
    · exact .inl u
    · exact .inr ⟨to, tn, a, e, ht⟩

/-- The function-level theorem. -/
theorem FPProgram.refines_of_blocks {old new : FPProgram} (Γ : Nat → Rel) (entry : (Γ 0).entryOK = true)
    (blocks : FPBlocksSim Γ 0 old.blocks new.blocks) : old.Refines new :=
  fun env => ChoiceProgram.refines_of_blocks Γ entry (blocks.at env)

/-- A simulation without a fact at the start, for one environment. -/
theorem FPSim.choices {D D' : Rel} {F : List OldFact} {A B : List FPInst} (h : FPSim D [] A B D' F) (env : FPEnv) :
    ChoicesSim D (compileAll env A) (compileAll env B) D' := by
  intro so sn hd rn run
  rcases h env so sn hd (fun _ m => by cases m) rn run with u | ⟨to, tn, a, e, ht, _⟩
  · exact .inl u
  · exact .inr ⟨to, tn, a, e, ht⟩

theorem FPProgram.refines_at_of_block {env : FPEnv} {A B : List FPInst} {D : Rel} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    {da : [(⟨A, ja⟩ : FPBlock)].all FPBlock.direct = true} {db : [(⟨B, jb⟩ : FPBlock)].all FPBlock.direct = true}
    (sim : ChoicesSim {} (compileAll env A) (compileAll env B) D) (term : termOK (fun _ => {}) D ja jb = true) :
    ((⟨[⟨A, ja⟩], ha, da⟩ : FPProgram).at env).Refines ((⟨[⟨B, jb⟩], hb, db⟩ : FPProgram).at env) :=
  ChoiceProgram.refines_of_blocks (fun _ => {}) (by decide) (.cons (.mk sim term) (.nil _))

theorem FPProgram.refines_of_block {A B : List FPInst} {D : Rel} {F : List OldFact} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    {da : [(⟨A, ja⟩ : FPBlock)].all FPBlock.direct = true} {db : [(⟨B, jb⟩ : FPBlock)].all FPBlock.direct = true}
    (sim : FPSim {} [] A B D F) (term : termOK (fun _ => {}) D ja jb = true) :
    (⟨[⟨A, ja⟩], ha, da⟩ : FPProgram).Refines ⟨[⟨B, jb⟩], hb, db⟩ :=
  fun env => FPProgram.refines_at_of_block (sim.choices env) term

/-! ## Refutation of one block

GMIR/FPRefute.lean has the test that the production path uses. -/

/-- One target execution from `z`, and a proof that no source execution from `z`
    allows it. `ns` is arbitrary: the proof covers each source choice. -/
theorem FPProgram.not_refines_of_block {env : FPEnv} {A B : List FPInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    {da : [(⟨A, ja⟩ : FPBlock)].all FPBlock.direct = true} {db : [(⟨B, jb⟩ : FPBlock)].all FPBlock.direct = true} (z : Regs)
    (H : ∃ ms tn o', fpRun env B ms z = some tn ∧ jb.exec tn = .done o' ∧
      ∀ ns, ∃ to o, fpRun env A ns z = some to ∧ ja.exec to = .done o ∧ ¬ ObsRefines o o') :
    ¬ ((⟨[⟨A, ja⟩], ha, da⟩ : FPProgram).at env).Refines ((⟨[⟨B, jb⟩], hb, db⟩ : FPProgram).at env) := by
  obtain ⟨ms, tn, o', run, done, src⟩ := H
  have only : ∀ r, ((⟨[⟨A, ja⟩], ha, da⟩ : FPProgram).at env).StepTo (Program.init z) r →
      ∃ o, r = .done o ∧ ¬ ObsRefines o o' := by
    rintro r (⟨g, _⟩ | ⟨b, m, g, rs, e⟩)
    · cases g
    · cases g
      obtain ⟨ns, x⟩ := (runs_fpRun (env := env) (A := A)).1 rs
      obtain ⟨to, o, x', d, no⟩ := src ns
      refine ⟨o, ?_, no⟩
      rw [e, ← x]
      exact (congrArg (Jump.after ja) x').trans d
  refine ChoiceProgram.not_refines_of_allDone (z := z) (n := 1) (t := .ret [] o') ?_ ?_
  · refine ⟨fun st => ?_, fun o st al => ?_, fun d st => ?_⟩
    · obtain ⟨_, e, _⟩ := only _ st; cases e
    · obtain ⟨_, e, no⟩ := only _ st
      cases e
      exact no (al : ([] : List Empty) = [] ∧ ObsRefines o o').2
    · obtain ⟨_, e, _⟩ := only _ st; cases e
  · refine ⟨Program.init z, ⟨0, .refl _⟩,
      Or.inr ⟨_, some tn, rfl, (runs_fpRun (env := env) (A := B)).2 ⟨ms, run⟩, ?_⟩, rfl⟩
    exact done.symm

theorem FPProgram.refuted_of_block {A B : List FPInst} {ja jb : Jump}
    {ha : closedTerms ([(⟨A, ja⟩ : FPBlock)].map FPBlock.term) = true}
    {hb : closedTerms ([(⟨B, jb⟩ : FPBlock)].map FPBlock.term) = true}
    {da : [(⟨A, ja⟩ : FPBlock)].all FPBlock.direct = true} {db : [(⟨B, jb⟩ : FPBlock)].all FPBlock.direct = true} (z : Regs)
    (H : ∀ env, ∃ ms tn o', fpRun env B ms z = some tn ∧ jb.exec tn = .done o' ∧
      ∀ ns, ∃ to o, fpRun env A ns z = some to ∧ ja.exec to = .done o ∧ ¬ ObsRefines o o') :
    (⟨[⟨A, ja⟩], ha, da⟩ : FPProgram).Refuted ⟨[⟨B, jb⟩], hb, db⟩ :=
  fun env _ => FPProgram.not_refines_of_block z (H env)

/-! ## Programs without a site

A function with bit operations only is a `Program`, and its claim is the same. -/

def _root_.GMIR.ChoiceProgram.withFP (p : ChoiceProgram) : FPProgram where
  blocks := p.blocks.map fun b => ⟨b.insts.map .base, b.term⟩
  closed := by
    have h := p.closed
    rw [List.map_map]
    exact h
  direct := by simp [FPBlock.direct, FPInst.direct]

theorem ChoiceProgram.withFP_at (p : ChoiceProgram) (env : FPEnv) : p.withFP.at env = p := by
  refine ChoiceProgram.ext ?_
  simp only [FPProgram.at, ChoiceProgram.withFP, List.map_map]
  conv => rhs; rw [← List.map_id p.blocks]
  refine List.map_congr_left fun b _ => ?_
  exact congrArg (ChoiceBlock.mk · b.term) (compileAll_base env b.insts)

theorem fpProgram_choice {old new : ChoiceProgram} : old.withFP.Refines new.withFP ↔ old.Refines new := by
  constructor
  · intro h
    have x := h .none
    rwa [ChoiceProgram.withFP_at, ChoiceProgram.withFP_at] at x
  · intro h env
    rw [ChoiceProgram.withFP_at, ChoiceProgram.withFP_at]
    exact h

/-- A function without a choice is a `Program`. -/
def _root_.GMIR.Program.withFP (p : Program) : FPProgram := p.withChoices.withFP

theorem Program.withFP_at (p : Program) (env : FPEnv) : p.withFP.at env = p.withChoices :=
  ChoiceProgram.withFP_at p.withChoices env

theorem fpProgram_det {old new : Program} : old.withFP.Refines new.withFP ↔ old.Refines new :=
  fpProgram_choice.trans Program.withChoices_refines

/-- A refutation of the `Program` claim holds for each environment. -/
theorem fpProgram_det_refuted {old new : Program} : old.withFP.Refuted new.withFP ↔ ¬ old.Refines new := by
  constructor
  · exact fun h r => h.not_refines (fpProgram_det.2 r)
  · intro h env _ r
    rw [Program.withFP_at, Program.withFP_at] at r
    exact h (Program.withChoices_refines.1 r)

/-! ## Bit operations

The importer writes `G_FNEG` and `G_FABS` as integer instructions. These theorems state that the
instructions have the meaning of `FPBits.signOp`. A sign operation changes no other bit, so a
signaling NaN stays signaling (29A07). -/

theorem neg_xor {w : Nat} (e : Env) (a : Expr w) :
    (Expr.bin .xor a (.lit (BitVec.intMin w))).eval e = FPBits.signOp true (a.eval e) := by
  simp only [Expr.eval]
  cases a.eval e <;> rfl

theorem abs_and {w : Nat} (e : Env) (a : Expr w) :
    (Expr.bin .and a (.lit (~~~(BitVec.intMin w)))).eval e = FPBits.signOp false (a.eval e) := by
  simp only [Expr.eval]
  cases a.eval e <;> rfl

/-- The masks that `integration/families/floats.py` writes. -/
theorem sign_masks : ∀ f ∈ FPFormat.all, (BitVec.intMin f.width).toNat = 2 ^ (f.width - 1) ∧
    (~~~(BitVec.intMin f.width)).toNat = 2 ^ (f.width - 1) - 1 := by decide +kernel

/-! ## Report -/

def FPInst.json : FPInst → Json
  | .base i => i.json
  | .cast a b dst src => toJson [toJson "cast", toJson a.name, toJson b.name, toJson dst, toJson src]
  | .canon f dst src => toJson [toJson "canon", toJson f.name, toJson dst, toJson src]
  | .arith op f dst a b => toJson [toJson "arith", toJson op.name, toJson f.name, toJson dst, toJson a, toJson b]
  | .root f dst src => toJson [toJson "root", toJson f.name, toJson dst, toJson src]
  | .int s v f dst src => toJson [toJson "int", toJson s, toJson v, toJson f.name, toJson dst, toJson src]
  | .castIn i w u o a b dst src => toJson [toJson "castIn", toJson i.name, toJson w.name, toJson u.name, toJson o.name,
      toJson a.name, toJson b.name, toJson dst, toJson src]
  | .canonIn i o f dst src => toJson [toJson "canonIn", toJson i.name, toJson o.name, toJson f.name, toJson dst, toJson src]
  | .wide (.extremeIn i u op f) dst a b c =>
    toJson [toJson "wideIn", toJson i.name, toJson u.name, toJson op.name, toJson f.name, toJson dst, toJson a, toJson b, toJson c]
  | .wide (.integral i u op f) dst a b c =>
    toJson [toJson "wideIn", toJson i.name, toJson u.name, toJson op.name, toJson f.name, toJson dst, toJson a, toJson b, toJson c]
  | .wide (.moded i u op f) dst a b c =>
    toJson [toJson "wideIn", toJson i.name, toJson u.name, toJson op.name, toJson f.name, toJson dst, toJson a, toJson b, toJson c]
  | .wide o dst a b c =>
    toJson [toJson "wide", toJson o.name, toJson o.format.name, toJson dst, toJson a, toJson b, toJson c]
  | .mark (.flip f) dst src => toJson [toJson "flip", toJson f.name, toJson dst, toJson src]
  | .mark (.hole L f) dst src => toJson [toJson "hole", toJson L.op, toJson (L.flags.map FPPermit.name),
      toJson f.name, toJson dst, toJson src]
  | .rewrite R dst x a b => toJson [toJson "rewrite", toJson (R.flags.map FPPermit.name), toJson R.text, toJson R.f.name,
      toJson dst, toJson x, toJson a, toJson b]

/-- `integration/region_float.py` computes the same document from the graph. -/
def FPProgram.json (p : FPProgram) : Json :=
  Json.mkObj [("schema", "LeanFPProgram/v1"), ("blocks", toJson (p.blocks.map fun b =>
    Json.mkObj [("insts", toJson (b.insts.map FPInst.json)), ("term", b.term.json)]))]

end GMIR
