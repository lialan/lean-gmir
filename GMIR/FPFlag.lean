import GMIR.FPExtreme

/-!
The fast-math flags that give an instruction more results (Phase 2.9, C2, 29C10 to 29C15).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Fast-Math Flags" and "Rewrite-based flags".

| Instruction | Flag | Results |
|---|---|---|
| `flip` | `nsz` | the operand, and the zero of the other sign if the operand is a zero |
| `hole` | `contract`, `reassoc`, `arcp`, `afn` | the operand, and each value of `FPEnv.passive` for a flag of the licence |
| `FPRewrite` | the same four | each value of `FPEnv.active` for the expression and its operands |

`nsz`: "the sign bit of 0.0 or -0.0 input operands can be non-deterministically flipped". One execution of the
instruction makes one choice for each operand, so all users of the result see the same one.

The rewrite flags "allow expressions, potentially containing multiple non-consecutive instructions, to be rewritten into
alternative instructions". The importer writes the rewrites that the model knows as ordinary instructions and a choice between
their results. The pin does not list the others, so their results are fields of `FPEnv`:

* `FPEnv.active`: the flag permits a rewrite in THIS function, because the expression has a second instruction with the flag, or
  because the flag needs no second one. Nothing is known about the value, so there is no refutation that depends on it. The
  importer writes an `FPRewrite` and a choice between its result and the ordinary one.
* `FPEnv.passive`: this instruction alone permits nothing. A later pass could use its flag together with another one. A proof
  holds for each value of this field, so a new function cannot have a flag that the old one does not have. A refutation is
  about environments without it (`FPEnv.Idle`), because the pin says that ALL instructions of the expression need the flag.

A claim holds for each environment. So a `hole` of the new function needs a `hole` of the old one that covers it
(`Licence.covers`), and an `FPRewrite` of the new function needs one of the old function with the same text and with equal
operands (`FPSim.rewrite` in GMIR/FPFlagRules.lean). The ordinary results can be equal although the operands are not: 0 / 1 and
0 / 2^-128 are +0, but 0 * (1 / 2^-128) is a NaN. So the operands are arguments of `FPEnv.active`.
-/

namespace GMIR

/-! ## `nsz` -/

/-- An odd choice changes the sign of a zero. -/
def flipRun (f : FPFormat) (x n : Nat) : Nat :=
  if f.isZero x && n % 2 == 1 then f.zero (1 - f.sign x) else x

theorem flipRun_other {f : FPFormat} {x : Nat} (h : f.isZero x = false) (n : Nat) : flipRun f x n = x := by
  simp only [flipRun, h, Bool.false_and, Bool.false_eq_true, ite_false]

theorem flipRun_even (f : FPFormat) (x : Nat) {n : Nat} (h : n % 2 = 0) : flipRun f x n = x := by
  simp only [flipRun, h, Nat.reduceBEq, Bool.and_false, Bool.false_eq_true, ite_false]

/-! ## Licences -/

/-- The rewrite flags of one instruction. -/
structure Licence where
  op : String
  flags : List FPPermit
  deriving DecidableEq

/-- `L` permits each result that `M` permits. -/
def Licence.covers (L M : Licence) : Bool := L.op == M.op && M.flags.all (L.flags.contains ·)

/-- An even choice keeps the value. An odd one names a flag and a number for `FPEnv.passive`. -/
def holeRun (env : FPEnv) (L : Licence) (x n : Nat) : Nat :=
  if n % 2 = 0 then x else
    if FPPermit.ofChoice (n / 2) ∈ L.flags then env.passive (FPPermit.ofChoice (n / 2)) L.op x (n / 8) else x

/-- No instruction uses a flag that only a later pass could use. -/
def FPEnv.Idle (env : FPEnv) : Prop := ∀ p op x n, env.passive p op x n = x

theorem holeRun_even (env : FPEnv) (L : Licence) (x : Nat) {n : Nat} (h : n % 2 = 0) : holeRun env L x n = x := by
  simp only [holeRun, h, ite_true]

theorem holeRun_idle {env : FPEnv} (idle : env.Idle) (L : Licence) (x n : Nat) : holeRun env L x n = x := by
  simp only [holeRun, idle _ _ _ _, ite_self]

/-- The old instruction can select each result of the new one. -/
theorem holeRun_covers {L M : Licence} (h : L.covers M = true) (env : FPEnv) (x n : Nat) :
    holeRun env L x n = holeRun env M x n ∨ holeRun env L x 0 = holeRun env M x n := by
  simp only [Licence.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨op, flags⟩ := h
  have zero : holeRun env L x 0 = x := holeRun_even env L x rfl
  rw [zero]
  simp only [holeRun, op]
  by_cases e : n % 2 = 0
  · exact .inr (by rw [ite_eq_left e])
  · by_cases m : FPPermit.ofChoice (n / 2) ∈ M.flags
    · exact .inl (by simp only [e, m, flags _ m, ite_true, ite_false])
    · exact .inr (by simp only [e, m, ite_false])

/-! ## Rewrites without a rule -/

/-- The rewrites of one expression that the model does not know. `flags` has the flags that permit one in this function. `text`
    is the complete expression: the operation, its type, all its flags, the type of each operand, each constant, and the operands
    that are one register. For an expression that the importer cannot describe, `text` names the function and the instruction. -/
structure FPRewrite where
  flags : List FPPermit
  text : String
  f : FPFormat
  deriving DecidableEq

namespace FPRewrite

def key (R : FPRewrite) : String :=
  "FP_REWRITE:" ++ R.f.name ++ ":" ++ String.intercalate "," (R.flags.map FPPermit.name) ++ ":" ++ R.text

/-- Two bits for the flag, and one number for each value of the format. -/
def coins (R : FPRewrite) : Nat := 2 + R.f.width

/-- A result for the ordinary value `x` and the operands `a` and `b`. All three select the set of results. -/
def run (env : FPEnv) (R : FPRewrite) (x a b n : Nat) : Nat :=
  if FPPermit.ofChoice n ∈ R.flags then env.active (FPPermit.ofChoice n) R.text [x, a, b] (n / 4) else x

end FPRewrite

/-! ## Marks -/

/-- An instruction that the importer writes for a flag. It has one operand, and its operand is always one of its results. -/
inductive FPMark where
  | flip (f : FPFormat)
  | hole (L : Licence) (f : FPFormat)
  deriving DecidableEq

namespace FPMark

def format : FPMark → FPFormat
  | flip f | hole _ f => f

def names (ps : List FPPermit) : String := String.intercalate "," (ps.map FPPermit.name)

def key : FPMark → String
  | flip f => "FP_FLIP:" ++ f.name
  | hole L f => "FP_HOLE:" ++ f.name ++ ":" ++ L.op ++ ":" ++ names L.flags

/-- One bit for `flip`. A hole has three bits for its choice and one number for each value of the format. -/
def coins : FPMark → Nat
  | flip _ => 1
  | hole _ f => 3 + f.width

def run (env : FPEnv) : FPMark → Nat → Nat → Nat
  | flip f => flipRun f
  | hole L _ => holeRun env L

theorem run_zero (env : FPEnv) (m : FPMark) (x : Nat) : m.run env x 0 = x := by
  cases m with
  | flip f => exact flipRun_even f x rfl
  | hole L f => exact holeRun_even env L x rfl

/-- The old mark has each result of the new one. -/
def covers : FPMark → FPMark → Bool
  | flip f, flip g => f == g
  | hole L f, hole M g => f == g && L.covers M
  | _, _ => false

theorem covers_run {m k : FPMark} (h : m.covers k = true) (env : FPEnv) (x n : Nat) :
    m.format = k.format ∧ m.coins = k.coins ∧ (m.run env x n = k.run env x n ∨ m.run env x 0 = k.run env x n) := by
  cases m with
  | flip f => cases k with
    | flip g => cases eq_of_beq h; exact ⟨rfl, rfl, .inl rfl⟩
    | hole => cases h
  | hole L f => cases k with
    | flip => cases h
    | hole M g =>
      simp only [covers, Bool.and_eq_true] at h
      cases eq_of_beq h.1
      exact ⟨rfl, rfl, holeRun_covers h.2 env x n⟩

end FPMark
end GMIR
