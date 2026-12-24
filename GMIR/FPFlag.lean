import GMIR.FPExtreme

/-!
The fast-math flags that give an instruction more results (Phase 2.9, C2, 29C10 to 29C15).

Model pin: LLVM 37a1706d0eac1774701a0a44d9fb4fa542f56fde, LangRef.md, "Fast-Math Flags" and "Rewrite-based flags".

| Mark | Flag | Results |
|---|---|---|
| `flip` | `nsz` | the operand, and the zero of the other sign if the operand is a zero |
| `hole` | `contract`, `reassoc`, `arcp`, `afn` | the operand, and each value of `FPEnv` for a flag of the licence |

`nsz`: "the sign bit of 0.0 or -0.0 input operands can be non-deterministically flipped". One execution of the
instruction makes one choice for each operand, so all users of the result see the same one.

The rewrite flags "allow expressions, potentially containing multiple non-consecutive instructions, to be rewritten into
alternative instructions". The importer writes the rewrites that the model knows as ordinary instructions and a choice between
their results. A `hole` stands for all other rewrites. The pin does not list them, so their results are fields of `FPEnv`:

* `FPEnv.active`: the flag permits a rewrite in THIS function, because the expression has a second instruction with the flag, or
  because the flag needs no second one. Nothing is known about the value, so there is no refutation that depends on it.
* `FPEnv.passive`: this instruction alone permits nothing. A later pass could use its flag together with another one. A proof
  holds for each value of this field, so a new function cannot have a flag that the old one does not have. A refutation is
  about environments without it (`FPEnv.Idle`), because the pin says that ALL instructions of the expression need the flag.

A claim holds for each environment. So a hole of the new function needs a hole of the old one that covers it (`Licence.covers`).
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

/-- The rewrite flags of one instruction. `active` has those that permit a rewrite in this function, each one with a text for
    the expression: the opcode, and the opcodes with the same flag that this instruction reads from and that read from it. -/
structure Licence where
  op : String
  flags : List FPPermit
  active : List (FPPermit × String)
  deriving DecidableEq

/-- `L` permits each result that `M` permits. -/
def Licence.covers (L M : Licence) : Bool :=
  L.op == M.op && M.flags.all (L.flags.contains ·) && M.active.all fun a => L.active.lookup a.1 == some a.2

/-- An even choice keeps the value. An odd one names a flag, one of the two fields, and a number for that field. -/
def holeRun (env : FPEnv) (L : Licence) (x n : Nat) : Nat :=
  if n % 2 = 0 then x else
    let p := FPPermit.ofChoice (n / 2)
    if n / 8 % 2 = 0 then if p ∈ L.flags then env.passive p L.op x (n / 16) else x
    else match L.active.lookup p with
      | some e => env.active p e x (n / 16)
      | none => x

/-- No instruction uses a flag that only a later pass could use. -/
def FPEnv.Idle (env : FPEnv) : Prop := ∀ p op x n, env.passive p op x n = x

theorem holeRun_even (env : FPEnv) (L : Licence) (x : Nat) {n : Nat} (h : n % 2 = 0) : holeRun env L x n = x := by
  simp only [holeRun, h, ite_true]

theorem holeRun_idle {env : FPEnv} (idle : env.Idle) {L : Licence} (none : L.active = []) (x n : Nat) :
    holeRun env L x n = x := by
  simp only [holeRun, none, List.lookup_nil, idle _ _ _ _, ite_self]

/-- The old instruction can select each result of the new one. -/
theorem holeRun_covers {L M : Licence} (h : L.covers M = true) (env : FPEnv) (x n : Nat) :
    holeRun env L x n = holeRun env M x n ∨ holeRun env L x 0 = holeRun env M x n := by
  simp only [Licence.covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  have found : ∀ {l : List (FPPermit × String)} {p : FPPermit} {e : String}, l.lookup p = some e → (p, e) ∈ l := by
    intro l p e h
    induction l with
    | nil => cases h
    | cons a l ih =>
      rw [List.lookup_cons] at h
      split at h
      · next q => cases h; rw [eq_of_beq q]; exact .head _
      · exact .tail _ (ih h)
  obtain ⟨⟨op, flags⟩, active⟩ := h
  have zero : holeRun env L x 0 = x := holeRun_even env L x rfl
  rw [zero]
  simp only [holeRun, op]
  by_cases e : n % 2 = 0
  · exact .inr (by rw [ite_eq_left e])
  · by_cases b : n / 8 % 2 = 0
    · by_cases m : FPPermit.ofChoice (n / 2) ∈ M.flags
      · exact .inl (by simp only [e, b, m, flags _ m, ite_true, ite_false])
      · exact .inr (by simp only [e, b, m, ite_true, ite_false])
    · cases m : M.active.lookup (FPPermit.ofChoice (n / 2)) with
      | some t => exact .inl (by simp only [e, b, active _ (found m), ite_false])
      | none => exact .inr (by simp only [e, b, ite_false])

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
  | hole L f => "FP_HOLE:" ++ f.name ++ ":" ++ L.op ++ ":" ++ names L.flags ++ ":" ++
      String.intercalate "," (L.active.map fun a => a.1.name ++ "=" ++ a.2)

/-- One bit for `flip`. A hole has four bits for its choice and one number for each value of the format. -/
def coins : FPMark → Nat
  | flip _ => 1
  | hole _ f => 4 + f.width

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
