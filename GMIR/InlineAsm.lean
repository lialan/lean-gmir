import Std

namespace GMIR.InlineAsm

/-- The same side-effecting assembly may observe all 32 bits. Its execution
    relation includes the observable state before and after the instruction. -/
abbrev Exec (State : Type) := State → BitVec 32 → State → BitVec 32 → Prop

/-- The =v,v contract specifies only the low half of each register. -/
def contract (run : Exec State) (s : State) (x : BitVec 16) (t : State) (y : BitVec 16) :=
  ∃ a b, a.setWidth 16 = x ∧ run s a t b ∧ b.setWidth 16 = y

/-- Bitcasts and copies preserve the representation, including NaN payloads. -/
def lowered (run : Exec State) (s : State) (x : BitVec 16) (t : State) (y : BitVec 16) :=
  ∃ (hi : BitVec 16) (b : BitVec 32), run s (hi ++ x) t b ∧ b.extractLsb' 0 16 = y

theorem glue (run : Exec State) (s : State) (x : BitVec 16) (t : State) (y : BitVec 16) :
    contract run s x t y ↔ lowered run s x t y := by
  constructor
  · rintro ⟨a, b, rfl, exec, rfl⟩
    refine ⟨a.extractLsb' 16 16, b, ?_, ?_⟩
    · rw [BitVec.setWidth_eq_extractLsb' (by decide),
          BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 16)]
      exact exec
    · exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm
  · rintro ⟨hi, b, exec, rfl⟩
    refine ⟨hi ++ x, b, ?_, exec, BitVec.setWidth_eq_extractLsb' (by decide)⟩
    rw [BitVec.setWidth_eq_extractLsb' (by decide), BitVec.extractLsb'_append_eq_right]

end GMIR.InlineAsm
