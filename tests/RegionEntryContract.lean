import GMIR

open GMIR

namespace EntryChecks

def physical : EntryContract := ⟨[(32, 0)]⟩

example : EntryContract.Holds physical (entryRegs [(32, 0, 0)]) :=
  EntryContract.of_entryRegs physical (by decide)

example : ¬ EntryContract.Holds physical (entryRegs []) := by
  intro h
  obtain ⟨_, hx⟩ := h 32 0 (by decide)
  simp [entryRegs] at hx

-- The old poison-only witness cannot distinguish x & 0 from zero at entry.
example (z : Regs) (h : EntryContract.Holds physical z) : band (z 32 0) (.val 0) = .val 0 := by
  obtain ⟨_, hx⟩ := h 32 0 (by decide)
  simp [hx, band, strict]

-- The same identity is false for a general region input.
example : band (.poison : Value 32) (.val 0) ≠ .val 0 := by decide

end EntryChecks
