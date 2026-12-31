import GMIR

namespace PreISelComposition
open GMIR

-- Read all incoming values in the predecessor state, including poison.
def swapPhis : List Inst := [⟨32, 0, .input 1⟩, ⟨32, 1, .input 0⟩]
def stalePhi : List Inst := [⟨32, 0, .input 1⟩, ⟨32, 1, .input 1⟩]

theorem simultaneous (s : Regs) :
    transfer swapPhis s 32 0 = s 32 1 ∧ transfer swapPhis s 32 1 = s 32 0 ∧
    transfer swapPhis.reverse s 32 0 = s 32 1 ∧ transfer swapPhis.reverse s 32 1 = s 32 0 ∧
    transfer stalePhi s 32 1 = s 32 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def inversionPost : Rel := { kill := killSet [2, 3], flips := [(4, 3)] }

example : InstsSim {} [] [⟨1, 2, .lit 1⟩, ⟨1, 3, .bin .xor (.input 4) (.input 2)⟩] inversionPost :=
  EdgeContract.invert (D := {}) (D' := inversionPost) 4 4 2 3 (by decide +kernel)

-- The same exit has no PHIs. The other edge must establish both live pairs.
def afterExchange : Rel := { kill := killSet [0, 1, 2, 3], pairs := [(32, 0, 0), (32, 1, 1)] }

def checkInvertedTransfer (d : Rel) (phis : List Inst) : Bool :=
  memoryTermOK {frames := []} (fun _ => afterExchange) (fun _ => {}) d {}
    (.brcond 4 1 swapPhis 2 []) (.brcond 3 2 [] 1 phis)

example : checkInvertedTransfer inversionPost swapPhis.reverse = true := by decide +kernel
example : checkInvertedTransfer inversionPost stalePhi = false := by decide +kernel
example : checkInvertedTransfer { inversionPost with flips := [] } swapPhis.reverse = false := by decide +kernel

-- A successor can require the source condition on its own edge only.
def checkTakenFact (taken : Bool) : Bool :=
  memoryTermOK {frames := []} (fun _ => inversionPost) (fun n => if n = 1 then ({} : MemRel).taken 4 taken else {})
    inversionPost {} (.brcond 4 1 [] 2 []) (.brcond 3 2 [] 1 [])

example : checkTakenFact true = true ∧ checkTakenFact false = false := by decide +kernel

end PreISelComposition
