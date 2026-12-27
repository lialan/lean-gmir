import RegionCore.Behavior

/-! Bounded termination for the choice and memory refutation checkers. -/
namespace GMIR
open RegionCore

/-- Each execution from `c` returns within `n` steps, and `P` holds for each
    observation. So the source has no undefined behavior and no divergence. -/
def AllDone (p : NMachine Empty) (P : p.Obs → Prop) : Nat → p.State → Prop
  | 0, _ => False
  | n+1, c => ¬ p.step c .undef ∧ (∀ o, p.step c (.done o) → P o) ∧
      ∀ d, p.step c (.next d) → AllDone p P n d

theorem AllDone.follow {p : NMachine Empty} {P : p.Obs → Prop} :
    ∀ {k n : Nat} {c t : p.State}, AllDone p P n c → p.Steps k c t →
      ∃ m, AllDone p P m t ∧ m + k = n
  | 0, n, c, t, h, st => by
    have e : c = t := NMachine.Steps.zero_eq st
    rw [← e]
    exact ⟨n, h, rfl⟩
  | k+1, 0, c, t, h, st => False.elim h
  | k+1, n+1, c, t, h, st => by
    obtain ⟨_, _, later⟩ := h
    obtain ⟨u, hs, rest⟩ := NMachine.Steps.succ_cases st
    obtain ⟨m, a, e⟩ := AllDone.follow (later u hs) rest
    exact ⟨m, a, by omega⟩

theorem AllDone.returns {p : NMachine Empty} {P : p.Obs → Prop} {n : Nat} {c : p.State}
    (h : AllDone p P n c) : ∀ s : Outcome Empty p.Obs, p.behaviors c s →
      ∃ o, s = .ret [] o ∧ P o
  | .ret l o, ⟨t, ⟨k, st⟩, d, e⟩ => by
    obtain ⟨m, a, _⟩ := h.follow st
    cases m with
    | zero => exact False.elim a
    | succ m =>
      obtain ⟨_, result, _⟩ := a
      have silent : p.log t = [] := by
        cases p.log t with
        | nil => rfl
        | cons ev _ => exact nomatch ev
      exact ⟨o, congrArg (fun l => Outcome.ret l o) (e.symm.trans silent), result o d⟩
  | .ub l, ⟨t, ⟨k, st⟩, d, _⟩ => by
    obtain ⟨m, a, _⟩ := h.follow st
    cases m with
    | zero => exact False.elim a
    | succ m =>
      obtain ⟨safe, _⟩ := a
      exact absurd d safe
  | .div d, ⟨f, path, _⟩ => by
    have st := path.steps 0 n
    rw [path.1] at st
    obtain ⟨m, a, e⟩ := h.follow st
    have z : m = 0 := by omega
    subst z
    exact False.elim a

def checkResult {S O : Type} (P : O → Bool) (next : S → Bool) : Step S O → Bool
  | .undef => false
  | .done o => P o
  | .next d => next d

/-- It suffices to check any list covering the possible results of one block.
    The two checkers enumerate different kinds of intermediate state. -/
theorem AllDone.of_all {p : NMachine Empty} {P : p.Obs → Bool}
    {n : Nat} {c : p.State} {α : Type} {states : List α} {finish : α → Step p.State p.Obs}
    {next : p.State → Bool}
    (cover : ∀ r, p.step c r → ∃ m, m ∈ states ∧ finish m = r)
    (checked : ∀ m, m ∈ states → checkResult P next (finish m) = true)
    (later : ∀ {d}, next d = true → AllDone p (fun o => P o = true) n d) :
    AllDone p (fun o => P o = true) (n+1) c := by
  have valid (r) (h : p.step c r) : checkResult P next r = true := by
    obtain ⟨m, hm, rfl⟩ := cover r h
    exact checked m hm
  exact ⟨fun h => Bool.false_ne_true (valid _ h), fun o h => valid _ h, fun d h => later (valid _ h)⟩

end GMIR
