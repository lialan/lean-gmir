import GMIR.FPProgram

/-!
Claims about functions with one block and floating-point sites, from their executions (Phase 2.9, C2).

`refines_of_runs` needs, for each choice list of the new function, one choice list of the old function that serves ALL
observed registers. `refines_of_entry` is the same with one entry state for both functions, and it has no limit for the
register numbers. `refuted_of_run` needs one execution of the new function that no choice list of the old function
allows. Both compare the complete function, so there is no relation between register numbers to give.
-/

namespace GMIR
open RegionCore

/-- A function with one block. `obs` are the observed registers. -/
def oneBlock (tag : String) (obs : List (Nat × Nat)) (A : List FPInst)
    (direct : A.all FPInst.direct = true := by fp_direct) : FPProgram :=
  ⟨[⟨A, .ret tag obs⟩], rfl, FPBlock.direct_one direct⟩

/-- After the block: the observed registers are related, and nothing is known about the first 64 registers. -/
def afterBlock (obs : List (Nat × Nat)) : Rel := { kill := 0xffffffffffffffff, pairs := obs.map fun o => (o.1, o.2, o.2) }

/-- `ins` are the registers that the two functions read before a write. -/
theorem refines_of_runs {tag : String} {obs ins : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true}
    (ok : fpRegionOK {} A B (ins.map fun i => (i.1, i.2, i.2)) (obs.map fun o => (o.1, o.2, o.2)) (afterBlock obs) = true)
    (term : termOK (fun _ => {}) (afterBlock obs) (.ret tag obs) (.ret tag obs) = true)
    (H : ∀ env (so sn : Regs), (∀ i ∈ ins, GMIR.Refines (so i.1 i.2) (sn i.1 i.2)) → ∀ ns : List Nat,
      ∃ ms to tn, fpRun env A ms so = some to ∧ fpRun env B ns sn = some tn ∧
        ∀ o ∈ obs, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) :
    (oneBlock tag obs A da).Refines (oneBlock tag obs B db) := by
  refine FPProgram.refines_of_block (.region (.of_coins fun env so sn hin ns => ?_) ok) term
  obtain ⟨ms, to, tn, ea, eb, out⟩ := H env so sn (fun i m => hin _ (List.mem_map.2 ⟨i, m, rfl⟩)) ns
  refine ⟨ms, ?_⟩
  rw [ea]
  refine ⟨tn, eb, fun o m => ?_⟩
  obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
  exact out p mp

theorem related_seen {to tn : Regs} : ∀ {os : List (Nat × Nat)}, (∀ o ∈ os, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) →
    SeenAll (os.map fun (w, r) => ⟨w, r, to w r⟩) (os.map fun (w, r) => ⟨w, r, tn w r⟩)
  | [], _ => trivial
  | _ :: _, h => ⟨⟨rfl, rfl, h _ (.head _)⟩, related_seen fun o m => h o (.tail _ m)⟩

/-- Both functions start from one register file `s`. The old function can have undefined behavior there. -/
theorem refines_of_entry_on {P : Regs → Prop} {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true}
    (H : ∀ env (s : Regs), P s → ∀ ns : List Nat, ∃ ms, fpRun env A ms s = none ∨ ∃ to tn, fpRun env A ms s = some to ∧
      fpRun env B ns s = some tn ∧ ∀ o ∈ obs, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) :
    (oneBlock tag obs A da).RefinesOn (oneBlock tag obs B db) P := by
  intro env z hz
  refine ChoiceProgram.refines_of_steps (old := (oneBlock tag obs A da).at env)
    (new := (oneBlock tag obs B db).at env) (io := fun _ => Program.init z) (inw := fun _ => Program.init z)
    (fun c c' => c' = c ∧ P c'.regs) (fun _ => ⟨rfl, hz⟩) ?_ z trivial
  rintro c c' ⟨e, hp⟩ u r' st
  subst e
  rcases st with ⟨g, _⟩ | ⟨b, m, g, run, rfl⟩
  · refine absurd (.inl ⟨?_, rfl⟩) u
    cases h : c'.pc with
    | zero => rw [h] at g; cases g
    | succ n => rfl
  · cases h : c'.pc with
    | succ n => rw [h] at g; cases g
    | zero =>
      rw [h] at g
      cases g
      obtain ⟨ns, e⟩ := (runs_fpRun (env := env) (A := B)).1 run
      obtain ⟨ms, bad | ⟨to, tn, ra, rb, ok⟩⟩ := H env c'.regs hp ns
      · exact absurd (.inr ⟨_, none, by rw [h]; rfl, (runs_fpRun (env := env) (A := A)).2 ⟨ms, bad⟩, rfl⟩) u
      · refine ⟨_, .inr ⟨_, some to, by rw [h]; rfl, (runs_fpRun (env := env) (A := A)).2 ⟨ms, ra⟩, rfl⟩, ?_⟩
        rw [← e, rb]
        exact ⟨_, rfl, rfl, related_seen ok⟩

theorem refines_of_entry {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true}
    (H : ∀ env (s : Regs) (ns : List Nat), ∃ ms, fpRun env A ms s = none ∨ ∃ to tn, fpRun env A ms s = some to ∧
      fpRun env B ns s = some tn ∧ ∀ o ∈ obs, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) :
    (oneBlock tag obs A da).Refines (oneBlock tag obs B db) := by
  exact refines_of_entry_on (P := fun _ => True) fun env s _ => H env s

theorem seen_related {to tn : Regs} : ∀ {os : List (Nat × Nat)},
    SeenAll (os.map fun (w, r) => ⟨w, r, to w r⟩) (os.map fun (w, r) => ⟨w, r, tn w r⟩) →
      ∀ o ∈ os, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)
  | [], _, _, mem => by cases mem
  | p :: os, h, o, mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · obtain ⟨⟨_, _, r⟩, _⟩ := h; exact r
    · exact seen_related h.2 o mem

/-- `ms` is one execution of the new function from `z`. No execution of the old function allows its results. -/
theorem refuted_of_run {tag : String} {obs : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} (z : Regs) (ms : List Nat)
    (H : ∀ env, ∃ tn, fpRun env B ms z = some tn ∧ ∀ ns, ∃ to, fpRun env A ns z = some to ∧
      ¬ ∀ o ∈ obs, GMIR.Refines (to o.1 o.2) (tn o.1 o.2)) :
    (oneBlock tag obs A da).Refuted (oneBlock tag obs B db) := by
  refine FPProgram.refuted_of_block z fun env => ?_
  obtain ⟨tn, run, old⟩ := H env
  refine ⟨ms, tn, _, run, rfl, fun ns => ?_⟩
  obtain ⟨to, run', no⟩ := old ns
  exact ⟨to, _, run', rfl, fun h => no (seen_related h.2)⟩

/-- Two defined values are related only if they are equal. -/
theorem not_refines_val {w : Nat} {x y : Value w} {a b : BitVec w} (hx : x = .val a) (hy : y = .val b) (ne : a ≠ b) :
    ¬ GMIR.Refines x y := by
  rintro r; rw [hx, hy] at r; exact ne r

/-- A defined value does not permit poison. -/
theorem not_refines_poison {w : Nat} {x y : Value w} {a : BitVec w} (hx : x = .val a) (hy : y = .poison) :
    ¬ GMIR.Refines x y := by
  rintro r; rw [hx, hy] at r; exact r

end GMIR
