import Lean.Elab.Tactic.Basic
import GMIR.FPBlock
import GMIR.Facts
import GMIR.ChoiceReorder

/-!
Operations whose meaning is not given: the claim is about their preservation only.

An opaque operation has a name, operand registers and result registers. The name contains the opcode, the flags, the types
and the immediate operands. There are two kinds:

* a pure operation, for example `G_FSIN`: its results depend on nothing but the name and the operand values;
* an event, for example `G_FENCE`: it is also a step in the order of effects.

`Meaning` gives each name and each list of operand values a nonempty set of permitted results. A function is the special case
with one permitted result. LLVM gives a floating-point operation more than one permitted result for a NaN, so the
set is necessary. Poison is a permitted operand and a permitted result.

`Refines` is the claim. It holds for EACH `Meaning`, so it holds for the real one. Each execution of the new code needs
an execution of the old code with the same events and with observations that the new ones refine.

`lift` proves the claim from two programs without opaque operations. `cut` makes these programs: each result
becomes a read of one more entry register, its slot. The checks of `lift` are equations between instruction lists that
the kernel decides. The search that proposes the slots is not trusted.
-/

namespace GMIR.Opaque
open RegionCore

/-! ## Semantics -/

/-- The results of one operation, by position. -/
abbrev Results := (w j : Nat) → Value w

def Results.next (v : Results) : Results := fun w j => v w (j + 1)

/-- The results with the given widths. -/
def values : List Nat → Results → List (Sigma Value)
  | [], _ => []
  | w :: ws, v => ⟨w, v w 0⟩ :: values ws v.next

abbrev results (ds : List (Nat × Nat)) (v : Results) : List (Sigma Value) := values (ds.map (·.1)) v

/-- Write the results to the registers `ds`. -/
def write : List (Nat × Nat) → Results → Regs → Regs
  | [], _, s => s
  | d :: ds, v, s => write ds v.next (s.set d.1 d.2 (v d.1 0))

def reads (args : List (Nat × Nat)) (s : Regs) : List (Sigma Value) := args.map fun a => ⟨a.1, s a.1 a.2⟩

/-- `permits name args rs`: the operation can give the results `rs` for the operand values `args`. -/
structure Meaning where
  permits : String → List (Sigma Value) → List (Sigma Value) → Prop
  total : ∀ name args widths, ∃ v, permits name args (values widths v)

/-- Each function is a meaning. -/
def Meaning.ofFunction (f : String → List (Sigma Value) → Results) : Meaning where
  permits name args rs := ∃ widths, rs = values widths (f name args)
  total name args widths := ⟨f name args, widths, rfl⟩

inductive Step where
  | base (i : FPInst)
  /-- Registers are pairs of a width and a number. -/
  | op (event : Bool) (name : String) (args dsts : List (Nat × Nat))

/-- The name, the operand values and the results of an event. -/
abbrev Event := String × List (Sigma Value) × List (Sigma Value)

def note (event : Bool) (name : String) (args rs : List (Sigma Value)) : List Event :=
  if event then [(name, args, rs)] else []

/-- The executions of a step list. The result `none` is undefined behavior. -/
inductive Runs (M : Meaning) (env : FPEnv) : List Step → Regs → List Event → Option Regs → Prop
  | nil (s : Regs) : Runs M env [] s [] (some s)
  | trap {i : FPInst} {rest : List Step} {s : Regs} {n : Nat} :
      (i.compile env).run s n = none → Runs M env (.base i :: rest) s [] none
  | base {i : FPInst} {rest : List Step} {s t : Regs} {n : Nat} {τ : List Event} {r : Option Regs} :
      (i.compile env).run s n = some t → Runs M env rest t τ r → Runs M env (.base i :: rest) s τ r
  | op {event : Bool} {name : String} {args dsts : List (Nat × Nat)} {rest : List Step} {s : Regs} {τ : List Event}
      {r : Option Regs} (v : Results) :
      M.permits name (reads args s) (results dsts v) → Runs M env rest (write dsts v s) τ r →
      Runs M env (.op event name args dsts :: rest) s (note event name (reads args s) (results dsts v) ++ τ) r

/-- A function with one block. `obs` are the observed registers. -/
structure Code where
  steps : List Step
  tag : String
  obs : List (Nat × Nat)

def Code.seen (c : Code) (s : Regs) : Obs := ⟨c.tag, c.obs.map fun (w, r) => ⟨w, r, s w r⟩⟩

/-- The new code refines the old code, for each meaning of the opaque operations. The entry registers are the same. -/
def Refines (old new : Code) : Prop := ∀ (M : Meaning) (env : FPEnv) (z : Regs),
  (∃ τ, Runs M env old.steps z τ none) ∨
    ∀ τ r, Runs M env new.steps z τ r →
      ∃ s t, r = some t ∧ Runs M env old.steps z τ (some s) ∧ ObsRefines (old.seen s) (new.seen t)

/-! ## Programs without the operations -/

/-- Read each result from its slot. The slots of one operation have consecutive numbers. -/
def moves : List (Nat × Nat) → Nat → List FPInst
  | [], _ => []
  | d :: ds, l => .base (.det ⟨d.1, d.2, .input l⟩) :: moves ds (l + 1)

/-- `ls` has the first slot of each operation. -/
def cut : List Step → List Nat → List FPInst
  | [], _ => []
  | .base i :: rest, ls => i :: cut rest ls
  | .op _ _ _ ds :: rest, l :: ls => moves ds l ++ cut rest ls
  | .op .. :: rest, [] => cut rest []

def fits : List Step → List Nat → Bool
  | [], ls => ls.isEmpty
  | .base _ :: rest, ls => fits rest ls
  | .op .. :: rest, _ :: ls => fits rest ls
  | .op .. :: _, [] => false

/-- Each slot number that the operations use. -/
def slots : List Step → List Nat → List Nat
  | [], _ => []
  | .base _ :: rest, ls => slots rest ls
  | .op _ _ _ ds :: rest, l :: ls => List.range' l ds.length ++ slots rest ls
  | .op .. :: _, [] => []

def off (K : List Nat) (r : Nat) : Bool := !K.contains r

/-- The instruction cannot trap and does not use the registers `K`. -/
def clearInst (K : List Nat) : ChoiceInst → Bool
  | .det j => off K j.dst && !j.e.canTrap && j.e.monoOn fun _ r => off K r
  | i => off K i.def.2 && i.sources.all fun x => off K x.2

def clear (K : List Nat) : Step → Bool
  | .base i => clearInst K (i.compile .none)
  | .op _ _ args dsts => args.all (fun x => off K x.2) && dsts.all fun x => off K x.2

/-! ## Symbolic operands -/

/-- The expression of a register over the entry registers, or `none` if it can depend on a choice. -/
abbrev Known := (w i : Nat) → Option (Expr w)

def Known.set (σ : Known) (w id : Nat) (x : Option (Expr w)) : Known := fun w' i =>
  if h : w' = w then (if i = id then h ▸ x else σ w' i) else σ w' i

def Known.sym (σ : Known) : Sym := fun w i => (σ w i).getD (.input i)

def advance (σ : Known) : ChoiceInst → Known
  | .det j => σ.set j.w j.dst (if j.e.monoOn (fun w i => (σ w i).isSome) then some (j.e.subst σ.sym) else none)
  | i => σ.set i.def.1 i.def.2 none

def results? : List (Nat × Nat) → Nat → Known → Known
  | [], _, σ => σ
  | d :: ds, l, σ => results? ds (l + 1) (σ.set d.1 d.2 (some (.input l)))

/-- One operation: its operands as expressions over the entry registers, and its slots. -/
structure Site where
  event : Bool
  name : String
  args : List (Option (Sigma Expr))
  widths : List Nat
  slot : Nat

def sites : List Step → List Nat → Known → List Site
  | [], _, _ => []
  | .base i :: rest, ls, σ => sites rest ls (advance σ (i.compile .none))
  | .op e name args ds :: rest, l :: ls, σ =>
    ⟨e, name, args.map fun a => (σ a.1 a.2).map fun x => ⟨a.1, x⟩, ds.map (·.1), l⟩ :: sites rest ls (results? ds l σ)
  | .op .. :: _, [], _ => []

def entry : Known := fun _ i => some (.input i)

def Site.known (x : Site) : Bool := x.args.all Option.isSome

def Site.avoids (K : List Nat) (x : Site) : Bool :=
  x.args.all fun a => match a with
    | some e => e.2.monoOn fun _ r => off K r
    | none => false

def Site.slots (x : Site) : List Nat := List.range' x.slot x.widths.length

/-- The operands of each site read neither its own slots nor the slots of a later site, and no two sites share a slot. -/
def ordered : List Site → Bool
  | [] => true
  | x :: xs => x.avoids (x.slots ++ xs.flatMap Site.slots) &&
      (x.slots.all fun r => off (xs.flatMap Site.slots) r) && ordered xs

/-- `ks` gives for each old operation the position of the new operation with the same slot, or `none`. -/
def lone : List Site → List (Option Nat) → List Site
  | x :: xs, none :: ks => x :: lone xs ks
  | _ :: xs, some _ :: ks => lone xs ks
  | xs, _ => xs

def paired : List Site → List (Option Nat) → List Site
  | _ :: xs, none :: ks => paired xs ks
  | x :: xs, some _ :: ks => x :: paired xs ks
  | _, _ => []

def picked (ys : List Site) (ks : List (Option Nat)) : List Site := ks.filterMap fun k => k.bind (ys[·]?)

def checks (A : List Step) (la : List Nat) (B : List Step) (lb : List Nat) (ks : List (Option Nat))
    (oa ob : List (Nat × Nat)) : Bool :=
  let K := slots A la ++ slots B lb
  let xs := sites A la entry
  let ys := sites B lb entry
  let U := lone xs ks
  A.all (clear K) && B.all (clear K) && fits A la && fits B lb && decide (slots B lb).Nodup &&
    xs.all Site.known && (ys.all fun y => !y.event || y.known) && ordered U &&
    (U.all fun x => x.slots.all fun r => off (slots B lb) r) &&
    (oa.all fun o => off K o.2) && ob.all fun o => off K o.2

/-! ## Proof -/

/-- `s` with the registers `K` of `c`. -/
def over (K : List Nat) (s c : Regs) : Regs := fun w r => if off K r then s w r else c w r

theorem over_off {K : List Nat} {s c : Regs} {w r : Nat} (h : off K r = true) : over K s c w r = s w r := by
  simp [over, h]

theorem over_on {K : List Nat} {s c : Regs} {w r : Nat} (h : off K r = false) : over K s c w r = c w r := by
  simp [over, h]

theorem set_over {K : List Nat} {s c : Regs} {w d : Nat} {x : Value w} (h : off K d = true) :
    (over K s c).set w d x = over K (s.set w d x) c := by
  funext v r
  by_cases e : v = w ∧ r = d
  · obtain ⟨rfl, rfl⟩ := e
    rw [Regs.set_same, over_off h, Regs.set_same]
  · rw [Regs.set_other _ _ _ _ _ _ e]
    cases o : off K r with
    | true => rw [over_off o, over_off o, Regs.set_other _ _ _ _ _ _ e]
    | false => rw [over_on o, over_on o]

theorem write_over {K : List Nat} {c : Regs} : ∀ {ds : List (Nat × Nat)} {v : Results} {s : Regs},
    ds.all (fun x => off K x.2) = true → write ds v (over K s c) = over K (write ds v s) c
  | [], _, _, _ => rfl
  | d :: ds, v, s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [write, set_over h.1, write_over h.2, write]

theorem reads_same {K : List Nat} {args : List (Nat × Nat)} {s t : Regs} (h : args.all (fun x => off K x.2) = true)
    (same : ∀ w r, off K r = true → s w r = t w r) : reads args s = reads args t :=
  List.map_congr_left fun a m => by rw [same _ _ (List.all_eq_true.1 h a m)]

theorem write_off {K : List Nat} : ∀ {ds : List (Nat × Nat)} {v : Results} {s : Regs},
    ds.all (fun x => off K x.2) = true → ∀ w r, off K r = false → write ds v s w r = s w r
  | [], _, _, _, _, _, _ => rfl
  | d :: ds, v, s, h, w, r, o => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [write, write_off h.2 w r o]
    refine Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => ?_
    rw [e, h.1] at o; cases o

theorem clearInst_env (K : List Nat) (env : FPEnv) (i : FPInst) :
    clearInst K (i.compile env) = clearInst K (i.compile .none) := by cases i <;> rfl

theorem advance_env (σ : Known) (env : FPEnv) (i : FPInst) :
    advance σ (i.compile env) = advance σ (i.compile .none) := by cases i <;> rfl

theorem clearInst_def {K : List Nat} {i : ChoiceInst} (h : clearInst K i = true) : off K i.def.2 = true := by
  cases i <;> simp only [clearInst, Bool.and_eq_true] at h <;> first | exact h.1.1 | exact h.1

theorem clearInst_run {K : List Nat} {i : ChoiceInst} (h : clearInst K i = true) (s : Regs) (n : Nat) :
    i.run s n = some (s.set i.def.1 i.def.2 (i.value s n)) := by
  rw [ChoiceInst.run_eq]
  cases i with
  | det j =>
    simp only [clearInst, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [ChoiceInst.stops, Expr.traps_of_not_canTrap j.e s.env h.1.2]
  | _ => rfl

theorem clearInst_value {K : List Nat} {i : ChoiceInst} (h : clearInst K i = true) {s t : Regs}
    (same : ∀ w r, off K r = true → s w r = t w r) (n : Nat) : i.value s n = i.value t n := by
  cases i with
  | det j =>
    simp only [clearInst, Bool.and_eq_true] at h
    exact (Expr.eval_traps_agree same j.e h.2).1
  | pick w a => rfl
  | freeze w a src =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same w src h.2]
  | anyext v w a src =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same v src h.2]
  | use w a src flag =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same w src h.2.1, same 1 flag h.2.2]
  | call k v w c run a src =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same v src h.2]; rfl
  | call₂ k v w c run r a b =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same v a h.2.1, same v b h.2.2]; rfl
  | call₃ k v w c run dst a b e =>
    simp [clearInst, ChoiceInst.sources] at h
    simp only [ChoiceInst.value, same v a h.2.1, same v b h.2.2.1, same v e h.2.2.2]; rfl

theorem run_over {K D : List Nat} {i : ChoiceInst} (h : clearInst K i = true)
    (sub : ∀ r, off K r = true → off D r = true) {s t : Regs} {n : Nat} (c : Regs)
    (e : i.run s n = some t) : i.run (over D s c) n = some (over D t c) := by
  rw [clearInst_run h] at e ⊢
  cases e
  rw [clearInst_value h (fun w r o => over_off (sub r o)) n, set_over (sub _ (clearInst_def h))]

/-- The values in the slots from `l`. -/
def at_ (s : Regs) (l : Nat) : Results := fun w j => s w (l + j)

/-- An execution of `cut` in which each slot value is a permitted result. -/
inductive Good (M : Meaning) (env : FPEnv) : List Step → List Nat → Regs → List Event → Regs → Prop
  | nil (s : Regs) : Good M env [] [] s [] s
  | base {i : FPInst} {rest : List Step} {ls : List Nat} {s t r : Regs} {n : Nat} {τ : List Event} :
      (i.compile env).run s n = some t → Good M env rest ls t τ r → Good M env (.base i :: rest) ls s τ r
  | op {event : Bool} {name : String} {args dsts : List (Nat × Nat)} {rest : List Step} {l : Nat} {ls : List Nat}
      {s r : Regs} {τ : List Event} :
      M.permits name (reads args s) (results dsts (at_ s l)) →
      Good M env rest ls (write dsts (at_ s l) s) τ r →
      Good M env (.op event name args dsts :: rest) (l :: ls) s
        (note event name (reads args s) (results dsts (at_ s l)) ++ τ) r

theorem values_congr : ∀ {ws : List Nat} {u v : Results},
    (∀ w j, j < ws.length → u w j = v w j) → values ws u = values ws v
  | [], _, _, _ => rfl
  | d :: ds, u, v, h => by
    rw [values, values, h _ 0 (by simp), values_congr (u := u.next) (v := v.next)
      fun w j lt => h w (j + 1) (by simpa using lt)]

theorem write_congr : ∀ {ds : List (Nat × Nat)} {u v : Results} {s : Regs},
    (∀ w j, j < ds.length → u w j = v w j) → write ds u s = write ds v s
  | [], _, _, _, _ => rfl
  | d :: ds, u, v, s, h => by
    rw [write, write, h _ 0 (by simp), write_congr (u := u.next) (v := v.next)
      fun w j lt => h w (j + 1) (by simpa using lt)]

theorem off_append {K L : List Nat} {r : Nat} : off (K ++ L) r = (off K r && off L r) := by
  simp [off, Bool.not_or]

theorem off_iff {K : List Nat} {r : Nat} : off K r = true ↔ r ∉ K := by simp [off]

theorem off_not {K : List Nat} {r : Nat} : off K r = false ↔ r ∈ K := by simp [off]

theorem all_off {K D : List Nat} (sub : ∀ r, off K r = true → off D r = true) {ds : List (Nat × Nat)}
    (h : ds.all (fun x => off K x.2) = true) : ds.all (fun x => off D x.2) = true :=
  List.all_eq_true.2 fun x m => sub _ (List.all_eq_true.1 h x m)

theorem clear_base {K : List Nat} {env : FPEnv} {i : FPInst} (h : clear K (.base i) = true) :
    clearInst K (i.compile env) = true := by rw [clearInst_env]; exact h

theorem clear_op {K : List Nat} {e : Bool} {n : String} {as ds : List (Nat × Nat)}
    (h : clear K (.op e n as ds) = true) :
    as.all (fun x => off K x.2) = true ∧ ds.all (fun x => off K x.2) = true := by
  simpa only [clear, Bool.and_eq_true] using h

theorem own_slot {l n j : Nat} (lt : j < n) : l + j ∈ List.range' l n := by
  rw [List.mem_range'_1]; omega

/-- A change of registers that the list does not use changes nothing else. -/
theorem Good.over {M : Meaning} {env : FPEnv} {K D : List Nat} (sub : ∀ r, off K r = true → off D r = true) (c : Regs)
    {A : List Step} {ls : List Nat} {s r : Regs} {τ : List Event} (g : Good M env A ls s τ r)
    (ok : A.all (clear K) = true) (apart : ∀ r ∈ slots A ls, off D r = true) :
    Good M env A ls (over D s c) τ (over D r c) := by
  induction g with
  | nil s => exact .nil _
  | base e _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact .base (run_over (clear_base ok.1) sub c e) (ih ok.2 apart)
  | @op event name args dsts rest l ls s r τ p _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have co := clear_op ok.1
    have same : ∀ w j, j < dsts.length → at_ (Opaque.over D s c) l w j = at_ s l w j := fun w j lt =>
      over_off (apart _ (List.mem_append.2 (.inl (own_slot lt))))
    have e1 : reads args (Opaque.over D s c) = reads args s :=
      reads_same co.1 fun w r o => over_off (sub r o)
    have e2 : results dsts (at_ (Opaque.over D s c) l) = results dsts (at_ s l) :=
      values_congr fun w j lt => same w j (by simpa using lt)
    have e3 : write dsts (at_ (Opaque.over D s c) l) (Opaque.over D s c) = Opaque.over D (write dsts (at_ s l) s) c := by
      rw [write_congr same, write_over (all_off sub co.2)]
    have g := Good.op (M := M) (env := env) (event := event) (name := name) (args := args) (dsts := dsts) (rest := rest)
      (l := l) (ls := ls) (s := Opaque.over D s c) (r := Opaque.over D r c) (τ := τ) (by rw [e1, e2]; exact p)
      (by rw [e3]; exact ih ok.2 fun r m => apart r (List.mem_append.2 (.inr m)))
    rwa [e1, e2] at g

/-- Each execution fixes the values of the slots. -/
theorem exists_good {M : Meaning} {env : FPEnv} {K : List Nat} {A : List Step} : ∀ {ls : List Nat} {z t : Regs}
    {τ : List Event}, Runs M env A z τ (some t) → A.all (clear K) = true → fits A ls = true → (slots A ls).Nodup →
    (∀ r ∈ slots A ls, off K r = false) →
    ∃ c, Good M env A ls (over (slots A ls) z c) τ (over (slots A ls) t c) := by
  induction A with
  | nil =>
    intro ls z t τ run _ fit _ _
    cases run
    cases ls with
    | nil => exact ⟨z, .nil _⟩
    | cons => cases fit
  | cons a A ih =>
    intro ls z t τ run ok fit nd inK
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases run with
    | base e rest =>
      obtain ⟨c, g⟩ := ih rest ok.2 fit nd inK
      refine ⟨c, .base (run_over (clear_base ok.1) (fun r o => ?_) c e) g⟩
      refine off_iff.2 fun m => ?_
      rw [inK r m] at o; cases o
    | @op event name args dsts _ _ τ _ v p rest =>
      cases ls with
      | nil => cases fit
      | cons l ls =>
        have co := clear_op ok.1
        simp only [slots] at nd inK ⊢
        obtain ⟨_, ndR, apart⟩ := List.nodup_append.1 nd
        obtain ⟨c', g⟩ := ih rest ok.2 fit ndR fun r m => inK r (List.mem_append.2 (.inr m))
        generalize hI : List.range' l dsts.length = I at *
        generalize hR : slots A ls = R at *
        let c : Regs := fun w r => if off I r then c' w r else v w (r - l)
        have subI : ∀ r, off K r = true → off I r = true := fun r o => off_iff.2 fun m => by
          rw [inK r (List.mem_append.2 (.inl m))] at o; cases o
        have subS : ∀ r, off K r = true → off (I ++ R) r = true := fun r o => off_iff.2 fun m => by
          rw [inK r m] at o; cases o
        have g := g.over subI c ok.2 fun r m => off_iff.2 fun mi => apart r mi r (hR ▸ m) rfl
        have join : ∀ y : Regs, over I (over R y c') c = over (I ++ R) y c := fun y => by
          funext w r
          simp only [over, off_append]
          cases o : off I r <;> cases o' : off R r <;> simp [c, o]
        rw [join, join] at g
        have val : ∀ w j, j < dsts.length → at_ (over (I ++ R) z c) l w j = v w j := fun w j lt => by
          have m : off I (l + j) = false := off_not.2 (hI ▸ own_slot lt)
          show over (I ++ R) z c w (l + j) = _
          rw [over_on (by rw [off_append, m]; rfl)]
          simp [c, m]
        have e1 : reads args (over (I ++ R) z c) = reads args z := reads_same co.1 fun w r o => over_off (subS r o)
        have e2 : results dsts (at_ (over (I ++ R) z c) l) = results dsts v :=
          values_congr fun w j lt => val w j (by simpa using lt)
        have e3 : write dsts (at_ (over (I ++ R) z c) l) (over (I ++ R) z c) = over (I ++ R) (write dsts v z) c := by
          rw [write_congr val, write_over (all_off subS co.2)]
        have g := Good.op (M := M) (env := env) (event := event) (name := name) (args := args) (dsts := dsts) (rest := A)
          (l := l) (ls := ls) (s := over (I ++ R) z c) (r := over (I ++ R) t c) (τ := τ) (by rw [e1, e2]; exact p)
          (by rw [e3]; exact g)
        rw [e1, e2] at g
        exact ⟨c, g⟩

/-- The slot values are results of an execution of the operations. -/
theorem Good.runs {M : Meaning} {env : FPEnv} {K : List Nat} {A : List Step} {ls : List Nat} {s r : Regs} {τ : List Event}
    (g : Good M env A ls s τ r) (ok : A.all (clear K) = true) : ∀ {z : Regs}, (∀ w r, off K r = true → z w r = s w r) →
    ∃ t, Runs M env A z τ (some t) ∧ ∀ w x, off K x = true → t w x = r w x := by
  induction g with
  | nil s => exact fun h => ⟨_, .nil _, h⟩
  | @base i rest ls s t r n τ e _ ih =>
    intro z h
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have c := clear_base (env := env) ok.1
    rw [clearInst_run c] at e
    cases e
    obtain ⟨t, run, same⟩ := ih ok.2 (z := z.set (i.compile env).def.1 (i.compile env).def.2 ((i.compile env).value z n))
      fun w x o => by
        rw [clearInst_value c h n]
        by_cases q : w = (i.compile env).def.1 ∧ x = (i.compile env).def.2
        · obtain ⟨rfl, rfl⟩ := q; rw [Regs.set_same, Regs.set_same]
        · rw [Regs.set_other _ _ _ _ _ _ q, Regs.set_other _ _ _ _ _ _ q, h w x o]
    exact ⟨t, .base (clearInst_run c z n) run, same⟩
  | @op event name args dsts rest l ls s r τ p _ ih =>
    intro z h
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have co := clear_op ok.1
    have e1 : reads args z = reads args s := reads_same co.1 h
    have agree : ∀ (ds : List (Nat × Nat)) (v : Results) (a b : Regs), (∀ w x, off K x = true → a w x = b w x) →
        ∀ w x, off K x = true → write ds v a w x = write ds v b w x := by
      intro ds
      induction ds with
      | nil => exact fun _ _ _ h => h
      | cons d ds ih =>
        intro v a b h
        refine ih _ _ _ fun w x o => ?_
        by_cases q : w = d.1 ∧ x = d.2
        · obtain ⟨rfl, rfl⟩ := q; rw [Regs.set_same, Regs.set_same]
        · rw [Regs.set_other _ _ _ _ _ _ q, Regs.set_other _ _ _ _ _ _ q, h w x o]
    obtain ⟨t, run, same⟩ := ih ok.2 (agree dsts (at_ s l) z s h)
    refine ⟨t, ?_, same⟩
    have g := Runs.op (M := M) (env := env) (event := event) (name := name) (args := args) (dsts := dsts) (s := z)
      (at_ s l) (by rw [e1]; exact p) run
    rwa [e1] at g

/-! ### The program with slots -/

def movesDet : List (Nat × Nat) → Nat → List Inst
  | [], _ => []
  | d :: ds, l => ⟨d.1, d.2, .input l⟩ :: movesDet ds (l + 1)

theorem moves_det (env : FPEnv) : ∀ (ds : List (Nat × Nat)) (l : Nat),
    compileAll env (moves ds l) = (movesDet ds l).map .det
  | [], _ => rfl
  | d :: ds, l => congrArg (ChoiceInst.det ⟨d.1, d.2, .input l⟩ :: ·) (moves_det env ds (l + 1))

theorem moves_exec {K : List Nat} : ∀ {ds : List (Nat × Nat)} {l : Nat} {s : Regs},
    ds.all (fun x => off K x.2) = true → (∀ j, j < ds.length → off K (l + j) = false) →
    execInsts (movesDet ds l) s = some (write ds (at_ s l) s)
  | [], _, _, _, _ => rfl
  | d :: ds, l, s, h, own => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have step : (⟨d.1, d.2, .input l⟩ : Inst).exec s = some (s.set d.1 d.2 (s d.1 l)) := rfl
    simp only [movesDet, execInsts, step]
    rw [moves_exec h.2 fun j lt => by
      have := own (j + 1) (by simpa using lt)
      rwa [show l + 1 + j = l + (j + 1) by omega]]
    refine congrArg some (write_congr fun w j lt => ?_)
    show s.set d.1 d.2 (s d.1 l) w (l + 1 + j) = s w (l + (j + 1))
    rw [show l + 1 + j = l + (j + 1) by omega]
    refine Regs.set_other _ _ _ _ _ _ fun ⟨_, e⟩ => ?_
    have := own (j + 1) (by simpa using lt)
    rw [e, h.1] at this; cases this

theorem compileAll_append (env : FPEnv) (A B : List FPInst) :
    compileAll env (A ++ B) = compileAll env A ++ compileAll env B := List.map_append

theorem Good.cut {M : Meaning} {env : FPEnv} {K : List Nat} {A : List Step} {ls : List Nat} {s r : Regs} {τ : List Event}
    (g : Good M env A ls s τ r) (ok : A.all (clear K) = true) (inK : ∀ r ∈ slots A ls, off K r = false) :
    GMIR.Runs (compileAll env (cut A ls)) s (some r) := by
  induction g with
  | nil s => exact .nil _
  | base e _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact .cons e (ih ok.2 inK)
  | @op event name args dsts rest l ls s r τ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have co := clear_op ok.1
    rw [Opaque.cut, compileAll_append, moves_det]
    exact ((runs_det_iff).2 (moves_exec co.2 fun j lt => inK _ (List.mem_append.2 (.inl (own_slot lt))))).append
      (ih ok.2 fun r m => inK r (List.mem_append.2 (.inr m)))

/-! ### The symbolic operands -/

/-- `σ` describes the registers `s` over the entry registers `read`. -/
def Known.Describes (σ : Known) (read s : Regs) : Prop := ∀ w i e, σ w i = some e → e.eval read.env = s w i

theorem Known.set_same (σ : Known) (w i : Nat) (x : Option (Expr w)) : σ.set w i x w i = x := by simp [Known.set]

theorem Known.set_other (σ : Known) (w i : Nat) (x : Option (Expr w)) (v j : Nat) (h : ¬ (v = w ∧ j = i)) :
    σ.set w i x v j = σ v j := by
  unfold Known.set
  by_cases hw : v = w
  · subst hw
    have : j ≠ i := fun e => h ⟨rfl, e⟩
    simp [this]
  · simp [hw]

theorem Known.Describes.set {σ : Known} {read s : Regs} (h : σ.Describes read s) {w i : Nat} {x : Option (Expr w)}
    {y : Value w} (e : ∀ z, x = some z → z.eval read.env = y) : (σ.set w i x).Describes read (s.set w i y) := by
  intro v j z hz
  by_cases q : v = w ∧ j = i
  · obtain ⟨rfl, rfl⟩ := q
    rw [Known.set_same] at hz
    rw [Regs.set_same]
    exact e z hz
  · rw [Known.set_other _ _ _ _ _ _ q] at hz
    rw [Regs.set_other _ _ _ _ _ _ q]
    exact h v j z hz

theorem Known.Describes.sym {σ : Known} {read s : Regs} (h : σ.Describes read s) {w : Nat} (x : Expr w)
    (known : x.monoOn (fun w i => (σ w i).isSome) = true) : (x.subst σ.sym).eval read.env = x.eval s.env := by
  rw [Expr.eval_subst]
  refine (Expr.eval_traps_agree (s := fun w i => (σ.sym w i).eval read.env) (t := s) (fun w i o => ?_) x known).1
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 o
  show (σ.sym w i).eval read.env = s w i
  rw [Known.sym, he]
  exact h w i e he

theorem Known.Describes.advance {K : List Nat} {σ : Known} {read s t : Regs} (h : σ.Describes read s) {i : ChoiceInst}
    (c : clearInst K i = true) {n : Nat} (e : i.run s n = some t) : (advance σ i).Describes read t := by
  rw [clearInst_run c] at e
  cases e
  cases i with
  | det j =>
    refine h.set fun z hz => ?_
    split at hz
    · cases hz; exact h.sym j.e (by assumption)
    · cases hz
  | _ => exact h.set fun z hz => by cases hz

theorem Known.Describes.results {read : Regs} : ∀ {ds : List (Nat × Nat)} {l : Nat} {σ : Known} {v : Results} {s : Regs},
    σ.Describes read s → (∀ w j, j < ds.length → v w j = read w (l + j)) →
    (results? ds l σ).Describes read (write ds v s)
  | [], _, _, _, _, h, _ => h
  | d :: ds, l, σ, v, s, h, e => by
    have first := h.set (w := d.1) (i := d.2) (x := some (.input l)) (y := v d.1 0) fun z hz => by
      cases hz; exact (e d.1 0 (by simp)).symm
    refine Known.Describes.results (l := l + 1) (v := v.next) first fun w j lt => ?_
    rw [show l + 1 + j = l + (j + 1) by omega]
    exact e w (j + 1) (by simpa using lt)

def operand (read : Regs) : Option (Sigma Expr) → Sigma Value
  | some e => ⟨e.1, e.2.eval read.env⟩
  | none => ⟨0, .poison⟩

def Site.operands (x : Site) (read : Regs) : List (Sigma Value) := x.args.map (operand read)

def Site.ok (M : Meaning) (read : Regs) (x : Site) : Prop :=
  M.permits x.name (x.operands read) (values x.widths (at_ read x.slot))

def trace (read : Regs) (xs : List Site) : List Event :=
  xs.flatMap fun x => note x.event x.name (x.operands read) (values x.widths (at_ read x.slot))

theorem operands_eq {σ : Known} {read s : Regs} (h : σ.Describes read s) {args : List (Nat × Nat)}
    (known : (args.map fun a => (σ a.1 a.2).map fun x => (⟨a.1, x⟩ : Sigma Expr)).all Option.isSome = true) :
    (args.map fun a => (σ a.1 a.2).map fun x => (⟨a.1, x⟩ : Sigma Expr)).map (operand read) = reads args s := by
  rw [List.map_map]
  refine List.map_congr_left fun a m => ?_
  have k := List.all_eq_true.1 known _ (List.mem_map_of_mem m)
  cases e : σ a.1 a.2 with
  | none => rw [e] at k; cases k
  | some x => simp only [Function.comp, e, Option.map_some, operand, h _ _ _ e]

theorem keep_write {K : List Nat} {ds : List (Nat × Nat)} (h : ds.all (fun x => off K x.2) = true) {s read : Regs} {v : Results}
    (keep : ∀ w r, off K r = false → s w r = read w r) : ∀ w r, off K r = false → write ds v s w r = read w r :=
  fun w r o => (write_off h w r o).trans (keep w r o)

theorem keep_run {K : List Nat} {i : ChoiceInst} (c : clearInst K i = true) {s t read : Regs} {n : Nat}
    (keep : ∀ w r, off K r = false → s w r = read w r) (e : i.run s n = some t) :
    ∀ w r, off K r = false → t w r = read w r := by
  rw [clearInst_run c] at e
  cases e
  intro w r o
  have ne : ¬ (w = i.def.1 ∧ r = i.def.2) := fun ⟨_, q⟩ => by
    have d := clearInst_def c
    rw [← q, o] at d
    cases d
  rw [Regs.set_other _ _ _ _ _ _ ne, keep w r o]

theorem Good.sites {M : Meaning} {env : FPEnv} {K : List Nat} {read : Regs} {A : List Step} {ls : List Nat} {s r : Regs}
    {τ : List Event} (g : Good M env A ls s τ r) (ok : A.all (clear K) = true) (inK : ∀ r ∈ slots A ls, off K r = false) :
    ∀ {σ : Known}, σ.Describes read s → (∀ w r, off K r = false → s w r = read w r) →
    (∀ x ∈ Opaque.sites A ls σ, x.known = true → x.ok M read) ∧
    ((∀ x ∈ Opaque.sites A ls σ, x.event = true → x.known = true) → τ = trace read (Opaque.sites A ls σ)) := by
  induction g with
  | nil s => exact fun _ _ => ⟨fun _ m => (by cases m), fun _ => rfl⟩
  | @base i rest ls s t r n τ e _ ih =>
    intro σ h keep
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have c := clear_base (env := env) ok.1
    have d := h.advance c e
    rw [advance_env] at d
    exact ih ok.2 inK d (keep_run c keep e)
  | @op event name args dsts rest l ls s r τ p _ ih =>
    intro σ h keep
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have co := clear_op ok.1
    have own : ∀ w j, j < dsts.length → at_ s l w j = read w (l + j) := fun w j lt =>
      keep w _ (inK _ (List.mem_append.2 (.inl (own_slot lt))))
    have vals : results dsts (at_ s l) = values (dsts.map (·.1)) (at_ read l) :=
      values_congr fun w j lt => own w j (by simpa using lt)
    obtain ⟨all, tr⟩ := ih ok.2 (fun r m => inK r (List.mem_append.2 (.inr m)))
      (h.results (v := at_ s l) own) (keep_write co.2 keep)
    refine ⟨fun x m k => ?_, fun ev => ?_⟩
    · simp only [Opaque.sites, List.mem_cons] at m
      rcases m with rfl | m
      · simp only [Site.known] at k
        simp only [Site.ok, Site.operands, operands_eq h k, ← vals]
        exact p
      · exact all x m k
    · simp only [Opaque.sites] at ev ⊢
      rw [tr fun x m => ev x (List.mem_cons_of_mem _ m), trace, trace, List.flatMap_cons]
      refine congrArg (· ++ _) ?_
      cases event with
      | false => rfl
      | true =>
        have k := ev _ (List.mem_cons_self) rfl
        simp only [Site.known] at k
        simp only [Site.operands, operands_eq h k, ← vals]

theorem good_of_cut {M : Meaning} {env : FPEnv} {K : List Nat} {read : Regs} {A : List Step} : ∀ {ls : List Nat} {s t : Regs}
    {σ : Known}, GMIR.Runs (compileAll env (cut A ls)) s (some t) → A.all (clear K) = true → fits A ls = true →
    (∀ r ∈ slots A ls, off K r = false) → σ.Describes read s → (∀ w r, off K r = false → s w r = read w r) →
    (∀ x ∈ sites A ls σ, x.known = true ∧ x.ok M read) → Good M env A ls s (trace read (sites A ls σ)) t := by
  induction A with
  | nil =>
    intro ls s t σ run _ fit _ _ _ _
    cases ls with
    | nil => cases run; exact .nil _
    | cons => cases fit
  | cons a A ih =>
    intro ls s t σ run ok fit inK h keep all
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases a with
    | base i =>
      have run : GMIR.Runs (i.compile env :: compileAll env (cut A ls)) s (some t) := run
      cases run with
      | cons e rest =>
        have c := clear_base (env := env) ok.1
        have d := h.advance c e
        rw [advance_env] at d
        exact .base e (ih rest ok.2 fit inK d (keep_run c keep e) all)
    | op event name args dsts =>
      cases ls with
      | nil => cases fit
      | cons l ls =>
        have co := clear_op ok.1
        have mine : ∀ j, j < dsts.length → off K (l + j) = false := fun j lt =>
          inK _ (List.mem_append.2 (.inl (own_slot lt)))
        have own : ∀ w j, j < dsts.length → at_ s l w j = read w (l + j) := fun w j lt => keep w _ (mine j lt)
        have vals : results dsts (at_ s l) = values (dsts.map (·.1)) (at_ read l) :=
          values_congr fun w j lt => own w j (by simpa using lt)
        rw [cut, compileAll_append, moves_det] at run
        have first := moves_exec (K := K) (s := s) co.2 mine
        have rest : GMIR.Runs (compileAll env (cut A ls)) (write dsts (at_ s l) s) (some t) := by
          rcases run.append_split with ⟨bad, _⟩ | ⟨u, x, rest⟩
          · rw [runs_det_iff, first] at bad; cases bad
          · rw [runs_det_iff, first] at x; cases x; exact rest
        have now := all _ (List.mem_cons_self)
        have k := now.1
        simp only [Site.known] at k
        have p := now.2
        simp only [Site.ok, Site.operands, operands_eq h k, ← vals] at p
        have g := Good.op (event := event) p (ih rest ok.2 fit (fun r m => inK r (List.mem_append.2 (.inr m)))
          (h.results (v := at_ s l) own) (keep_write co.2 keep) fun x m => all x (List.mem_cons_of_mem _ m))
        simp only [sites, trace, List.flatMap_cons]
        simp only [Site.operands, operands_eq h k, ← vals]
        exact g

/-! ### Old operations without a partner -/

theorem fill (M : Meaning) : ∀ {xs : List Site}, ordered xs = true → ∀ u : Regs,
    ∃ c, ∀ x ∈ xs, x.ok M (over (xs.flatMap Site.slots) u c)
  | [], _, u => ⟨u, fun _ m => by cases m⟩
  | x :: xs, ord, u => by
    simp only [ordered, Bool.and_eq_true] at ord
    obtain ⟨⟨av, ap⟩, ord⟩ := ord
    obtain ⟨v, p⟩ := M.total x.name (x.operands u) x.widths
    let v' : Regs := fun w r => v w (r - x.slot)
    obtain ⟨c', all⟩ := fill M ord (over x.slots u v')
    let c : Regs := fun w r => if off x.slots r then c' w r else v' w r
    have join : over (x.slots ++ xs.flatMap Site.slots) u c = over (xs.flatMap Site.slots) (over x.slots u v') c' := by
      funext w r
      simp only [over, off_append]
      cases o : off x.slots r with
      | false =>
        have := List.all_eq_true.1 ap r (off_not.1 o)
        simp [this, c, o]
      | true => cases o' : off (xs.flatMap Site.slots) r <;> simp [c, o]
    refine ⟨c, fun y m => ?_⟩
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 m with rfl | m
    · have e1 : y.operands (over (y.slots ++ xs.flatMap Site.slots) u c) = y.operands u := by
        refine List.map_congr_left fun a ma => ?_
        have h := List.all_eq_true.1 av a ma
        cases a with
        | none => cases h
        | some e =>
          have := (Expr.eval_traps_agree (s := over (y.slots ++ xs.flatMap Site.slots) u c) (t := u)
            (fun w r o => over_off o) e.2 h).1
          simp only [operand, this]
      have e2 : values y.widths (at_ (over (y.slots ++ xs.flatMap Site.slots) u c) y.slot) = values y.widths v :=
        values_congr fun w j lt => by
          have m : off y.slots (y.slot + j) = false := off_not.2 (own_slot lt)
          show over _ u c w (y.slot + j) = _
          rw [over_on (by rw [off_append, m]; rfl)]
          simp [c, m, v']
      show M.permits _ _ _
      rw [e1, e2]; exact p
    · rw [join]; exact all y m

/-! ### The result -/

theorem lone_or_paired {x : Site} : ∀ {xs : List Site} {ks : List (Option Nat)}, x ∈ xs → x ∈ lone xs ks ∨ x ∈ paired xs ks
  | _ :: xs, none :: ks, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact .inl (List.mem_cons_self)
    · exact (lone_or_paired (ks := ks) m).imp (List.mem_cons_of_mem _) id
  | _ :: xs, some _ :: ks, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact .inr (List.mem_cons_self)
    · exact (lone_or_paired (ks := ks) m).imp id (List.mem_cons_of_mem _)
  | _ :: _, [], m => .inl m

theorem picked_mem {x : Site} {ys : List Site} {ks : List (Option Nat)} (m : x ∈ picked ys ks) : x ∈ ys := by
  obtain ⟨k, _, e⟩ := List.mem_filterMap.1 m
  cases k with
  | none => cases e
  | some k => exact List.mem_of_getElem? e

/-- One step of a claim about two functions with one block. The old code has no undefined behavior. -/
theorem cut_step {tag tag' : String} {oa ob : List (Nat × Nat)} {A B : List FPInst}
    {da : A.all FPInst.direct = true} {db : B.all FPInst.direct = true} {env : FPEnv}
    (H : ((oneBlock tag oa A da).at env).Refines ((oneBlock tag' ob B db).at env)) {u t : Regs}
    (safe : ¬ GMIR.Runs (compileAll env A) u none) (run : GMIR.Runs (compileAll env B) u (some t)) :
    ∃ s, GMIR.Runs (compileAll env A) u (some s) ∧ ObsRefines ((Code.mk [] tag oa).seen s) ((Code.mk [] tag' ob).seen t) := by
  refine Classical.byContradiction fun no => ?_
  have only : ∀ r, ((oneBlock tag oa A da).at env).StepTo (Program.init u) r →
      ∃ s, r = .done ((Code.mk [] tag oa).seen s) ∧ GMIR.Runs (compileAll env A) u (some s) := by
    rintro r (⟨g, _⟩ | ⟨b, m, g, rs, e⟩)
    · cases g
    · cases g
      cases m with
      | none => exact absurd rs safe
      | some s => exact ⟨s, e, rs⟩
  refine ChoiceProgram.not_refines_of_allDone (z := u) (n := 1) (t := .ret [] ((Code.mk [] tag' ob).seen t)) ?_ ?_ H
  · refine ⟨fun st => ?_, fun o st al => ?_, fun d st => ?_⟩
    · obtain ⟨_, e, _⟩ := only _ st; cases e
    · obtain ⟨s, e, rs⟩ := only _ st
      cases e
      exact no ⟨s, rs, (al : ([] : List Empty) = [] ∧ ObsRefines _ _).2⟩
    · obtain ⟨_, e, _⟩ := only _ st; cases e
  · exact ⟨Program.init u, ⟨0, .refl _⟩, Or.inr ⟨_, some t, rfl, run, rfl⟩, rfl⟩

theorem runs_safe {M : Meaning} {env : FPEnv} {K : List Nat} {A : List Step} {z : Regs} {τ : List Event} {r : Option Regs}
    (run : Runs M env A z τ r) (ok : A.all (clear K) = true) : ∃ t, r = some t := by
  induction run with
  | nil s => exact ⟨s, rfl⟩
  | trap e =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [clearInst_run (clear_base ok.1)] at e; cases e
  | base _ _ ih | op _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    exact ih ok.2

theorem cut_safe {K : List Nat} {env : FPEnv} {A : List Step} : ∀ {ls : List Nat} {s : Regs}, A.all (clear K) = true →
    fits A ls = true → (∀ r ∈ slots A ls, off K r = false) → ¬ GMIR.Runs (compileAll env (cut A ls)) s none := by
  induction A with
  | nil => intro ls s _ _ _ run; cases run
  | cons a A ih =>
    intro ls s ok fit inK run
    simp only [List.all_cons, Bool.and_eq_true] at ok
    cases a with
    | base i =>
      have run : GMIR.Runs (i.compile env :: compileAll env (cut A ls)) s none := run
      cases run with
      | trap e => rw [clearInst_run (clear_base ok.1)] at e; cases e
      | cons _ rest => exact ih ok.2 fit inK rest
    | op event name args dsts =>
      cases ls with
      | nil => cases fit
      | cons l ls =>
        rw [cut, compileAll_append, moves_det] at run
        have first := moves_exec (K := K) (s := s) (clear_op ok.1).2 fun j lt =>
          inK (l + j) (List.mem_append.2 (.inl (own_slot lt)))
        rcases run.append_split with ⟨bad, _⟩ | ⟨u, x, rest⟩
        · rw [runs_det_iff, first] at bad; cases bad
        · exact ih ok.2 fit (fun r m => inK r (List.mem_append.2 (.inr m))) rest

theorem seen_same {K : List Nat} {c : Code} {s t : Regs} (h : c.obs.all (fun o => off K o.2) = true)
    (same : ∀ w r, off K r = true → s w r = t w r) : c.seen s = c.seen t := by
  refine congrArg (Obs.mk c.tag) (List.map_congr_left fun o m => ?_)
  show (⟨o.1, o.2, s o.1 o.2⟩ : Seen) = _
  rw [same _ _ (List.all_eq_true.1 h o m)]

theorem describes_entry (read : Regs) : entry.Describes read read := by
  intro w i e h; cases h; rfl

/-- **The claim about opaque operations from a claim without them.** `H` is an ordinary claim. The kernel decides the other
    hypotheses. -/
theorem lift {old new : Code} {la lb : List Nat} {ks : List (Option Nat)}
    {da : (cut old.steps la).all FPInst.direct = true} {db : (cut new.steps lb).all FPInst.direct = true}
    (H : (oneBlock old.tag old.obs (cut old.steps la) da).Refines (oneBlock new.tag new.obs (cut new.steps lb) db))
    (ok : checks old.steps la new.steps lb ks old.obs new.obs = true)
    (same : paired (sites old.steps la entry) ks = picked (sites new.steps lb entry) ks)
    (events : (sites old.steps la entry).filter Site.event = (sites new.steps lb entry).filter Site.event) :
    Refines old new := by
  intro M env z
  refine .inr fun τ r run => ?_
  simp only [checks, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨cA, cB⟩, fA⟩, fB⟩, nd⟩, kA⟩, kB⟩, ord⟩, apart⟩, obsA⟩, obsB⟩ := ok
  generalize hK : slots old.steps la ++ slots new.steps lb = K at *
  have inA : ∀ r ∈ slots old.steps la, off K r = false := fun r m => off_not.2 (hK ▸ List.mem_append.2 (.inl m))
  have inB : ∀ r ∈ slots new.steps lb, off K r = false := fun r m => off_not.2 (hK ▸ List.mem_append.2 (.inr m))
  have slotsA : ∀ {A : List Step} {ls : List Nat} {σ : Known} {x : Site}, x ∈ sites A ls σ →
      ∀ r ∈ x.slots, r ∈ slots A ls := by
    intro A
    induction A with
    | nil => intro _ _ _ m; cases m
    | cons a A ih =>
      intro ls σ x m r mr
      cases a with
      | base i => exact ih (σ := advance σ (i.compile .none)) m r mr
      | op e n as ds =>
        cases ls with
        | nil => cases m
        | cons l ls =>
          rcases List.mem_cons.1 m with rfl | m
          · exact List.mem_append.2 (.inl (by simpa [Site.slots] using mr))
          · exact List.mem_append.2 (.inr (ih m r mr))
  have loneMem : ∀ {x : Site} {xs : List Site} {ks : List (Option Nat)}, x ∈ lone xs ks → x ∈ xs := by
    intro x xs
    induction xs with
    | nil => intro ks m; cases ks <;> cases m
    | cons y xs ih =>
      intro ks m
      cases ks with
      | nil => exact m
      | cons k ks =>
        cases k with
        | none =>
          rcases List.mem_cons.1 m with rfl | m
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih m)
        | some _ => exact List.mem_cons_of_mem _ (ih m)
  obtain ⟨t, rfl⟩ := runs_safe run cB
  obtain ⟨c, gB⟩ := exists_good run cB fB (of_decide_eq_true nd) inB
  obtain ⟨c', filled⟩ := fill M ord (over (slots new.steps lb) z c)
  generalize hU : (lone (sites old.steps la entry) ks).flatMap Site.slots = U at *
  have subU : ∀ r, off K r = true → off U r = true := fun r o => off_iff.2 fun m => by
    rw [← hU] at m
    obtain ⟨x, mx, mr⟩ := List.mem_flatMap.1 m
    rw [inA r (slotsA (loneMem mx) r mr)] at o; cases o
  have gB := gB.over subU c' cB fun r m => off_iff.2 fun mu => by
    rw [← hU] at mu
    obtain ⟨x, mx, mr⟩ := List.mem_flatMap.1 mu
    exact off_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 apart x mx) r mr) m
  have subB : ∀ r, off K r = true → off (slots new.steps lb) r = true := fun r o => off_iff.2 fun m => by
    rw [inB r m] at o; cases o
  have start : ∀ w r, off K r = true → z w r = over U (over (slots new.steps lb) z c) c' w r := fun w r o => by
    rw [over_off (subU r o), over_off (subB r o)]
  have stop : ∀ w r, off K r = true → over U (over (slots new.steps lb) t c) c' w r = t w r := fun w r o => by
    rw [over_off (subU r o), over_off (subB r o)]
  generalize over U (over (slots new.steps lb) z c) c' = u at *
  generalize over U (over (slots new.steps lb) t c) c' = t' at *
  obtain ⟨okB, trB⟩ := gB.sites (read := u) cB inB (describes_entry u) fun _ _ _ => rfl
  have trB := trB fun y m e => by
    have := List.all_eq_true.1 kB y m
    simpa [e] using this
  obtain ⟨s, runA, obs⟩ := cut_step (H env) (cut_safe cA fA inA) (gB.cut cB inB)
  have okA : ∀ x ∈ sites old.steps la entry, x.known = true ∧ x.ok M u := fun x m => by
    have k := List.all_eq_true.1 kA x m
    refine ⟨k, ?_⟩
    rcases lone_or_paired (ks := ks) m with m | m
    · exact filled x m
    · exact okB x (picked_mem (same ▸ m)) k
  have gA := good_of_cut runA cA fA inA (describes_entry u) (fun _ _ _ => rfl) okA
  obtain ⟨s', back, sameS⟩ := gA.runs cA start
  refine ⟨s', t, rfl, ?_, ?_⟩
  · have flat : ∀ xs : List Site, trace u xs = trace u (xs.filter Site.event) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases e : x.event with
        | true => rw [List.filter_cons_of_pos e, trace, trace, List.flatMap_cons, List.flatMap_cons]; exact congrArg (_ ++ ·) ih
        | false =>
          rw [List.filter_cons_of_neg (by simp [e]), ← ih, trace, List.flatMap_cons, e]; rfl
    rw [trB, flat, ← events, ← flat]; exact back
  · rw [seen_same (c := old) obsA sameS]
    rw [← seen_same (c := new) obsB stop]
    exact obs

/-- The same for programs without a floating-point site. -/
theorem lift_det {old new : Code} {la lb : List Nat} {ks : List (Option Nat)} {p q : Program}
    {da : (cut old.steps la).all FPInst.direct = true} {db : (cut new.steps lb).all FPInst.direct = true}
    (H : p.Refines q) (left : p.withFP = oneBlock old.tag old.obs (cut old.steps la) da)
    (right : q.withFP = oneBlock new.tag new.obs (cut new.steps lb) db)
    (ok : checks old.steps la new.steps lb ks old.obs new.obs = true)
    (same : paired (sites old.steps la entry) ks = picked (sites new.steps lb entry) ks)
    (events : (sites old.steps la entry).filter Site.event = (sites new.steps lb entry).filter Site.event) :
    Refines old new :=
  lift (left ▸ right ▸ fpProgram_det.2 H) ok same events


/-! ### An operation table for a program with slots

The driver writes an ordinary program in which each result is a read of its slot, and a table that names the operation of
these reads. `code` puts the operations back. An operation without a result has one result of one bit that has no use. So
each operation has a place in the program. -/

/-- The operation whose first result is the register `dst`. It replaces `count` instructions. -/
structure Entry where
  dst : Nat
  count : Nat
  event : Bool
  name : String
  args : List (Nat × Nat)

/-- The register and the slot of a read of an entry register. -/
def slotRead : FPInst → Option ((Nat × Nat) × Nat)
  | .base (.det ⟨w, d, .input l⟩) => some ((w, d), l)
  | _ => none

def splice (T : List Entry) : Nat → List FPInst → List Step
  | _, [] => []
  | n + 1, _ :: rest => splice T n rest
  | 0, i :: rest =>
    match (slotRead i).bind fun r => T.find? fun e => e.dst == r.1.2 with
    | some e => .op e.event e.name e.args (((i :: rest).take e.count).filterMap fun j => (slotRead j).map (·.1)) ::
        splice T (e.count - 1) rest
    | none => .base i :: splice T 0 rest

def firstSlots (T : List Entry) : List FPInst → List Nat
  | [] => []
  | i :: rest =>
    match slotRead i with
    | some r => if T.any fun e => e.dst == r.1.2 then r.2 :: firstSlots T rest else firstSlots T rest
    | none => firstSlots T rest

/-- The function with its operations. Only the first block is read, and the claim needs a function with one block. -/
def code (p : FPProgram) (T : List Entry) : Code :=
  match p.blocks with
  | [⟨insts, .ret tag obs⟩] => ⟨splice T 0 insts, tag, obs⟩
  | _ => ⟨[], "", []⟩

def slotsOf (p : FPProgram) (T : List Entry) : List Nat := p.blocks.flatMap fun b => firstSlots T b.insts

def Step.shape : Step → Option (Bool × String × List (Nat × Nat) × Nat)
  | .base _ => none
  | .op event name args dsts => some (event, name, args, dsts.length)

/-- Each entry of the table is one operation of the function, in the same order. So no operation is lost. -/
def complete (p : FPProgram) (T : List Entry) : Bool :=
  (code p T).steps.filterMap Step.shape == T.map fun e => (e.event, e.name, e.args, e.count)

def partners (la lb : List Nat) : List (Option Nat) := la.map fun l => lb.idxOf? l


open Lean Meta Elab Tactic in
/-- Prove an equation with `Eq.refl` and let only the kernel compare the sides. For the site lists, the comparison of the
    elaborator can need minutes. -/
elab "opaque_refl" : tactic => do
  let goal ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← goal.getType)).eq? | throwError "the goal is not an equation"
  goal.assign (← mkEqRefl a)

end GMIR.Opaque
