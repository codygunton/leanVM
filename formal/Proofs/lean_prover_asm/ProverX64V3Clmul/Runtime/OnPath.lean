module

public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# Several facts of one run, on one path (x86-64)

`Eventually Q a` says that each run from `a` meets `Q`. Two such facts from one state speak of the same runs, but do not say in which order a run meets them. Here they are put on one path. **A path is a run that the machine can make**, given by its states. The theorems say: each run from `b` comes to a state `st` for which there is a path from `b` to `st` with `P`. They do
not say that this path is the way by which that run came to `st`, if the machine has two ways to it:

- `OnPath a l st`: a run from `a` to `st` through the states `l`, in this order;
- `Eventually.along`: a run from `a` that has come to `c` met `Q` on its way, or it meets `Q` from `c` on;
- `Can b C a P`: from the end of each path from `b` through the states `C`, then `a`, each run comes to a state to which such a path can be continued, with `P`, and `P` stays when more states are named on it. `P` speaks of the list of all named states.
  That `C` is a sublist of it (`C <+ L`) says that the path goes through the states `C` in this order;
- `Steps a l st`: a run from `a` to `st` with **every** state of it in `l`; **`Can.steps`**: a path given by all its states;
- `LegRead`: what a chain says of the next state `q` that it names after the states `D`, where the set of the stops there is `Stop`. `namedLeg`: `q` is on the path `L` after `D`. `firstLeg`: also, of
  the states that are after `D` on `L`, none before `q` is in `Stop`. **`first_or`**, `leg_first`: a chain with the first reading has the second, where a stop may stand in the place of the state;
- `Can.next`: one more state, at which `Q` holds; `Can.and`: two facts on the same path; **`Can.path`**: the path.

**Not said.** `firstLeg` is about the leg's own set of stops, not about a program address: that no earlier state was at the pc of a named state is not said, for our code or for a library's. A path
has the states of the calling thread only.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open scoped List

@[expose] public section

/-- **A run from `a` to `st` through the states `l`**, in this order. -/
def OnPath [Host] : MachineState → List MachineState → MachineState → Prop
  | a, [], st => Runs Host.exe a st
  | a, q :: l, st => Runs Host.exe a q ∧ OnPath q l st

/-- **From the end of each path from `b` through `C` and `a` each run comes to a state to which the path can be continued, with `P`**, a fact of the list of its named states that stays when more of them are named. -/
def Can [Host] (b : MachineState) (C : List MachineState) (a : MachineState) (P : List MachineState → Prop) : Prop :=
  ∀ l st, OnPath b l st → C ++ [a] <+ b :: l →
    Eventually (step1 Host.exe) (fun st' ↦ ∃ l', OnPath b l' st' ∧ b :: l <+ b :: l' ∧ ∀ L, b :: l' <+ L → P L) st

/-- **A run from `a` to `st` with every state of it in `l`**: each state of `l` is one step after the state before it, or the same state named again. -/
def Steps [Host] : MachineState → List MachineState → MachineState → Prop
  | a, [], st => a = st
  | a, q :: l, st => (a = q ∨ (∃ Q, _root_.step1 Host.exe a Q) ∧ StepTo Host.exe a q) ∧ Steps q l st

/-- **What a chain on the path `L` says of the next state `q` that it names** after the states `D`, for the set `Stop` of the stops that may stand in its place. -/
abbrev LegRead := List MachineState → (MachineState → Prop) → List MachineState → MachineState → Prop

/-- It is on the path `L` after `D`. -/
abbrev namedLeg : LegRead := fun L _ D q ↦ D ++ [q] <+ L

/-- **It is on the path `L` after `D`, and no stop came first**: of the states before `q`, none that is after the states `D` is in `Stop`. So a stop `q` is the first one of its leg. -/
def firstLeg : LegRead := fun L Stop D q ↦ ∃ u w, L = u ++ q :: w ∧ D <+ u ∧ ∀ s, D ++ [s] <+ u → ¬ Stop s

end

public section

section
variable {Stop X Y : MachineState → Prop} {L D : List MachineState} {q : MachineState}

theorem firstLeg.named (h : firstLeg L Stop D q) : namedLeg L Stop D q := by
  obtain ⟨u, w, rfl, h, -⟩ := h
  exact h.append (List.singleton_sublist.2 List.mem_cons_self)

/-- A stop after `D` has a first one. -/
private theorem exists_first (h : D ++ [q] <+ L) (hq : Stop q) : ∃ q', firstLeg L Stop D q' ∧ Stop q' := by
  induction L using List.reverseRecOn generalizing q with
  | nil => simp at h
  | append_singleton L x ih =>
    by_cases hs : ∃ s, D ++ [s] <+ L ∧ Stop s
    · obtain ⟨s, h1, h2⟩ := hs
      obtain ⟨q', ⟨u, w, h3, h4, h5⟩, h6⟩ := ih h1 h2
      exact ⟨q', ⟨u, w ++ [x], by rw [h3, List.append_assoc, List.cons_append], h4, h5⟩, h6⟩
    · obtain ⟨l1, l2, e, h1, h2⟩ := List.sublist_append_iff.1 h
      rcases List.sublist_singleton.1 h2 with rfl | rfl
      · exact absurd ⟨q, by rwa [e, List.append_nil], hq⟩ hs
      · obtain ⟨rfl, e⟩ := List.append_inj' e rfl
        obtain rfl : q = x := by simpa using e
        exact ⟨q, ⟨L, [], rfl, h1, fun s h1 h2 ↦ hs ⟨s, h1, h2⟩⟩, hq⟩

/-- **Where a chain names `q` after `D`, a stop came first, or none did before `q`.** -/
theorem first_or (h : D ++ [q] <+ L) : (∃ q', firstLeg L Stop D q' ∧ Stop q') ∨ firstLeg L Stop D q := by
  obtain ⟨u, v, rfl, h1, h2⟩ := List.append_sublist_iff.1 h
  obtain ⟨v1, w, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
  by_cases hs : ∃ s, D ++ [s] <+ u ++ v1 ∧ Stop s
  · obtain ⟨s, h3, h4⟩ := hs
    obtain ⟨q', ⟨u', w', h5, h6, h7⟩, h8⟩ := exists_first h3 h4
    exact .inl ⟨q', ⟨u', w' ++ q :: w, by rw [← List.append_assoc, h5, List.append_assoc, List.cons_append], h6, h7⟩, h8⟩
  · exact .inr ⟨u ++ v1, w, by rw [List.append_assoc], h1.trans (List.sublist_append_left _ _), fun s h1 h2 ↦ hs ⟨s, h1, h2⟩⟩

/-- **A leg of a chain up to its first stop.** -/
theorem leg_first (h : ∃ q, D ++ [q] <+ L ∧ (Stop q ∨ X q)) (hX : ∀ q, X q → Y q) : ∃ q, firstLeg L Stop D q ∧ (Stop q ∨ Y q) := by
  obtain ⟨q, h1, h⟩ := h
  exact (first_or h1).elim (fun ⟨q', h2, h3⟩ ↦ ⟨q', h2, .inl h3⟩) fun h2 ↦ ⟨q, h2, h.imp_right (hX q)⟩

end

variable [Host] {Q : MachineState → Prop} {a b c st : MachineState} {l C : List MachineState} {P P' : List MachineState → Prop}

theorem Steps.append {l' : List MachineState} (h : Steps a l b) (h' : Steps b l' c) : Steps a (l ++ l') c := by
  induction l generalizing a with
  | nil => obtain rfl : a = b := h; exact h'
  | cons q l ih => exact ⟨h.1, ih h.2⟩

theorem Steps.onPath (h : Steps a l st) : OnPath a l st := by
  induction l generalizing a with
  | nil => obtain rfl : a = st := h; exact .refl _
  | cons q l ih => exact ⟨h.1.elim (fun e ↦ e ▸ .refl _) fun h ↦ .step id h.1 h.2 (.refl _), ih h.2⟩

/-- The states of a run, with its end named again. -/
theorem runs_steps (h : Runs Host.exe a c) : ∃ l, Steps a (l ++ [c]) c := by
  induction h with
  | refl a => exact ⟨[], .inl rfl, rfl⟩
  | step _ h2 h3 _ ih => exact ih.elim fun l h ↦ ⟨_ :: l, .inr ⟨h2, h3⟩, h⟩

/-- **A path with all states of its run.** -/
theorem OnPath.steps (h : OnPath a l st) : ∃ l', Steps a l' st ∧ l <+ l' := by
  induction l generalizing a with
  | nil => exact (runs_steps h).elim fun _ h ↦ ⟨_, h, List.nil_sublist _⟩
  | cons q l ih =>
    obtain ⟨l1, h1⟩ := runs_steps h.1
    obtain ⟨l2, h2, h3⟩ := ih h.2
    exact ⟨l1 ++ [q] ++ l2, h1.append h2, by simpa using (List.nil_sublist l1).append (h3.cons_cons q)⟩

/-- A run keeps the base of FS. -/
theorem runs_base (hr : Runs Host.exe a c) : c.data.fsBase = a.data.fsBase := by
  induction hr with
  | refl a => rfl
  | step _ h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    exact ih.trans (h3 _ (step1_fsBase hQ)).2

private theorem along_raw (h : Eventually (_root_.step1 Host.exe) Q a) (hr : Runs Host.exe a c) :
    (∃ q, Q q ∧ Runs Host.exe a q ∧ Runs Host.exe q c) ∨ Eventually (_root_.step1 Host.exe) Q c := by
  induction hr with
  | refl a => exact .inr h
  | @step a a' c h1 h2 h3 h4 ih =>
    by_cases hq : Q a
    · exact .inl ⟨a, hq, .refl a, .step h1 h2 h3 h4⟩
    · cases h with
      | done _ h => exact absurd h hq
      | step _ mid hs hm => exact (ih (hm _ (h3 mid hs))).imp_left fun ⟨q, k1, k2, k3⟩ ↦ ⟨q, k1, .step h1 h2 h3 k2, k3⟩

/-- **A run from `a` that has come to `c`** met `Q` on its way, or it meets `Q` from `c` on. -/
theorem _root_.NativeRustcX64.Eventually.along (h : Eventually (step1 Host.exe) Q a) (hr : Runs Host.exe a c) :
    (∃ q, Q q ∧ Runs Host.exe a q ∧ Runs Host.exe q c) ∨ Eventually (step1 Host.exe) Q c := by
  by_cases hb : a.data.fsBase = Host.tp
  · exact (along_raw (eventually_of_step1At h hb) hr).imp (fun ⟨q, h1, h2⟩ ↦ ⟨q, h1.1, h2⟩) fun h ↦ (eventually_step1At h).mono fun _ h ↦ h.1
  · exact .inr (.step _ (fun _ ↦ False) (fun h ↦ absurd ((runs_base hr).symm.trans h) hb) fun _ h ↦ h.elim)

theorem OnPath.mem (h : OnPath a l st) {q : MachineState} (hq : q ∈ a :: l) : Runs Host.exe a q ∧ Runs Host.exe q st := by
  induction l generalizing a q with
  | nil =>
    obtain rfl := List.mem_singleton.1 hq
    exact ⟨.refl _, h⟩
  | cons b l ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨.refl _, h.1.trans (ih h.2 List.mem_cons_self).2⟩
    · exact ⟨h.1.trans (ih h.2 hq).1, (ih h.2 hq).2⟩

theorem OnPath.snoc (h : OnPath a l st) (hr : Runs Host.exe st c) : OnPath a (l ++ [c]) c := by
  induction l generalizing a with
  | nil => exact ⟨h.trans hr, .refl _⟩
  | cons b l ih => exact ⟨h.1, ih h.2⟩

/-- One more state after the first one. -/
private theorem insert_head (h : OnPath a l st) (hq : Eventually (step1 Host.exe) Q a) :
    (∃ q l', OnPath a l' st ∧ l <+ l' ∧ [q] <+ l' ∧ Q q) ∨ Eventually (step1 Host.exe) Q st := by
  induction l generalizing a with
  | nil => exact (hq.along h).imp_left fun ⟨q, k1, k2, k3⟩ ↦ ⟨q, [q], ⟨k2, k3⟩, List.nil_sublist _, .refl _, k1⟩
  | cons b l ih =>
    rcases hq.along h.1 with ⟨q, k1, k2, k3⟩ | hb
    · exact .inl ⟨q, q :: b :: l, ⟨k2, k3, h.2⟩, .cons _ (.refl _), .cons_cons _ (List.nil_sublist _), k1⟩
    · exact (ih h.2 hb).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, b :: l', ⟨h.1, k1⟩, .cons_cons _ k2, .cons _ k3, k4⟩

/-- One more state after `C` and `a`. -/
private theorem insert_after (h : OnPath b l st) (hc : C ++ [a] <+ b :: l) (hq : Eventually (step1 Host.exe) Q a) :
    (∃ q l', OnPath b l' st ∧ b :: l <+ b :: l' ∧ C ++ [a, q] <+ b :: l' ∧ Q q) ∨ Eventually (step1 Host.exe) Q st := by
  induction l generalizing b C with
  | nil =>
    match C, hc with
    | [], hc =>
      obtain rfl : a = b := by simpa using hc
      exact (insert_head h hq).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, .cons_cons _ k2, .cons_cons _ k3, k4⟩
    | c :: C, hc => simp at hc
  | cons d l ih =>
    have skip : ∀ {C : List MachineState}, C ++ [a] <+ d :: l → (∃ q l', OnPath b l' st ∧ b :: d :: l <+ b :: l' ∧ b :: (C ++ [a, q]) <+ b :: l' ∧ Q q) ∨
        Eventually (step1 Host.exe) Q st := fun hc ↦
      (ih h.2 hc).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, d :: l', ⟨h.1, k1⟩, .cons_cons _ k2, .cons_cons _ k3, k4⟩
    generalize e : C ++ [a] = D at hc
    cases hc with
    | cons _ hc => subst e; exact (skip hc).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, k2, (List.sublist_cons_self _ _).trans k3, k4⟩
    | cons_cons _ hc =>
      match C, e with
      | [], e =>
        obtain ⟨rfl, -⟩ := List.cons.inj e
        exact (insert_head h hq).imp_left fun ⟨q, l', k1, k2, k3, k4⟩ ↦ ⟨q, l', k1, .cons_cons _ k2, .cons_cons _ k3, k4⟩
      | c :: C, e =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact skip hc

/-- Nothing more to do. -/
theorem Can.pure (h : ∀ L, C ++ [a] <+ L → P L) : Can b C a P :=
  fun l _ hl hc ↦ .done _ ⟨l, hl, .refl _, fun _ hL ↦ h _ (hc.trans hL)⟩

theorem Can.mono (h : Can b C a P) (hp : ∀ L, C ++ [a] <+ L → P L → P' L) : Can b C a P' :=
  fun l st hl hc ↦ (h l st hl hc).mono fun _ ⟨l', k1, k2, k3⟩ ↦ ⟨l', k1, k2, fun L hL ↦ hp L (hc.trans (k2.trans hL)) (k3 L hL)⟩

/-- **Two facts on the same path.** -/
theorem Can.and (h : Can b C a P) (h' : Can b C a P') : Can b C a (fun L ↦ P L ∧ P' L) :=
  fun l st hl hc ↦ (h l st hl hc).bind fun st1 ⟨l1, k1, k2, k3⟩ ↦ (h' l1 st1 k1 (hc.trans k2)).mono fun _ ⟨l2, j1, j2, j3⟩ ↦
    ⟨l2, j1, k2.trans j2, fun L hL ↦ ⟨k3 L (j2.trans hL), j3 L hL⟩⟩

/-- **One more state on the path**, after `a`: one with `Q`, and the path goes on from it. -/
theorem Can.next (h : Eventually (step1 Host.exe) Q a) (k : ∀ q, Q q → Runs Host.exe b a → Runs Host.exe a q → Can b (C ++ [a]) q P) : Can b C a P := fun l st hl hc ↦ by
  have hba := (hl.mem (hc.subset (List.mem_append_right _ (List.mem_singleton_self a)))).1
  have go : ∀ q l' st', OnPath b l' st' → b :: l <+ b :: l' → C ++ [a, q] <+ b :: l' → Q q ∧ Runs Host.exe a q →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ l', OnPath b l' st' ∧ b :: l <+ b :: l' ∧ ∀ L, b :: l' <+ L → P L) st' := fun q l' st' h1 h2 h3 h4 ↦
    (k q h4.1 hba h4.2 l' st' h1 (by rwa [List.append_assoc])).mono fun _ ⟨l2, j1, j2, j3⟩ ↦ ⟨l2, j1, h2.trans j2, j3⟩
  rcases insert_after hl hc (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h) with ⟨q, l', h1, h2, h3, h4⟩ | hq
  · exact go q l' st h1 h2 h3 h4
  · refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) hq).bind fun q ⟨h4, h5⟩ ↦ go q (l ++ [q]) q (hl.snoc h5) (.cons_cons _ (List.sublist_append_left _ _)) ?_ h4
    have := hc.append (List.Sublist.refl [q])
    simpa using this

/-- **Each run from `b` comes to a state `st` for which there is a path from `b` to `st` with `P`.** -/
theorem Can.path (h : Can b [] b P) : Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath b l st ∧ P (b :: l)) b :=
  (h [] b (.refl b) (.refl _)).mono fun _ ⟨l, k1, _, k3⟩ ↦ ⟨l, k1, k3 _ (.refl _)⟩

/-- **Each run from `b` comes to a state `st` for which there is a path from `b` to `st` with `P`**, given by all its states. It need not be the way of that run. -/
theorem Can.steps (h : Can b [] b P) : Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps b l st ∧ P (b :: l)) b :=
  (h [] b (.refl b) (.refl _)).mono fun _ ⟨_, k1, _, k3⟩ ↦ k1.steps.imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, k3 _ (h2.cons_cons _)⟩

end

#guard_axioms NativeRustcX64.Eventually.along
#guard_axioms Can.and
#guard_axioms Can.next
#guard_axioms Can.path
#guard_axioms Can.steps
#guard_axioms first_or

end ProverX64V3Clmul.DispKit
