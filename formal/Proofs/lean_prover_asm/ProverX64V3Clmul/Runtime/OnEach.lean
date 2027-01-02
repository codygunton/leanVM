module

public import ProverX64V3Clmul.Runtime.OnPath
import ProverAsm.Heavy

/-!
# Several facts of one trace, on the trace itself (x86-64)

`Can` (`OnPath.lean`) says: each run comes to a state for which the machine has a path with `P`. If the machine has two ways to that state, the path need not be the one that the run took. Here the states of a trace are kept, so `P` is
said of the trace itself:

- `Trail a l st`: a trace from `a` to `st`, with its states `l`, each one step after the state before it;
- `Names T M`: `M` names the states of the trace `T`, all of them, in their order, some more than once in one place;
- `OnEach P`: `Eventually`, on states with their history. **`Eventually.onEach`**: what each run comes to, each trace comes to, with its own states;
- **`EachTrace b P`**: each trace from `b` comes to a state up to which its own states have `P`; `EachTrace.steps`: so each run comes to a state for which there is a list of its states with `P`;
- `CanEach`: the chain for each trace, with the rules of `Can`;
- **`CanIn μ`**: the chain for the kind `μ`: `Can` for `path`, `CanEach` for `each`. A theorem on `CanIn μ` holds for both; `CanIn.each`: the end for each trace;
- `OnEach.along`: the same for one given trace.

**How the places are.** The states that `P` names stand in the trace in that order; two names may be the same state of the trace, and then the two states are equal.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open scoped List

@[expose] public section

/-- **A trace from `a` to `st`**: `l` has the states after `a`, each one step after the state before it, and no other state. -/
def Trail [Host] : MachineState → List MachineState → MachineState → Prop
  | a, [], st => a = st
  | a, q :: l, st => ((∃ Q, Host.step a Q) ∧ StepTo Host.exe a q) ∧ Trail q l st

/-- **`M` names the states of the trace `T`**: all of them, in their order, and some more than once in one place. -/
inductive Names : List MachineState → List MachineState → Prop
  | nil : Names [] []
  | cons {T M : List MachineState} (q : MachineState) : Names T M → Names (q :: T) (q :: M)
  | again {T M : List MachineState} {q : MachineState} : Names (q :: T) (q :: M) → Names (q :: T) (q :: q :: M)

/-- **Each trace that goes on from `st`, with the states `T` before it, comes to `P`** of its own states and the state where it is then. It is `Eventually` on states with their history. -/
inductive OnEach [Host] (P : List MachineState → MachineState → Prop) : List MachineState → MachineState → Prop
  | done {T : List MachineState} {st : MachineState} : P T st → OnEach P T st
  | step {T : List MachineState} {st : MachineState} (mid : MachineState → Prop) : Host.step st mid → (∀ q, mid q → OnEach P (T ++ [q]) q) → OnEach P T st

/-- **Each trace from `b` comes to a state up to which its own states have `P`**: `P` holds of the list of them, where some may be named more than once in one place.
It speaks of the thread whose FS base is `Host.tp`, as `step1` does: from a `b` with another base it says nothing. -/
def EachTrace [Host] (b : MachineState) (P : List MachineState → Prop) : Prop :=
  b.data.fsBase = Host.tp → OnEach (fun T st ↦ Trail b T st ∧ ∃ M, Names (b :: T) M ∧ P M) [] b

/-- **Each trace from `b` whose states are named with `C`, then `a`, goes on to one with `P`**, a fact of the list of its named states that stays when more of them are named. As in `EachTrace`, `b` is a state of the thread. -/
def CanEach [Host] (b : MachineState) (C : List MachineState) (a : MachineState) (P : List MachineState → Prop) : Prop :=
  b.data.fsBase = Host.tp → ∀ T M st, Trail b T st → Names (b :: T) M → C ++ [a] <+ M → OnEach (fun T' _ ↦ ∃ M', Names (b :: T') M' ∧ M <+ M' ∧ ∀ L, M' <+ L → P L) T st

/-- **The two kinds of a chain.** `path`: a path that the machine can take to the state where a run is. `each`: the trace itself. -/
inductive ChainKind | path | each

/-- **A chain of the kind `μ`.** -/
def CanIn [Host] (μ : ChainKind) (b : MachineState) (C : List MachineState) (a : MachineState) (P : List MachineState → Prop) : Prop :=
  match μ with
  | .path => Can b C a P
  | .each => CanEach b C a P

end

public section

variable [Host] {Q : MachineState → Prop} {a b c st : MachineState} {l C : List MachineState} {P P' : List MachineState → Prop} {μ : ChainKind}

/-! ## The states of one trace -/

theorem Trail.runs (h : Trail a l st) : Runs Host.exe a st := by
  induction l generalizing a with
  | nil => obtain rfl : a = st := h; exact .refl _
  | cons q l ih => exact .step id h.1.1 h.1.2 (ih h.2)

theorem Trail.append {l' : List MachineState} (h : Trail a l b) (h' : Trail b l' c) : Trail a (l ++ l') c := by
  induction l generalizing a with
  | nil => obtain rfl : a = b := h; exact h'
  | cons q l ih => exact ⟨h.1, ih h.2⟩

private theorem Trail.last {T : List MachineState} {q : MachineState} (h : Trail a (T ++ [q]) st) : st = q := by
  induction T generalizing a with
  | nil => exact h.2.symm
  | cons _ T ih => exact ih h.2

omit [Host] in
theorem Names.refl (T : List MachineState) : Names T T := by
  induction T with
  | nil => exact .nil
  | cons q T ih => exact .cons q ih

omit [Host] in
private theorem Names.append {T M : List MachineState} (h : Names T M) (r : List MachineState) : Names (T ++ r) (M ++ r) := by
  induction h with
  | nil => exact .refl r
  | cons q _ ih => exact .cons q ih
  | again _ ih => exact .again ih

omit [Host] in
/-- A state is named again. -/
private theorem Names.twice {T M : List MachineState} (h : Names T M) {u v : List MachineState} (e : M = u ++ a :: v) : Names T (u ++ a :: a :: v) := by
  induction h generalizing u with
  | nil => simp at e
  | cons q h ih =>
    match u, e with
    | [], e => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .again (.cons _ h)
    | _ :: u, e => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .cons _ (ih rfl)
  | @again T M q h ih =>
    match u, e with
    | [], e => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .again (.again h)
    | [_], e => cases e; exact .again (.again h)
    | _ :: d :: u, e => cases e; exact .again (ih (u := _ :: u) rfl)

/-- The named states are a run with each state of it (`Steps`). -/
theorem Names.steps {T M : List MachineState} (hT : Trail a T st) (h : Names (a :: T) M) : ∃ l, M = a :: l ∧ Steps a l st := by
  generalize e : a :: T = T0 at h
  induction h generalizing a T with
  | nil => cases e
  | @cons T0 M q h ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    match T, hT with
    | [], hT => cases h; exact ⟨[], rfl, hT⟩
    | d :: T, hT =>
      obtain ⟨l, rfl, hl⟩ := ih hT.2 rfl
      exact ⟨_, rfl, .inr hT.1, hl⟩
  | @again T0 M q h ih =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨l, e, h⟩ := ih hT rfl
    obtain ⟨-, rfl⟩ := List.cons.inj e
    exact ⟨_, rfl, .inl rfl, h⟩

private theorem Steps.suffix {u v : List MachineState} (h : Steps b l st) (e : b :: l = u ++ a :: v) : Steps a v st := by
  induction u generalizing b l with
  | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact h
  | cons d u ih =>
    obtain ⟨-, e⟩ := List.cons.inj e
    match l, e with
    | [], e => simp at e
    | q :: l, e => exact ih h.2 e

/-- A run with its states `l` met `Q` at one of them, or it meets `Q` from its end on. -/
private theorem Steps.met_raw (h : Steps a l st) (hq : Eventually (Host.step) Q a) :
    (∃ q ∈ a :: l, Q q) ∨ Eventually (Host.step) Q st := by
  induction l generalizing a with
  | nil => obtain rfl : a = st := h; exact .inr hq
  | cons d l ih =>
    have go : Eventually (Host.step) Q d → _ := fun hd ↦ (ih h.2 hd).imp_left fun ⟨q, h1, h2⟩ ↦ (⟨q, List.mem_cons_of_mem a h1, h2⟩ : ∃ q ∈ a :: d :: l, Q q)
    rcases h.1 with rfl | hs
    · exact go hq
    · cases hq with
      | done _ hq => exact .inl ⟨a, List.mem_cons_self, hq⟩
      | step _ mid h1 h2 => exact go (h2 _ (hs.2 mid h1))

private theorem Steps.met (h : Steps a l st) (hq : Eventually (step1 Host.exe) Q a) : (∃ q ∈ a :: l, Q q) ∨ Eventually (step1 Host.exe) Q st := by
  by_cases hb : a.data.fsBase = Host.tp
  · exact (h.met_raw (hq.atBase hb)).imp (fun ⟨q, h1, h2⟩ ↦ ⟨q, h1, h2.1⟩) fun h ↦ h.guard.mono fun _ h ↦ h.1
  · have hr : Runs Host.exe a st := (h.onPath.mem List.mem_cons_self).2
    exact .inr (.step _ (fun _ ↦ False) (fun h ↦ absurd ((runs_base hr).symm.trans h) hb) fun _ h ↦ h.elim)

section
variable {R R' : List MachineState → MachineState → Prop} {T : List MachineState}

theorem OnEach.mono (h : OnEach R T st) (hp : ∀ T st, R T st → R' T st) : OnEach R' T st := by
  induction h with
  | done h => exact .done (hp _ _ h)
  | step mid h _ ih => exact .step mid h ih

theorem OnEach.bind (h : OnEach R T st) (hp : ∀ T st, R T st → OnEach R' T st) : OnEach R' T st := by
  induction h with
  | done h => exact hp _ _ h
  | step mid h _ ih => exact .step mid h ih

/-- **The history costs nothing**: what each run comes to, each trace comes to, with its own states. -/
theorem _root_.NativeRustcX64.Eventually.onEach (hb : st.data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) Q st) (hT : Trail b T st) :
    OnEach (fun T' st' ↦ Trail b T' st' ∧ Q st' ∧ ∃ r, T' = T ++ r) T st := by
  refine OnEach.mono (R := fun T' st' ↦ Trail b T' st' ∧ (Q st' ∧ st'.data.fsBase = Host.tp) ∧ ∃ r, T' = T ++ r) ?_ fun _ _ h ↦ ⟨h.1, h.2.1.1, h.2.2⟩
  replace h := h.atBase hb
  clear hb
  induction h generalizing T with
  | done s hq => exact .done ⟨hT, hq, [], (List.append_nil T).symm⟩
  | step s mid hs _ ih =>
    refine .step (fun q ↦ mid q ∧ StepTo Host.exe s q) (stepOn_mono (fun _ h ↦ ⟨h.1, h.2.2⟩) (stepOn_meet hs)) fun q hq ↦ ?_
    exact (ih q hq.1 (hT.append (l' := [q]) ⟨⟨⟨_, hs⟩, hq.2⟩, rfl⟩)).mono fun _ _ ⟨h1, h2, r, h3⟩ ↦ ⟨h1, h2, q :: r, by rw [h3, List.append_assoc]; rfl⟩

/-- Without the history. -/
theorem OnEach.eventually (h : OnEach R T st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ T', R T' st') st := by
  induction h with
  | done h => exact .done _ ⟨_, h⟩
  | step mid h _ ih => exact .step _ mid (fun _ ↦ h) ih

/-- The traces themselves. -/
theorem OnEach.trace (h : OnEach R T st) (hT : Trail b T st) : OnEach (fun T' st' ↦ Trail b T' st' ∧ R T' st') T st := by
  induction h with
  | done h => exact .done ⟨hT, h⟩
  | step mid hs _ ih => exact .step (fun q ↦ mid q ∧ StepTo Host.exe _ q) (stepOn_mono (fun _ h ↦ ⟨h.1, h.2.2⟩) (stepOn_meet hs)) fun q hq ↦ ih q hq.1 (hT.append (l' := [q]) ⟨⟨⟨_, hs⟩, hq.2⟩, rfl⟩)

/-- **For one given trace `r` from `st`**: a part of it from its start on has `R`, or it can go on, and each way comes to `R`. -/
theorem OnEach.along {r : List MachineState} {c : MachineState} (h : OnEach R T st) (hr : Trail st r c) :
    (∃ r1 r2 q, r = r1 ++ r2 ∧ Trail st r1 q ∧ R (T ++ r1) q) ∨ OnEach R (T ++ r) c := by
  induction r generalizing T st with
  | nil => obtain rfl : st = c := hr; exact .inr (by rwa [List.append_nil])
  | cons d r ih =>
    cases h with
    | done h => exact .inl ⟨[], _, st, rfl, rfl, by rwa [List.append_nil]⟩
    | step mid h1 h2 =>
      have h := ih (h2 d (hr.1.2 mid h1)) hr.2
      simp only [List.append_assoc, List.singleton_append] at h
      exact h.imp_left fun ⟨r1, r2, q, e, k1, k2⟩ ↦ ⟨d :: r1, r2, q, by rw [e]; rfl, ⟨hr.1, k1⟩, k2⟩

end

/-! ## The chain for each trace -/

/-- Nothing more to do. -/
theorem CanEach.pure (h : ∀ L, C ++ [a] <+ L → P L) : CanEach b C a P :=
  fun _ _ M _ _ hM hc ↦ .done ⟨M, hM, .refl _, fun _ hL ↦ h _ (hc.trans hL)⟩

theorem CanEach.mono (h : CanEach b C a P) (hp : ∀ L, C ++ [a] <+ L → P L → P' L) : CanEach b C a P' :=
  fun hb T M st hT hM hc ↦ (h hb T M st hT hM hc).mono fun _ _ ⟨M', k1, k2, k3⟩ ↦ ⟨M', k1, k2, fun L hL ↦ hp L (hc.trans (k2.trans hL)) (k3 L hL)⟩

/-- **Two facts on the same path.** -/
theorem CanEach.and (h : CanEach b C a P) (h' : CanEach b C a P') : CanEach b C a (fun L ↦ P L ∧ P' L) :=
  fun hb T M st hT hM hc ↦ ((h hb T M st hT hM hc).trace hT).bind fun T1 st1 ⟨hT1, M1, k1, k2, k3⟩ ↦ (h' hb T1 M1 st1 hT1 k1 (hc.trans k2)).mono fun _ _ ⟨M2, j1, j2, j3⟩ ↦
    ⟨M2, j1, k2.trans j2, fun L hL ↦ ⟨k3 L (j2.trans hL), j3 L hL⟩⟩

/-- **One more state on the path**, after `a`: one with `Q`, and the path goes on from it. -/
theorem CanEach.next (h : Eventually (step1 Host.exe) Q a) (k : ∀ q, Q q → Runs Host.exe b a → Runs Host.exe a q → CanEach b (C ++ [a]) q P) : CanEach b C a P := fun hb T M st hT hM hc ↦ by
  obtain ⟨u, v, rfl, h1, h2⟩ := List.append_sublist_iff.1 hc
  obtain ⟨v1, v, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
  obtain ⟨l, e, hl⟩ := hM.steps hT
  have hs : Steps a v st := hl.suffix (u := u ++ v1) (by rw [← e, List.append_assoc])
  have hba : Runs Host.exe b a := (hl.onPath.mem (e ▸ List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))).1
  have hu : C <+ u ++ v1 := h1.trans (List.sublist_append_left _ _)
  rw [← List.append_assoc] at hM ⊢
  -- a state with `Q` among the named ones
  have here : ∀ q ∈ a :: v, Q q → Runs Host.exe a q → OnEach (fun T' _ ↦ ∃ M', Names (b :: T') M' ∧ u ++ v1 ++ a :: v <+ M' ∧ ∀ L, M' <+ L → P L) T st := fun q hq h3 h4 ↦ by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (k q h3 hba h4 hb T _ st hT (hM.twice rfl) (by simpa using hu.append (List.Sublist.cons_cons q (List.Sublist.cons_cons q (List.nil_sublist v))))).mono
        fun _ _ ⟨M', j1, j2, j3⟩ ↦ ⟨M', j1, ((List.Sublist.refl _).append (List.sublist_cons_self q _)).trans j2, j3⟩
    · exact k q h3 hba h4 hb T _ st hT hM (by simpa using hu.append (List.Sublist.cons_cons a (List.singleton_sublist.2 hq)))
  rcases hs.met (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h) with ⟨q, hq, h3, h4⟩ | hq
  · exact here q hq h3 h4
  · refine (hq.onEach ((runs_base hT.runs).trans hb) hT).bind fun T' q ⟨hT', ⟨h3, h4⟩, r, e'⟩ ↦ ?_
    subst e'
    rcases List.eq_nil_or_concat' r with rfl | ⟨r, d, rfl⟩
    · rw [List.append_nil] at hT' ⊢
      obtain rfl : q = st := by
        have := hT'; clear * - hT this
        induction T generalizing b with
        | nil => exact Eq.trans (Eq.symm this) hT
        | cons d T ih => exact ih hT.2 this.2
      refine here q ?_ h3 h4
      clear * - hs
      induction v generalizing a with
      | nil => obtain rfl : a = q := hs; exact List.mem_cons_self
      | cons d v ih => exact List.mem_cons_of_mem _ (ih hs.2)
    · replace hT' : Trail b (T ++ r ++ [d]) q := by simpa using hT'
      obtain rfl : q = d := hT'.last
      refine (k q h3 hba h4 hb (T ++ (r ++ [q])) _ q (by simpa using hT') (hM.append (r ++ [q])) ?_).mono fun _ _ ⟨M', j1, j2, j3⟩ ↦ ⟨M', j1, (List.sublist_append_left _ _).trans j2, j3⟩
      have := (hu.append (List.Sublist.cons_cons a (List.nil_sublist v))).append (List.sublist_append_right r [q])
      simpa using this

/-! ## The chain of either kind -/

/-- Nothing more to do. -/
theorem CanIn.pure (h : ∀ L, C ++ [a] <+ L → P L) : CanIn μ b C a P := by
  cases μ
  · exact Can.pure h
  · exact CanEach.pure h

theorem CanIn.mono (h : CanIn μ b C a P) (hp : ∀ L, C ++ [a] <+ L → P L → P' L) : CanIn μ b C a P' := by
  cases μ
  · exact Can.mono h hp
  · exact CanEach.mono h hp

/-- **Two facts on the same path.** -/
theorem CanIn.and (h : CanIn μ b C a P) (h' : CanIn μ b C a P') : CanIn μ b C a (fun L ↦ P L ∧ P' L) := by
  cases μ
  · exact Can.and h h'
  · exact CanEach.and h h'

/-- **One more state on the path**, after `a`: one with `Q`, and the path goes on from it. -/
theorem CanIn.next (h : Eventually (step1 Host.exe) Q a) (k : ∀ q, Q q → Runs Host.exe b a → Runs Host.exe a q → CanIn μ b (C ++ [a]) q P) : CanIn μ b C a P := by
  cases μ
  · exact Can.next h k
  · exact CanEach.next h k

/-- **On each trace from `b`** there is a state up to which the trace's own states have `P`, or the trace has not come so far and goes on to one. -/
theorem CanIn.each (h : CanIn .each b [] b P) : EachTrace b P :=
  fun hb ↦ ((h hb [] [b] b rfl (.refl _) (.refl _)).trace rfl).mono fun _ _ ⟨h1, M, h2, _, h3⟩ ↦ ⟨h1, M, h2, h3 _ (.refl _)⟩

/-- A further fact of the named states: they are a run with each state of it (`Steps`). -/
theorem EachTrace.mono (h : EachTrace b P) (hp : ∀ l st, Steps b l st → P (b :: l) → P' (b :: l)) : EachTrace b P' :=
  fun hb ↦ OnEach.mono (h hb) fun _ _ ⟨h1, _, h2, h3⟩ ↦ let ⟨_, e, h4⟩ := h2.steps h1; ⟨h1, _, h2, e ▸ hp _ _ h4 (e ▸ h3)⟩

/-- **For each run some list of its states has `P`.** This forgets that it is the run's own list. -/
theorem EachTrace.steps (h : EachTrace b P) : Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps b l st ∧ P (b :: l)) b := by
  by_cases hb : b.data.fsBase = Host.tp
  · exact (h hb).eventually.mono fun _ ⟨_, h1, _, h2, h3⟩ ↦ (h2.steps h1).elim fun l ⟨e, h⟩ ↦ ⟨l, h, e ▸ h3⟩
  · exact .step _ (fun _ ↦ False) (fun h ↦ absurd h hb) fun _ h ↦ h.elim

end

#guard_axioms NativeRustcX64.Eventually.onEach
#guard_axioms CanIn.next
#guard_axioms CanIn.each
#guard_axioms OnEach.along

end ProverX64V3Clmul.DispKit
