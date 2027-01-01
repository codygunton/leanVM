module

public import ProverX64V3Clmul.Runtime.OnRun

/-!
# One given execution, and what stands at which place in it

`Trace t`: `t` is one modeled execution, a state for each number of steps. From each state that can step, the next is one of its next states; a state that can not step stays.

- `Eventually.along_trace`: from `t i` with `Eventually P`, there is a `j ≥ i` with `P (t j)`;
- **`Later t p G`**: a set of states that is made from the execution: each time `i ≥ p` at which the execution is in the state is followed by a time `k ≥ i` with `G k`. `G` speaks of places, so it can say that a call, its return and a stop stand in this order in
  this execution. As a set of states `Later` can be an end of every walk;
- **`later_of_cont`**: from `Eventually P s` and a continuation from each `P` state. A walk with `Later` as an end has to use a callee so: with what follows its return. "It returns, or it is at an end" loses the order, since another branch of the callee can come
  to a state that this execution met before the call;
- `Placed3 t p k a b`: in `t`, from `p` on, a state in `a` and after it one in `b` stand before the place `k`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

variable [Host]

/-- **One modeled execution**, by Kraken's own step: `exists_trace` shows one from each state, whatever the base of FS. -/
def Trace (t : Nat → MachineState) : Prop :=
  ∀ n, ((∃ Q, _root_.step1 Host.exe (t n) Q) ∧ StepTo Host.exe (t n) (t (n + 1))) ∨ ((¬ ∃ Q, _root_.step1 Host.exe (t n) Q) ∧ t (n + 1) = t n)

/-- **Each time from `p` on at which the execution is in `st` is followed by a time with `G`.** -/
def Later (t : Nat → MachineState) (p : Nat) (G : Nat → Prop) (st : MachineState) : Prop := ∀ i, p ≤ i → t i = st → ∃ k, i ≤ k ∧ G k

/-- **`a` and then `b` stand before the place `k`**, from `p` on. -/
def Placed3 (t : Nat → MachineState) (p k : Nat) (a b : MachineState) : Prop := ∃ i j, p ≤ i ∧ i < j ∧ j < k ∧ t i = a ∧ t j = b

end

public section

variable [Host] {P : MachineState → Prop} {t : Nat → MachineState} {p i : Nat} {G : Nat → Prop} {s : MachineState}

/-- **Where Kraken has no step, an execution stays**, whatever the base of FS. -/
theorem Trace.stays (ht : Trace t) (h : ¬ ∃ Q, _root_.step1 Host.exe (t i) Q) : t (i + 1) = t i := (ht i).elim (fun h1 ↦ absurd h1.1 h) (·.2)

/-- **An execution keeps the base of FS.** -/
theorem Trace.base (ht : Trace t) : ∀ i, (t i).data.fsBase = (t 0).data.fsBase
  | 0 => rfl
  | i + 1 => by
    refine Eq.trans ?_ (ht.base i)
    rcases ht i with ⟨⟨Q, hQ⟩, h⟩ | h
    · exact (h _ (step1_fsBase hQ)).2
    · rw [h.2]

private theorem along_raw (h : Eventually (_root_.step1 Host.exe) P s) (ht : Trace t) (hi : t i = s) : ∃ j, i ≤ j ∧ P (t j) := by
  induction h generalizing i with
  | done s h => exact ⟨i, Nat.le_refl _, hi ▸ h⟩
  | step s mid hs _ ih =>
    subst hi
    obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs⟩
    obtain ⟨j, h1, h2⟩ := ih _ (h mid hs) rfl
    exact ⟨j, Nat.le_of_succ_le h1, h2⟩

/-- **An execution comes to what each run comes to**, from a state with the base of the run's thread. -/
theorem _root_.NativeRustcX64.Eventually.along_trace (h : Eventually (step1 Host.exe) P s) (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (hi : t i = s) :
    ∃ j, i ≤ j ∧ P (t j) :=
  (along_raw (eventually_of_step1At h ((congrArg (·.data.fsBase) hi).symm.trans (ht.base i |>.trans hb))) ht hi).imp fun _ h ↦ ⟨h.1, h.2.1⟩

/-- `Later` after a run. -/
theorem later_of_eventually (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) (Later t p G) s) : Later t p G s := fun i hp hi ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hb hi
  obtain ⟨k, h3, h4⟩ := h2 j (Nat.le_trans hp h1) rfl
  exact ⟨k, Nat.le_trans h1 h3, h4⟩

/-- **A callee with its continuation.** -/
theorem later_of_cont (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) P s)
    (hc : ∀ r, P r → Eventually (step1 Host.exe) (Later t p G) r) : Later t p G s :=
  later_of_eventually ht hb (h.bind hc)

/-- A walk with the ends `Q` or `Later`, where `Q` gives `G` at its place. -/
theorem later_of_ends {Q : MachineState → Prop} (ht : Trace t) (hb : (t 0).data.fsBase = Host.tp) (h : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ Later t p G st) s)
    (hQ : ∀ k, p ≤ k → Q (t k) → G k) : Later t p G s :=
  later_of_eventually ht hb (h.mono fun _ h ↦ h.elim (fun h i hp hi ↦ ⟨i, Nat.le_refl _, hQ i hp (hi ▸ h)⟩) id)

omit [Host] in
/-- **An execution from `t p` has a place with `G`.** -/
theorem Later.place (h : Later t p G (t p)) : ∃ k, p ≤ k ∧ G k := h p (Nat.le_refl _) rfl

omit [Host] in
theorem Placed3.mono {k k' : Nat} {a b : MachineState} (h : Placed3 t p k a b) (hk : k ≤ k') : Placed3 t p k' a b :=
  let ⟨i, j, h1, h2, h3, h4⟩ := h; ⟨i, j, h1, h2, Nat.lt_of_lt_of_le h3 hk, h4⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms NativeRustcX64.Eventually.along_trace
#guard_axioms ProverX64V3Clmul.DispKit.later_of_cont
