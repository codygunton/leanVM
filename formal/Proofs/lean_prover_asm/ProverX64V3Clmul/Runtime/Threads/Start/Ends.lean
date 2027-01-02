import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# Every start ends (threads, a thread's start)

`start_ends`: in a fair run, a worker `i` in its start from `n` (`StartSafeAt` at every moment before its start's
end and before a stop of any thread, as `StartSafe` gives it) comes, at some moment from `n` on, to an end of its
start (`StartEnd`) or some thread stands at a stop (`EndStop`), given a bound on its own steps (`StartBound`): by the
time it has taken `N` steps of its own from `n`, its start ended or a thread stopped.

The argument is the scheduler's. While the start neither ended nor met a stop, `StartSafeAt` says the worker runs
(`RunsAt`): running, and able to step once its buffer is empty. So it steps again (`own_step`): it steps, or its
buffer drains without a step of it (`Lift.drain_wait`, the fairness of the buffers), and then, its buffer staying empty
and it able to step, the fairness of the threads makes it step. So it takes `N` steps (`steps_of_runs`), and the
bound gives the end.

`StartBound` itself is the start's walk counted: the start's stages are fixed code, walked without a loop, a library
call one step of the model (`LibCallAt`); its proof is not here (the stages' `Advance`, `Start/Safe.lean`, is a
safety statement at each moment and carries no count).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Thread `i` takes `N` steps from `a` before `b`**: its `N`-th step at some `k < b`, after `N - 1` steps before
`k`. -/
def Steps (r : Run (arch lib Call Spawn)) (i a : Nat) : Nat → Nat → Prop
  | b, 0 => a ≤ b
  | b, N + 1 => ∃ k, k < b ∧ Lift.IS r i k ∧ Steps r i a k N

/-- **Thread `i`'s start ended at `k`**: it stands there at an end of `StartEnd`, on its view. -/
def EndAt (r : Run (arch lib Call Spawn)) (i : Nat) (sp tb p wp t : BitVec 64) (x0 num k : Nat) : Prop :=
  ∃ t', (r.s k).thr i = some t' ∧
    StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s k).view (arch lib Call Spawn) i))

/-- **The start ended or a thread stopped at `k`** (`EndStop`, `StartSafe`'s stops). -/
def EndOrStop (r : Run (arch lib Call Spawn)) (i : Nat) (sp tb p wp t : BitVec 64) (x0 num k : Nat) : Prop :=
  EndAt r i sp tb p wp t x0 num k ∨ ¬ NoStop (EndStop lib) (r.s k)

/-- **Thread `i`'s start, entered at `n`, is done within `N` steps of its own**: whenever it has taken `N` steps from
`n` before `M`, its start ended, or a thread stood at a stop, at some moment from `n` up to `M`. -/
def StartBound (r : Run (arch lib Call Spawn)) (i n : Nat) (sp tb p wp t : BitVec 64) (x0 num N : Nat) : Prop :=
  ∀ M, Steps r i n M N → ∃ k, n ≤ k ∧ k ≤ M ∧ EndOrStop r i sp tb p wp t x0 num k

variable {r : Run (arch lib Call Spawn)} {i n : Nat}

theorem Steps.le : ∀ {N b}, Steps r i n b N → n ≤ b
  | 0, _, h => h
  | _ + 1, _, ⟨_, hk, _, h⟩ => by have := h.le; omega

theorem Steps.mono : ∀ {N b b'}, b ≤ b' → Steps r i n b N → Steps r i n b' N
  | 0, _, _, hb, h => Nat.le_trans h hb
  | _ + 1, _, _, hb, ⟨k, hk, hIS, h⟩ => ⟨k, by omega, hIS, h⟩

/-- **A running thread steps again** (the fairness of the threads and of the buffers): thread `i`, running at every
moment from `a` on and able to step there once its buffer is empty, takes a step at some `k ≥ a`. -/
theorem own_step (hfair : r.Fair) {a : Nat}
    (hrun : ∀ M, a ≤ M → (r.s M).buf i = [] → Enabled (arch lib Call Spawn) i (r.s M)) :
    ∃ k, a ≤ k ∧ Lift.IS r i k := by
  by_contra hno
  have hnone : ∀ k, a ≤ k → ¬ Lift.IS r i k := fun k hk h ↦ hno ⟨k, hk, h⟩
  -- its buffer drains without a step of it
  obtain ⟨ke, hke, hbe, -⟩ := (Lift.drain_wait r hfair i _ a (Nat.le_refl _)).resolve_left
    fun ⟨k, hk, h⟩ ↦ hnone k hk h
  -- then it is scheduled, or unable to step with an empty buffer
  obtain ⟨k, hk, hk'⟩ := hfair.threads i ke
  rcases hk' with h | h
  · exact hnone k (by omega) h
  · have hs0 := Lift.size_mono r (a := ke) (k - ke) fun j h1 _ ↦ hnone j (by omega)
    rw [show ke + (k - ke) = k by omega, hbe] at hs0
    have hb : (r.s k).buf i = [] := Lift.size_eq_zero (by simp [Lift.size] at hs0 ⊢; omega)
    exact h (hrun k (by omega) hb)

/-- **A thread running from `n` on takes any number of steps.** -/
theorem steps_of_runs (hfair : r.Fair)
    (hrun : ∀ M, n ≤ M → (r.s M).buf i = [] → Enabled (arch lib Call Spawn) i (r.s M)) :
    ∀ N, ∃ M, Steps r i n M N
  | 0 => ⟨n, Nat.le_refl n⟩
  | N + 1 => by
    obtain ⟨M, hM⟩ := steps_of_runs hfair hrun N
    obtain ⟨k, hk, hIS⟩ := own_step hfair (a := M) fun M' hM' ↦ hrun M' (by have := hM.le; omega)
    exact ⟨k + 1, k, by omega, hIS, hM.mono hk⟩

/-- **Every start ends** (`start_ends`): in a fair run, thread `i`, in its start from `n` with `StartSafeAt` at
every `M` before its start's end and before a stop of any thread (`hsafe`, `StartSafe`'s conclusion at `n = 0`), and
done within `N` steps of its own (`StartBound`), comes at some `k ≥ n` to an end of its start (`StartEnd`) or some
thread stands at a stop (`EndStop`) there. -/
theorem start_ends (hfair : r.Fair) {F : BitVec 64 → Prop} {sp tb p wp t : BitVec 64} {x0 num N : Nat}
    (hsafe : ∀ M, (∀ j, n ≤ j → j < M → NoStop (EndStop lib) (r.s j)) →
      (∀ j, n ≤ j → j < M → ∀ t', (r.s j).thr i = some t' →
        ¬ StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
      StartSafeAt r i n F sp tb p wp t x0 num M)
    (hbound : StartBound r i n sp tb p wp t x0 num N) :
    ∃ k, n ≤ k ∧ EndOrStop r i sp tb p wp t x0 num k := by
  by_contra hno
  have hnone : ∀ k, n ≤ k → ¬ EndOrStop r i sp tb p wp t x0 num k := fun k hk h ↦ hno ⟨k, hk, h⟩
  -- no end and no stop: at every `M` from `n` the start runs
  have hrun : ∀ M, n ≤ M → (r.s M).buf i = [] → Enabled (arch lib Call Spawn) i (r.s M) := by
    intro M hM hb
    have hs := hsafe M (fun j hj _ ↦ not_not.1 fun h ↦ hnone j hj (.inr h))
      fun j hj _ t' ht' he ↦ hnone j hj (.inl ⟨t', ht', he⟩)
    rcases hs with ⟨⟨-, -, t', ht', -, hen⟩, -⟩ | ⟨n', hn', -, -, -, t', ht', -, he⟩
    · exact hen hb
    · exact absurd (.inl ⟨t', ht', he⟩) (hnone n' hn')
  obtain ⟨M, hM⟩ := steps_of_runs hfair hrun N
  obtain ⟨k, hk, -, he⟩ := hbound M hM
  exact hnone k hk he

end

end ProverAsm.Threads.Start
