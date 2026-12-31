/-!
# The threads of the prover's process: the run relation (DESIGN DRAFT)

Not trusted, not used: no proof rests on this file until the coordinator and Cody have read
`docs/ai/prover-fv/drafts/live/THREADS.md`. It states, as briefly as possible, how a process of several threads
steps, for any machine whose one-thread step is given (`Arch`); `X64.lean` gives the x86-64 instance.

- A state (`Sys`) is ONE shared memory and the threads, each with its own registers (`Thr.st`), its own thread
  pointer `tb` (the base of its block of thread-local storage) and its mode: running, asleep in a futex wait on
  a word, or woken from it.
- One thread does one step at a time (`Step`), by its machine's step at its own `tb` (`Arch.step`): an
  instruction, or a call of the C library taken as one step of its contract. The interleaving is free:
  sequential consistency. Why that is enough on x86-64 is the page's point 2.
- The futex is the only blocking call (`Arch.wait`, `Arch.wake`). A wait compares and sleeps in one step; a
  wake of a word on which a thread sleeps wakes at least one of them; a sleeper may wake at any time.
- `pthread_create` adds a thread (`Arch.spawn`); its start routine then runs by `Step` like any other code.
- A run (`Run`) is infinite; when no thread can move it stands still, so a deadlock is a run too. A fair run
  (`Run.Fair`) gives each thread that can move for ever a step again and again (weak fairness).
-/

namespace ProverAsm.Threads

/-- How a thread is: running, asleep in a futex wait on the word at `a`, or woken from that wait. -/
inductive Mode where
  | run
  | asleep (a : BitVec 64)
  | woken
  deriving DecidableEq

/-- A thread: its own state `st` (on x86-64 Kraken's registers, flags and program counter), its thread pointer
`tb`, and its mode. -/
structure Thr (L : Type) where
  st : L
  tb : BitVec 64
  mode : Mode

/-- **A state of the process**: one shared memory, and the threads by number (`none`: no such thread yet). -/
structure Sys (L M : Type) where
  mem : M
  thr : Nat → Option (Thr L)

/-- **What a machine gives the process**:

- `step tb s P`: the step of a thread whose thread pointer is `tb`, from its state and the memory `s`, in
  Kraken's style (omnisemantics): it is defined and every successor meets `P`;
- `wait l = some (a, v)`: the thread is at a futex wait on the 32-bit word at `a`, while it holds `v`;
- `wake l = some a`: the thread is at a futex wake of at least one sleeper on the word at `a`;
- `word m a`: the 32-bit word at `a`;
- `spawn tb s s' o`: a call of `pthread_create` returns at `s'`, having made the thread `o` (`none`: it failed). -/
structure Arch (L M : Type) where
  step : BitVec 64 → L × M → (L × M → Prop) → Prop
  wait : L → Option (BitVec 64 × Nat)
  wake : L → Option (BitVec 64)
  word : M → BitVec 64 → Nat
  spawn : BitVec 64 → L × M → L × M → Option (Thr L) → Prop

variable {L M : Type}

/-- **`s'` is a successor of `s`**: the step is defined there, and `s'` meets every guarantee that it gives. -/
def Moves (A : Arch L M) (tb : BitVec 64) (s s' : L × M) : Prop :=
  A.step tb s (fun _ ↦ True) ∧ ∀ P, A.step tb s P → P s'

/-- Thread `i` is `t`, the memory `m`; the other threads are as they were. -/
def Sys.set (S : Sys L M) (i : Nat) (t : Thr L) (m : M) : Sys L M :=
  ⟨m, fun j ↦ if j = i then some t else S.thr j⟩

/-- Thread `j` sleeps on the word at `a`. -/
def Sys.Asleep (S : Sys L M) (a : BitVec 64) (j : Nat) : Prop :=
  ∃ t, S.thr j = some t ∧ t.mode = .asleep a

/-- **Thread `i` takes one step.** Only thread `i` and the memory change.

- `exec`: a running thread steps (an instruction, or a call as one step), unless it is at a futex wake, or at a
  futex wait whose word holds the value (a wait on another value returns at once);
- `sleep`: at a futex wait whose word holds the value, the thread sleeps: the comparison and the sleep are one step;
- `wake`: at a futex wake the thread steps, and wakes the threads `W`, which sleep on the word: at least one, if
  one does;
- `spurious`: a sleeper wakes, for no reason;
- `resume`: a woken thread returns from its wait;
- `spawn`: `pthread_create` makes the thread `o` with the free number `j`. -/
inductive Step (A : Arch L M) (i : Nat) : Sys L M → Sys L M → Prop
  | exec {S t l m} : S.thr i = some t → t.mode = .run → A.wake t.st = none →
      (∀ a v, A.wait t.st = some (a, v) → A.word S.mem a ≠ v) →
      Moves A t.tb (t.st, S.mem) (l, m) → Step A i S (S.set i { t with st := l } m)
  | sleep {S t a v} : S.thr i = some t → t.mode = .run → A.wait t.st = some (a, v) → A.word S.mem a = v →
      Step A i S (S.set i { t with mode := .asleep a } S.mem)
  | wake {S t a l m} (W : Nat → Prop) [DecidablePred W] : S.thr i = some t → t.mode = .run →
      A.wake t.st = some a → Moves A t.tb (t.st, S.mem) (l, m) → (∀ j, W j → S.Asleep a j) →
      ((∃ j, S.Asleep a j) → ∃ j, W j) →
      Step A i S ⟨m, fun j ↦ if j = i then some { t with st := l } else
        if W j then (S.thr j).map ({ · with mode := .woken }) else S.thr j⟩
  | spurious {S t a} : S.thr i = some t → t.mode = .asleep a →
      Step A i S (S.set i { t with mode := .woken } S.mem)
  | resume {S t l m} : S.thr i = some t → t.mode = .woken → Moves A t.tb (t.st, S.mem) (l, m) →
      Step A i S (S.set i { t with st := l, mode := .run } m)
  | spawn {S t l m o} (j : Nat) : S.thr i = some t → t.mode = .run → S.thr j = none →
      A.spawn t.tb (t.st, S.mem) (l, m) o →
      Step A i S ⟨m, fun k ↦ if k = i then some { t with st := l } else if k = j then o else S.thr k⟩

/-- **`S'` is reachable from `S`**, by steps of any threads. -/
inductive Reach (A : Arch L M) : Sys L M → Sys L M → Prop
  | refl (S : Sys L M) : Reach A S S
  | tail {S S' S'' : Sys L M} (i : Nat) : Reach A S S' → Step A i S' S'' → Reach A S S''

/-- **Thread `i` can move**, and is not asleep: a sleeper's only move is a wake-up for no reason, which no
fairness promises. -/
def Enabled (A : Arch L M) (i : Nat) (S : Sys L M) : Prop :=
  ∃ t, S.thr i = some t ∧ (∀ a, t.mode ≠ .asleep a) ∧ ∃ S', Step A i S S'

/-- **A run**: at each moment the thread `who n` steps, or no thread can move and the state stays. -/
structure Run (A : Arch L M) where
  s : Nat → Sys L M
  who : Nat → Nat
  next : ∀ n, Step A (who n) (s n) (s (n + 1)) ∨ (∀ i, ¬ Enabled A i (s n)) ∧ s (n + 1) = s n

/-- **A fair run** (weak fairness): from each moment on, each thread steps again or is, at some moment, unable to
move. The scheduler of the kernel is trusted to give this. -/
def Run.Fair {A : Arch L M} (r : Run A) : Prop :=
  ∀ i n, ∃ k, n ≤ k ∧ ((r.who k = i ∧ Step A i (r.s k) (r.s (k + 1))) ∨ ¬ Enabled A i (r.s k))

/-- **What a theorem about the pool proves**, from the state `S0` (thread 0 is the dispatcher):

- safety: in each reachable state each running thread can step, or has ended the process: thread 0 at `Stop0`
  (where its run fails), any thread at `Stop` (what ends the process; a caught panic is no such end);
- the end: in each fair run thread 0 reaches `Out` for the FIRST time at some `n`, and `Q` holds there, or a thread
  ends the process at `n`; up to `n` thread 0 is never at a place of `Avoid` (P.08's cuts of the prover's own code);
- after the end: `Keep` holds in EVERY state from `n` on, up to the first one in `Open` (the next opening). -/
def Ends (A : Arch L M) (Stop0 Stop : L → Prop) (S0 : Sys L M) (Out : L → Prop) (Q Keep Open : Sys L M → Prop)
    (Avoid : L → Prop) : Prop :=
  (∀ S, Reach A S0 S → ∀ i t, S.thr i = some t → t.mode = .run →
    (∃ S', Step A i S S') ∨ (i = 0 ∧ Stop0 t.st) ∨ Stop t.st) ∧
  ∀ r : Run A, r.s 0 = S0 → r.Fair → ∃ n,
    (∀ k < n, ∀ t, (r.s k).thr 0 = some t → ¬ Out t.st) ∧ (∀ k ≤ n, ∀ t, (r.s k).thr 0 = some t → ¬ Avoid t.st) ∧
    (((∃ t, (r.s n).thr 0 = some t ∧ Out t.st) ∧ Q (r.s n) ∧
        ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → ¬ Open (r.s j)) → Keep (r.s k)) ∨
      ∃ i t, (r.s n).thr i = some t ∧ ((i = 0 ∧ Stop0 t.st) ∨ Stop t.st))

end ProverAsm.Threads
