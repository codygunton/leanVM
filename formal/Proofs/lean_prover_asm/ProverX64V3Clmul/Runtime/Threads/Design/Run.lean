/-!
# The threads of the prover's process: the run relation, with store buffers (DESIGN DRAFT)

Not trusted: no proof of a row of the plan may rest on this file yet. It states how a process of several threads steps, for any machine
whose one-thread step is given (`Arch`); `X64.lean` gives the x86-64 instance. The store buffers are IN the model:
everything is proved over it, and nothing rests on a reduction to sequential consistency.

- A state (`Sys`) is the memory, the threads, and each thread's store buffer: the entries of its steps, a group per
  step, oldest first. A
  thread has its own registers (`Thr.st`), its own thread pointer `tb` (the base of its block of thread-local
  storage) and its mode: running, asleep in a futex wait on a word, or woken from it.
- A thread reads memory through its buffer (`Sys.view`: memory with the entries applied in order, the newest last).
  Its step (`Arch.step`) runs on its view and gives the entries it wrote. A plain step appends them to the buffer as
  one group (`Step.exec`), but the entries that land at once (`Arch.now`: on x86 those on bytes that belong to the C
  library after its call) reach memory in the step; a draining step (`Arch.direct`: on x86 a locked instruction,
  `xchg` with memory, `mfence`, the futex `syscall`) is taken only on an EMPTY buffer and writes memory at once
  (`Step.execD`). `Arch.ready` can hold a step back (unused on x86).
- The library's private state (`Sys.lib`, one per process) is a component of the state of its own, not bytes: a
  step of the library reads and changes it, one step after another.
- `Flush`: an entry reaches memory. The oldest one does (`head`); so does any other entry `e` of a group `g` when
  every entry of every OLDER group lets it pass (`Arch.pass a e`: on x86 when one of them is a streaming store and
  neither is a fence marker). The entries of one group land in any order among themselves.
- The futex is the only blocking call (`Arch.wait`, `Arch.wake`), taken on an empty buffer. A wait compares and
  sleeps in one step. A sleeper can be off the futex's queue for a moment (Linux, `kernel/futex/waitwake.c`,
  `__futex_wait`: after a wake-up that was not a wake it leaves the queue, reads the word again, and sleeps again or
  returns). A wake does not have to reach a sleeper that is off the queue. A wake of count `n` (`FUTEX_WAKE`'s
  `val`) reaches every sleeper on the queue, or at least `n` of them, and at least one if one is on the queue (Linux,
  `futex_wake`: it wakes the queued waiters until `++ret >= nr_wake`, so `min(n, queued)` for `n ≥ 1`). A sleeper
  that the wake finds off the queue runs again at its wait, which reads the word again. A sleeper may wake at any
  time. `pthread_create` adds a thread (`Arch.spawn`), on an empty buffer, its
  own buffer empty.
- A run (`Run`) is infinite; when no thread can move and every buffer is empty it stands still, so a deadlock is a
  run too. `Run.Fair` is the model's two named assumptions: weak fairness of the threads' steps (the scheduler), and
  that each buffer's oldest entry reaches memory in finite time (the processor drains its store buffers).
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

/-- **A state of the process**: the memory, the threads by number (`none`: no such thread yet), and each thread's
store buffer: a group of entries per step, oldest first. -/
structure Sys (L M B G : Type) where
  mem : M
  thr : Nat → Option (Thr L)
  buf : Nat → List (List B)
  lib : G

/-- **What a machine gives the process**:

- `apply m e`: the entry `e` reaching the memory `m`; `pass a e`: `e` may reach memory before the older entry `a`
  of an older step;
- `step tb s P`: the step of a thread whose thread pointer is `tb`, from its state and the memory it sees, in
  Kraken's style (omnisemantics): it is defined and every successor, a state and the entries the step wrote in
  order, meets `P`;
- `ready l b`: the thread at `l` may step with the buffer `b`; `direct l`: its step drains the buffer (it is taken
  only on an empty one) and writes memory at once;
- `wait l = some (a, v)`: the thread is at a futex wait on the 32-bit word at `a`, while it holds `v`;
- `wake l = some (a, n)`: the thread is at a futex wake of `n` sleepers on the word at `a` (`1 ≤ n`; a wake of all of
  them is a large `n`: `i32::MAX`);
- `word m a`: the 32-bit word at `a`;
- `spawn tb s s' o`: a call of `pthread_create` returns at `s'`, having made the thread `o` (`none`: it failed);
- `now l g e`: the entry `e` of a step at `l` lands in memory in the step, never through the buffer, the library's
  state being `g` after it (on x86 an entry of a C library call on bytes that belong to the library in `g`);
- `gives g g' e`: a step that takes the library's state from `g` to `g'` takes a region from the library on which
  the entry `e` of ANOTHER thread's buffer must not lie. -/
structure Arch (L M B G : Type) where
  apply : M → B → M
  pass : B → B → Prop
  step : BitVec 64 → G → L × M → (G → L × List B → Prop) → Prop
  ready : L → List (List B) → Prop
  direct : L → Prop
  wait : L → Option (BitVec 64 × Nat)
  wake : L → Option (BitVec 64 × Nat)
  word : M → BitVec 64 → Nat
  spawn : BitVec 64 → G → L × M → G → L × M → Option (Thr L) → Prop
  now : L → G → B → Bool
  gives : G → G → B → Prop

variable {L M B G : Type}

/-- The entries of a step at `l`, the library's state `g` after it, that reach memory in the step (`now`). -/
def Arch.landed (A : Arch L M B G) (l : L) (g : G) (es : List B) : List B := es.filter (A.now l g)

/-- The entries of a step at `l`, the library's state `g` after it, that join its buffer. -/
def Arch.held (A : Arch L M B G) (l : L) (g : G) (es : List B) : List B := es.filter fun e ↦ !A.now l g e

/-- The memory `m` with the entries `es` applied in order. -/
def Arch.view (A : Arch L M B G) (m : M) (es : List B) : M := es.foldl A.apply m

/-- **Thread `i`'s view**: the memory as it reads it, through its buffer. -/
def Sys.view (A : Arch L M B G) (S : Sys L M B G) (i : Nat) : M := A.view S.mem (S.buf i).flatten

/-- **`s'` is a successor of `s`, the library's state going from `g` to `g'`**: the step is defined there, and `s'`
meets every guarantee that it gives. -/
def Moves (A : Arch L M B G) (tb : BitVec 64) (g : G) (s : L × M) (g' : G) (s' : L × List B) : Prop :=
  A.step tb g s (fun _ _ ↦ True) ∧ ∀ P, A.step tb g s P → P g' s'

/-- Thread `i` is `t`, the memory `m`, its buffer `b`, the library's state `g`; the other threads and buffers are as
they were. -/
def Sys.set (S : Sys L M B G) (i : Nat) (t : Thr L) (m : M) (b : List (List B)) (g : G) : Sys L M B G :=
  ⟨m, fun j ↦ if j = i then some t else S.thr j, fun j ↦ if j = i then b else S.buf j, g⟩

/-- Thread `j` sleeps on the word at `a`. -/
def Sys.Asleep (S : Sys L M B G) (a : BitVec 64) (j : Nat) : Prop :=
  ∃ t, S.thr j = some t ∧ t.mode = .asleep a

/-- **Thread `i` takes one step.** Only thread `i`, its buffer and the memory change.

- `exec`: a running thread steps on its view and the library's state, ready, not draining, at no futex call; its
  entries join its buffer, but those that land at once (`now`), which reach memory; a region that the step takes
  from the library (`gives`) has no entry of another thread's buffer on it;
- `execD`: a running thread at a draining step, its buffer empty, steps on memory and writes it at once; at a futex
  wait whose word does not hold the value it returns at once;
- `sleep`: at a futex wait whose word holds the value, the thread sleeps: the comparison and the sleep are one step;
- `wake`: at a futex wake of count `n` the thread steps. It wakes the threads `W`, which sleep on the word. The
  sleepers `R`, not in `W`, are those it finds off the queue: each runs again at its wait, whose next step reads the
  word again (`sleep` if it still holds the value, `execD`'s return if not). `W` holds every sleeper on the word not
  in `R`, or at least `n` distinct threads, and at least one; if no sleeper is outside `R`, `W` may be empty. So a
  wake can reach nobody, when it finds every sleeper off the queue;
- `spurious`: a sleeper wakes, for no reason; `resume`: a woken thread returns from its wait;
- `spawn`: `pthread_create` makes the thread `o` with the free number `j`, its buffer empty. -/
inductive Step (A : Arch L M B G) (i : Nat) : Sys L M B G → Sys L M B G → Prop
  | exec {S t g l es} : S.thr i = some t → t.mode = .run → A.wake t.st = none → A.wait t.st = none →
      A.ready t.st (S.buf i) → ¬ A.direct t.st → Moves A t.tb S.lib (t.st, S.view A i) g (l, es) →
      (∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ A.gives S.lib g e) →
      Step A i S (S.set i { t with st := l } (A.view S.mem (A.landed t.st g es))
        (if (A.held t.st g es).isEmpty then S.buf i else S.buf i ++ [A.held t.st g es]) g)
  | execD {S t g l es m} : S.thr i = some t → t.mode = .run → A.wake t.st = none →
      (∀ a v, A.wait t.st = some (a, v) → A.word S.mem a ≠ v) → S.buf i = [] → A.direct t.st →
      Moves A t.tb S.lib (t.st, S.mem) g (l, es) → A.view S.mem es = m →
      Step A i S (S.set i { t with st := l } m [] g)
  | sleep {S t a v} : S.thr i = some t → t.mode = .run → S.buf i = [] → A.wait t.st = some (a, v) →
      A.word S.mem a = v → Step A i S (S.set i { t with mode := .asleep a } S.mem [] S.lib)
  | wake {S t a n g l es m} (W R : Nat → Prop) [DecidablePred W] [DecidablePred R] : S.thr i = some t →
      t.mode = .run → S.buf i = [] →
      A.wake t.st = some (a, n) → Moves A t.tb S.lib (t.st, S.mem) g (l, es) → A.view S.mem es = m →
      (∀ j, W j → S.Asleep a j) → (∀ j, R j → S.Asleep a j ∧ ¬ W j) →
      ((∀ j, S.Asleep a j → ¬ R j → W j) ∨ ∃ ws : List Nat, ws.Nodup ∧ 0 < ws.length ∧ n ≤ ws.length ∧ ∀ j ∈ ws, W j) →
      Step A i S ⟨m, fun j ↦ if j = i then some { t with st := l } else
        if W j then (S.thr j).map ({ · with mode := .woken }) else
        if R j then (S.thr j).map ({ · with mode := .run }) else S.thr j, S.buf, g⟩
  | spurious {S t a} : S.thr i = some t → t.mode = .asleep a →
      Step A i S (S.set i { t with mode := .woken } S.mem (S.buf i) S.lib)
  | resume {S t g l es m} : S.thr i = some t → t.mode = .woken → S.buf i = [] →
      Moves A t.tb S.lib (t.st, S.mem) g (l, es) →
      A.view S.mem es = m → Step A i S (S.set i { t with st := l, mode := .run } m [] g)
  | spawn {S t g l m o} (j : Nat) : S.thr i = some t → t.mode = .run → S.buf i = [] → S.thr j = none →
      A.spawn t.tb S.lib (t.st, S.mem) g (l, m) o →
      Step A i S ⟨m, fun k ↦ if k = i then some { t with st := l } else if k = j then o else S.thr k,
        fun k ↦ if k = j then [] else S.buf k, g⟩

/-- **A wake reaches a thread when a sleeper is outside `R`** (`Step.wake`'s count form, the count at least one). -/
theorem wake_one {S : Sys L M B G} {a : BitVec 64} {n : Nat} {W R : Nat → Prop}
    (h : (∀ j, S.Asleep a j → ¬ R j → W j) ∨ ∃ ws : List Nat, ws.Nodup ∧ 0 < ws.length ∧ n ≤ ws.length ∧ ∀ j ∈ ws, W j) :
    (∃ j, S.Asleep a j ∧ ¬ R j) → ∃ j, W j := fun ⟨j, hj, hr⟩ ↦
  h.elim (fun h ↦ ⟨j, h j hj hr⟩) fun ⟨_, _, hpos, _, hws⟩ ↦
    ⟨_, hws _ (List.head_mem (List.ne_nil_of_length_pos hpos))⟩

/-- At least `n` distinct numbers, all below `n`, are all of them. -/
theorem mem_of_nodup_lt {ws : List Nat} {n j : Nat} (hnd : ws.Nodup) (hlt : ∀ x ∈ ws, x < n)
    (hlen : n ≤ ws.length) (hj : j < n) : j ∈ ws := Classical.byContradiction fun hj' ↦ by
  have hs : ws ⊆ (List.range n).erase j := fun x hx ↦
    (List.mem_erase_of_ne (fun h ↦ by subst h; exact hj' hx)).mpr (List.mem_range.mpr (hlt x hx))
  have := hnd.length_le_of_subset hs
  rw [List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range] at this
  omega

/-- **Thread `i`'s oldest entry reaches memory** (an empty oldest group goes). -/
def Sys.pop (A : Arch L M B G) (S : Sys L M B G) (i : Nat) : Sys L M B G :=
  match S.buf i with
  | [] => S
  | [] :: rest => ⟨S.mem, S.thr, fun j ↦ if j = i then rest else S.buf j, S.lib⟩
  | [e] :: rest => ⟨A.apply S.mem e, S.thr, fun j ↦ if j = i then rest else S.buf j, S.lib⟩
  | (e :: g) :: rest => ⟨A.apply S.mem e, S.thr, fun j ↦ if j = i then g :: rest else S.buf j, S.lib⟩

/-- **An entry of thread `i`'s buffer reaches memory**: the oldest (`head`), or the entry `j` of the group `k` when
every entry of every older group lets it pass (`pass`); the entries of one group pass each other. -/
inductive Flush (A : Arch L M B G) (i : Nat) : Sys L M B G → Sys L M B G → Prop
  | head {S} : S.buf i ≠ [] → Flush A i S (S.pop A i)
  | pass {S g e} (k j : Nat) : (S.buf i)[k]? = some g → g[j]? = some e →
      (∀ k' < k, ∀ g', (S.buf i)[k']? = some g' → ∀ a ∈ g', A.pass a e) →
      Flush A i S ⟨A.apply S.mem e, S.thr, fun j' ↦ if j' = i then (S.buf i).set k (g.eraseIdx j) else S.buf j',
        S.lib⟩

/-- **`S'` is reachable from `S`**, by steps and flushes of any threads. -/
inductive Reach (A : Arch L M B G) : Sys L M B G → Sys L M B G → Prop
  | refl (S : Sys L M B G) : Reach A S S
  | tail {S S' S'' : Sys L M B G} (i : Nat) : Reach A S S' → Step A i S' S'' → Reach A S S''
  | flush {S S' S'' : Sys L M B G} (i : Nat) : Reach A S S' → Flush A i S' S'' → Reach A S S''

/-- **Thread `i` can step**, and is not asleep: a sleeper's only move is a wake-up for no reason, which no fairness
promises. -/
def Enabled (A : Arch L M B G) (i : Nat) (S : Sys L M B G) : Prop :=
  ∃ t, S.thr i = some t ∧ (∀ a, t.mode ≠ .asleep a) ∧ ∃ S', Step A i S S'

/-- **A run**: at each moment the thread `who n` steps or flushes, or no thread can step, every buffer is empty and
the state stays. -/
structure Run (A : Arch L M B G) where
  s : Nat → Sys L M B G
  who : Nat → Nat
  next : ∀ n, Step A (who n) (s n) (s (n + 1)) ∨ Flush A (who n) (s n) (s (n + 1)) ∨
    (∀ i, ¬ Enabled A i (s n)) ∧ (∀ i, (s n).buf i = []) ∧ s (n + 1) = s n

/-- **A fair run**, the model's two named assumptions:

- `threads` (weak fairness, the kernel's scheduler): from each moment on, each thread steps again or is, at some
  moment, unable to step;
- `drains` (the processor drains its store buffers): from each moment at which a thread's buffer is not empty, its
  oldest entry reaches memory (or its empty oldest group goes) at some later moment. So each entry does, in finite
  time. -/
structure Run.Fair {A : Arch L M B G} (r : Run A) : Prop where
  threads : ∀ i n, ∃ k, n ≤ k ∧ ((r.who k = i ∧ Step A i (r.s k) (r.s (k + 1))) ∨ ¬ Enabled A i (r.s k))
  drains : ∀ i n, (r.s n).buf i ≠ [] → ∃ k, n ≤ k ∧ (r.s k).buf i ≠ [] ∧ r.s (k + 1) = (r.s k).pop A i

/-- **No thread of `S` stands at a stop entry** (a place of `Stp`). -/
def NoStop (Stp : L → Prop) (S : Sys L M B G) : Prop := ∀ i t, S.thr i = some t → ¬ Stp t.st

/-- **`S'` is reachable from `S` before the first stop entry**: by steps and flushes of any threads from states in
which no thread stands at a place of `Stp`. `S'` itself may be the first state in which one does. -/
inductive ReachPre (A : Arch L M B G) (Stp : L → Prop) : Sys L M B G → Sys L M B G → Prop
  | refl (S : Sys L M B G) : ReachPre A Stp S S
  | tail {S S' S'' : Sys L M B G} (i : Nat) : ReachPre A Stp S S' → NoStop Stp S' → Step A i S' S'' →
      ReachPre A Stp S S''
  | flush {S S' S'' : Sys L M B G} (i : Nat) : ReachPre A Stp S S' → NoStop Stp S' → Flush A i S' S'' →
      ReachPre A Stp S S''

/-- **What a theorem about the pool proves**, from the state `S0` (thread 0 is the dispatcher), with the stop
entries in two named sets, `Abort` (those that end the process) and `Panic` (the others):

- safety: in each state reachable before the first stop entry of any thread (`ReachPre`), each running thread whose
  buffer is empty can step, or stands at a stop entry. A thread with entries left is not asked to step: its buffer
  drains first. After a thread stands at a stop entry nothing is said of any thread: for an abort the process ends
  there, for a panic it does not (the pool catches a claim's panic and the other threads run on), and that no claim
  panics is each job's own obligation;
- the end: in each fair run thread 0 reaches `Out` for the FIRST time at some `n`, and `Q` holds there, or a thread
  ends the process at `n` (at a place of `Abort`; a panic is no such end); up to `n` thread 0 is never at a place of
  `Avoid` (P.08's cuts of the prover's own code);
- after the end: `Keep r n k` holds at EVERY moment `k` from `n` on, up to the first state in `Open` (the next
  opening) and up to the first state in which a thread stands at a stop entry (`Abort` or `Panic`, the safety
  clause's set; that state included, as in `ReachPre`): after a stop nothing is said of any thread, thread 0
  included. `Keep` takes the run and the end `n`, not only the state: what it protects may depend on what a thread
  did since the end (the blocks thread 0 allocated or freed). -/
def Ends (A : Arch L M B G) (Abort Panic : L → Prop) (S0 : Sys L M B G) (Out : L → Prop)
    (Q Open : Sys L M B G → Prop) (Keep : Run A → Nat → Nat → Prop) (Avoid : L → Prop) : Prop :=
  (∀ S, ReachPre A (fun l ↦ Abort l ∨ Panic l) S0 S → ∀ i t, S.thr i = some t → t.mode = .run → S.buf i = [] →
    (∃ S', Step A i S S') ∨ Abort t.st ∨ Panic t.st) ∧
  ∀ r : Run A, r.s 0 = S0 → r.Fair → ∃ n,
    (∀ k < n, ∀ t, (r.s k).thr 0 = some t → ¬ Out t.st) ∧ (∀ k ≤ n, ∀ t, (r.s k).thr 0 = some t → ¬ Avoid t.st) ∧
    (((∃ t, (r.s n).thr 0 = some t ∧ Out t.st) ∧ Q (r.s n) ∧
        ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → ¬ Open (r.s j)) →
          (∀ j, n ≤ j → j < k → NoStop (fun l ↦ Abort l ∨ Panic l) (r.s j)) → Keep r n k) ∨
      ∃ i t, (r.s n).thr i = some t ∧ Abort t.st)

end ProverAsm.Threads
