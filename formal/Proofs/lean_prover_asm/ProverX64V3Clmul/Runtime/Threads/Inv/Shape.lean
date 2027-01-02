import ProverX64V3Clmul.Runtime.Threads.Inv.Top

/-!
# The shape: WINDOW, BETWEEN, RUN, and `DrainEnds` with Atomic and LibOff cut at the first stop (the invariant route)

The plan owner's shape (three statements, stated here and not proved):

- `Disc r L n k`: thread 0's **named discipline** from `n` to `k`: it writes none of the pool's words and none of the
  idle pool's bytes or the statics its threads write (`Quiet r 0 (IdleW L)`), and each of its steps is atomic and off
  the library's text and bytes (`AtomicAt`, `LibOffAt`).
- `Window`: the invariant's theorem, one site: for a site meeting `SitePrem`, in every run from its `S0`: up to
  thread 0's first arrival at `out` (or the first stop) safety, `AtomicAt` and `LibOffAt` for all threads, by the
  invariant (`Gen.inv_reachPre`); at that arrival `DrainEnds`' end clause's facts and the pool's legal state
  (`Gen.inv_poolOk`); ON from it while thread 0 keeps `Disc`, up to the next opening or the first stop: for the
  OTHER threads safety (`Gen.pool_safe`), `AtomicAt` and `LibOffAt`, `KeepMine` (its buffer clause by
  `Gen.pool_keep` and `x64Own_mine`), and the pool legal (`Gen.pool_run`), handed to the next site by
  `Gen.legal_next`; thread 0's own facts after `out` are `Disc`'s (BETWEEN); in a fair run, thread 0 reaches `out` or
  the process ends.
- `BetweenStep`: thread 0's stretch from `out` keeps `Disc`, ONE MOMENT AT A TIME: up to `k + 1` from the others'
  `KeepMine` up to `k`, so that no circle arises with `Window`'s `KeepMine`, which asks `Disc` up to `k`. Its premise
  per stretch is `RunsMine` (`BetweenRun.lean`), the obligation of the stretch's sequential confined proof.
- `RunThm`: induction over the openings of the run: every site of the program meets `SiteStatic`, every stretch from
  a site's `out` meets `RunsMine` to the next site's opening or to the return to the caller, and the caller keeps
  `Disc` after the return (`CallerDisc`: the caller's code after `Prove`'s return is not ours: DrainEnds' clauses of
  the whole run ask it of the caller, a premise on the caller, not provable here); then in every run from a site's
  `S0`, `AtomicTo` and `LibOffTo` (up to the first stop) hold.

`AtomicTo`, `LibOffTo` and `DrainEndsCut` are the drafted trusted change (the plan owner's T1): `Atomic` and `LibOff`
asked at every moment up to and including the first state with a thread at a stop, and not after. Beside them,
`old_fails_after_stop` and `cut_refuses_before_stop`: the old clause is broken by a fault at any moment after a stop,
the new one by a fault at a moment before the first stop, and only by those.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (Quiet QuietAt At Keeps IS)

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-! ## The cut at the first stop (drafted trusted change) -/

/-- No thread stands at a stop (an end of the process or a panic) at any moment before `k`. -/
def NoStopTo (r : Run (arch lib Call Spawn)) (k : Nat) : Prop :=
  ∀ j < k, NoStop (fun l ↦ EndStop lib l ∨ PanicStop lib l) (r.s j)

/-- **`Atomic` up to the first stop**: `Atomic`'s clause at every move `k` of every thread such that no thread stood
at a stop up to and including the move's own state `r.s k`. The first state with a thread at a stop is reached by
the move before it, which is covered. After a stop the process is dying and the model runs on (a fatal end's new
library state may own a live block, so even the move out of that state may read one); both clauses are per step and
backward-looking, so cutting them there loses no step before it. A panic stop is excluded by the jobs' no-panic
obligation, so it is no way out of the clause. -/
def AtomicTo (r : Run (arch lib Call Spawn)) : Prop :=
  ∀ i k, NoStopTo lib Call Spawn r (k + 1) → AtomicAt lib Call Spawn r i k

/-- **`LibOff` up to the first stop**, as `AtomicTo`. -/
def LibOffTo (r : Run (arch lib Call Spawn)) : Prop :=
  ∀ i k, NoStopTo lib Call Spawn r (k + 1) → LibOffAt lib Call Spawn r i k

/-- **`DrainEnds` with `Atomic` and `LibOff` cut at the first stop** (the drafted text of the trusted change,
`Design/X64.lean`): word for word `DrainEnds` but for its first clause. -/
def DrainEndsCut (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64)
    (I : MachineState → Prop) (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64) : Prop :=
  ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
  SpawnOk Call Spawn rt L →
  (∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → AtomicTo lib Call Spawn r ∧ LibOffTo lib Call Spawn r) ∧
    Ends (arch lib Call Spawn) (EndStop lib) (PanicStop lib) S0 (fun l ↦ l.pc = out)
      (fun S ↦ ∃ t, S.thr 0 = some t ∧ I (view t.st (S.view (arch lib Call Spawn) 0)) ∧
        (∃ j < entryClosed, Waited L.p j (S.view (arch lib Call Spawn) 0)) ∧ Post (S.view (arch lib Call Spawn) 0))
      (Opens L) (KeepMine lib Call Spawn L H) (fun l ↦ l.pc ∈ A)

variable {lib Call Spawn} in
/-- **The old clause is broken by a fault at or after a stop**: a run whose atomicity fails at a move `k` out of a
state at or after one with a thread at a stop is no run of the old `Atomic`, though the cut clause says nothing of
it. -/
theorem old_fails_after_stop {r : Run (arch lib Call Spawn)} {i k s : Nat} (hs : s ≤ k)
    (hstop : ¬ NoStop (fun l ↦ EndStop lib l ∨ PanicStop lib l) (r.s s)) (hf : ¬ AtomicAt lib Call Spawn r i k) :
    ¬ Atomic lib Call Spawn r ∧ (∀ i', NoStopTo lib Call Spawn r (k + 1) → AtomicAt lib Call Spawn r i' k) :=
  ⟨fun h ↦ hf fun t h1 ↦ h i k t h1, fun _ hn ↦ absurd (hn s (Nat.lt_succ_of_le hs)) hstop⟩

variable {lib Call Spawn} in
/-- **The cut clause still refuses a fault before the first stop.** -/
theorem cut_refuses_before_stop {r : Run (arch lib Call Spawn)} {i k : Nat} (hn : NoStopTo lib Call Spawn r (k + 1))
    (hf : ¬ AtomicAt lib Call Spawn r i k) : ¬ AtomicTo lib Call Spawn r :=
  fun h ↦ hf (h i k hn)

/-! ## Thread 0's discipline -/

/-- **Thread 0's step at `j` hands the library no byte of `IdleW L`**: a byte of it that the library does not own
before the step it does not own after (no `free` or `realloc` of the pool's blocks, no call that takes one over). -/
def OwnKeptAt (r : Run (arch lib Call Spawn)) (L : PoolLayout) (j : Nat) : Prop :=
  ∀ q, IdleW L q → ¬ Call.own (r.s j).lib q → ¬ Call.own (r.s (j + 1)).lib q

omit [Host] in
/-- **What idle or starting workers write (W1)**: the workers' entries of the array from the first worker's on, and of
each worker (`0 < i`) its thread record, its thread-locals (`WORKER_ID` and the start's among them), its `errno` word
and its stack; and the statics a start writes (`L.statics`). Of the pool's block only the array's entries are here:
the generation and `Pool::entry` (W2, read-only for idle workers, so fixed while the pool is idle) are not, nor are
thread 0's own fields of the block (from 536 to 560). -/
def WorkerW (L : PoolLayout) (q : BitVec 64) : Prop :=
  InRange (L.wp + BitVec.ofNat 64 workerBytes) (workerBytes * (L.T - 1)) q ∨ L.statics q ∨
    ∃ i, 0 < i ∧ i < L.T ∧ (InRange (L.record i) threadBytes q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
      InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (L.stack i).1 (L.stack i).2 q)

/-- **Thread 0's step at `j` reads no byte of W1 and none of the library's** (`Reads`: its instruction's read spans,
or its library call's footprint), so no worker's library call that writes its own bytes is seen half done by it. It
MAY read the generation and `Pool::entry` (W2: no idle worker writes them) and its own fields of the pool's block. -/
def ReadsOffAt (r : Run (arch lib Call Spawn)) (L : PoolLayout) (j : Nat) : Prop :=
  ∀ t, (r.s j).thr 0 = some t → ∀ q,
    Reads lib Call t.tb (r.s j).lib t.st ((r.s j).view (arch lib Call Spawn) 0) q →
      ¬ WorkerW L q ∧ ¬ Call.own (r.s j).lib q

/-- **Thread 0's step at `j` keeps the array's pointer and length** (`p + poolWorkers`, 16 bytes), which idle workers
read on their park path (W 69-98, `Inv/LOADS.md`): on its view, the library owning none of them after, and it adds no
entry naming one to its buffer. A NAMED hypothesis on BETWEEN's ledger: `IdleBytes` leaves these bytes out until the
seam's trusted group adds them (they are written once, in the pool's setup). -/
def ArrKeptAt (r : Run (arch lib Call Spawn)) (L : PoolLayout) (j : Nat) : Prop :=
  QuietAt r 0 (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) j ∧
    ∀ q, InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 q → ¬ Call.own (r.s (j + 1)).lib q

/-- **Thread 0's named discipline from `n` to `k`**: it writes no byte of `IdleW L` (the pool's words, the idle
pool's bytes, the statics its threads write), each of its moves is atomic and off the library, its buffer stays
fenced (`BufFenced`: its own `sfence`s, and the library's fenced calls by `MemCalls`' `fenced` clause and
`OthersFenced`), so the next opening's handover holds; and each of its steps hands the library no byte of `IdleW L`
(`OwnKeptAt`, F'), and reads no byte that idle or starting workers write and none of the library's (`ReadsOffAt`,
R': `WorkerW`, W1), while it may read the generation and `Pool::entry` (W2) and its own fields of the pool's block;
and keeps the array's pointer and length (`ArrKeptAt`, a named hypothesis).
BETWEEN discharges the last two from `StepMine`: a stretch step reads nothing outside `Mine` (widened by W2) but
through a library call's contract, and its calls' footprints and frees are off `IdleW L`.
WINDOW's `after` uses them: the first keeps the pool's words and the workers' bytes off the library, the second
keeps a worker's library call atomic while thread 0 runs. -/
def Disc (r : Run (arch lib Call Spawn)) (L : PoolLayout) (n k : Nat) : Prop :=
  Quiet r 0 (IdleW L) n k ∧ (∀ j, n ≤ j → j < k → AtomicAt lib Call Spawn r 0 j ∧ LibOffAt lib Call Spawn r 0 j) ∧
    (∀ j, n ≤ j → j ≤ k → BufFenced ((r.s j).buf 0)) ∧
    ∀ j, n ≤ j → j < k → IS r 0 j →
      OwnKeptAt lib Call Spawn r L j ∧ ReadsOffAt lib Call Spawn r L j ∧ ArrKeptAt lib Call Spawn r L j

/-! ## WINDOW: the invariant's theorem, one site -/

/-- **What one window gives** in a run `r` from the site's `S0`:

- `safe`: each state reached before the first stop and before thread 0's first arrival at `out`: a running thread
  with an empty buffer steps or stands at a stop (or at `out`); after `out` thread 0's safety is RUN's, over all sites
  with BETWEEN, and the others' is `after`'s;
- `upto`: each move before thread 0's first arrival at `out` and before the first stop is atomic and off the library,
  for every thread;
- `atOut`, `avoid`: at the first arrival at `out` before a stop, thread 0 is in `I`, the wait over, `Post` of its
  view; up to then thread 0 is at no place of `A`;
- `idle`: at each moment before thread 0's first arrival at `out`, the claims' start among them, the idle facts
  (`IdleAt`) of thread 0's view, which the dispatch's claims are given;
- `after`: from the first arrival `n` at `out` on, at each `k` up to the next opening and before the first stop,
  WHILE thread 0 kept `Disc` from `n` to `k`: for every OTHER thread the move at `k` is atomic and off the library,
  and a worker running with an empty buffer (idle, parking or still starting) steps or stands at a stop (`Ends`'
  safety for the others; BETWEEN speaks of thread 0 alone); the others keep off thread 0's bytes (`KeepMine`); the
  pool is in its legal state (`Gen.PoolOk` of the site's `cls` and `site`: each worker free, its buffer on its own
  bytes and off the tracked ones, the entry word closed), which `Gen.legal_next` hands to the next site's
  `SitePrem.legal0`, with the idle facts (`IdleAt`), which it hands on with it. Thread 0's own facts after `out` are
  `Disc`'s; that the library owns none of thread 0's held
  bytes (what `BetweenStep` asks) is not here: it rests on thread 0's own library calls after `out`, BETWEEN's
  ground, and RUN discharges it from the stretch's `RunsMine` (its `heldStep`). The hand-over is at the next site's
  `o₂`, the state BEFORE its opening's first plain stores (counter, `exited`, then the entry word): `Disc` forbids
  those stores, so the previous window's `after` ends there and the next site's `Window`, whose `S0` is that state,
  covers the opening's stores with its own `KeepMine` (workers idle until the entry word lands; the plan owner's U2,
  second option);
- `live`: in a fair run thread 0 reaches `out` or a thread ends the process (`Gen.live_out`, from `X64Inst.dec` and
  `X64Inst.sleep`, progress at the invariant's states, and `Run.Fair`);
- `passNoExit` (`ThreadsPassNoExit`): before thread 0's first arrival at `out`, no thread stands at an address of
  `B`, the addresses `Window` assumes off the placed code the run steps in (`PassOff`: the workers' loop, the site's
  code with thread 0's dispatch, `drain`, the claims' code, the library). So the run from the opening to `out` steps
  only in that code. Lane B's `SetupsPass.drain` takes it through the seam's bridge theorem (S3): the masked host
  masks every thread's steps. -/
structure WinConcl (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64)
    (I : MachineState → Prop) (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64)
    (d : SiteData (G := G)) (B : Int64 → Prop) (r : Run (arch lib Call Spawn)) : Prop where
  safe : ∀ S, ReachPre (arch lib Call Spawn) (fun l ↦ EndStop lib l ∨ PanicStop lib l ∨ l.pc = out) S0 S →
    ∀ i t, S.thr i = some t → t.mode = .run → S.buf i = [] →
      (∃ S', Step (arch lib Call Spawn) i S S') ∨ EndStop lib t.st ∨ PanicStop lib t.st ∨ t.st.pc = out
  upto : ∀ i j, NotOut lib Call Spawn r out 0 (j + 1) → NoStopTo lib Call Spawn r (j + 1) →
    AtomicAt lib Call Spawn r i j ∧ LibOffAt lib Call Spawn r i j
  atOut : ∀ n t, NotOut lib Call Spawn r out 0 n → NoStopTo lib Call Spawn r n → (r.s n).thr 0 = some t →
    t.st.pc = out →
    I (view t.st ((r.s n).view (arch lib Call Spawn) 0)) ∧
      (∃ j < entryClosed, Waited L.p j ((r.s n).view (arch lib Call Spawn) 0)) ∧
      Post ((r.s n).view (arch lib Call Spawn) 0)
  avoid : ∀ k t, NotOut lib Call Spawn r out 0 k → (r.s k).thr 0 = some t → t.st.pc ∉ A
  idle : ∀ k, NotOut lib Call Spawn r out 0 k →
    IdleAt L d.σ d.tbs d.off d.lines ((r.s k).view (arch lib Call Spawn) 0)
  after : ∀ n, NotOut lib Call Spawn r out 0 n → (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) →
    ∀ k, n ≤ k → Disc lib Call Spawn r L n k → (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) →
    NoStopTo lib Call Spawn r (k + 1) →
    (∀ i, i ≠ 0 → AtomicAt lib Call Spawn r i k ∧ LibOffAt lib Call Spawn r i k) ∧
      (∀ i t, 1 ≤ i → i < L.T → (r.s k).thr i = some t → t.mode = .run → (r.s k).buf i = [] →
        (∃ S', Step (arch lib Call Spawn) i (r.s k) S') ∨ EndStop lib t.st ∨ PanicStop lib t.st) ∧
      KeepMine lib Call Spawn L H r n k ∧ Gen.PoolOk (arch lib Call Spawn) x64Rd d.cls d.site d.st (r.s k) ∧
      IdleAt L d.σ d.tbs d.off d.lines ((r.s k).view (arch lib Call Spawn) 0)
  live : r.Fair → ∃ n, (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) ∨
    ∃ i t, (r.s n).thr i = some t ∧ EndStop lib t.st
  passNoExit : ∀ k i t, NotOut lib Call Spawn r out 0 k → (r.s k).thr i = some t → ¬ B t.st.pc

/-- **The addresses `B` are off the placed code the run from the opening to `out` steps in**: the workers' loop,
the site's code (thread 0's dispatch), `drain`, the library, and every state of a claim's confined run (as
`SitePrem`'s `avoid*` fields for thread 0's `A`). -/
structure PassOff (rt : Runtime) (L : PoolLayout) (d : SiteData (G := G)) (B : Int64 → Prop) : Prop where
  loop : ∀ i, i < Closure0Closure1Closure12.code.length → ¬ B (Host.addrOf (d.k + i))
  site : ∀ i, i < d.P.code.length → ¬ B (Host.addrOf (d.kS + i))
  drain : ∀ i, i < ParallelDrain.code.length → ¬ B (Host.addrOf (d.kD + i))
  libr : ∀ pc, lib pc → ¬ B pc
  claims : ∀ cell, (∀ q, InRange cell 8 q → ¬ d.J q ∧ ¬ d.R q) → ∀ c, ClaimOf L.T d.job.tasks c →
    ∀ m (tr : List MachineState), ClaimTrace lib rt d.S (d.tbs c.worker) d.job cell d.JInv d.J c m tr →
      ∀ s ∈ tr, ¬ B s.pc

/-- **WINDOW** (stated, not proved: the invariant's theorem): for every site meeting `SitePrem`, under `DrainEnds`'
own four hypotheses, every run from its `S0` meets `WinConcl`, for every `B` off the code the run steps in. -/
def Window : Prop :=
  ∀ (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64) (I : MachineState → Prop)
    (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64) (d : SiteData (G := G))
    (B : Int64 → Prop),
    SitePrem lib Call Spawn rt L S0 out I Post H A d →
    ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
    SpawnOk Call Spawn rt L → PassOff lib rt L d B →
    ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → WinConcl lib Call Spawn rt L S0 out I Post H A d B r

/-! ## BETWEEN: thread 0's stretch keeps the discipline, one moment at a time -/

/-- **BETWEEN** (stated, not proved; from `between_jobs`' machinery, `mine_step`): thread 0 stands at `n` where its
stretch's sequential run starts (`At`), holding `H`; the stretch reaches `Q` by `RunsMine` steps (the per-stretch
premise: the obligation of the stretch's sequential confined proof). If up to the moment `k` the others kept off
thread 0's bytes (`KeepMine` from `n` to every `k' < k`), no opening came, and the library owned none of thread 0's
bytes, then either thread 0 kept `Disc` from `n` to `k + 1`, or it reached `Q` at some `k₀ ≤ k`, keeping `Disc` up
to `k₀`. The order is visible: `Disc` to `k + 1` uses `KeepMine` to `k` only. -/
def BetweenStep : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (n : Nat) (t : Thr MachineState)
    (s : MachineState) (Q : MachineState → List (BitVec 64 × Nat) → Prop),
    Pool.BufsOk (r.s 0) → (r.s n).thr 0 = some t → t.mode = .run →
    At (Keeps (Mine L H)) t ((r.s n).view (arch lib Call Spawn) 0) s →
    RunsMine lib Call Spawn t.tb L Q s H →
    ∀ k, n ≤ k → (∀ k', n ≤ k' → k' < k → KeepMine lib Call Spawn L H r n k') →
      (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) →
      (∀ j, n ≤ j → j ≤ k → NoOwn Call (Mine L (Held lib Call Spawn r H n (j - n))) (r.s j).lib) →
      Disc lib Call Spawn r L n (k + 1) ∨
        ∃ k₀, n ≤ k₀ ∧ k₀ ≤ k ∧ Disc lib Call Spawn r L n k₀ ∧ ∃ t' s', (r.s k₀).thr 0 = some t' ∧
          Q s' (Held lib Call Spawn r H n (k₀ - n)) ∧
          At (Keeps (Mine L (Held lib Call Spawn r H n (k₀ - n)))) t' ((r.s k₀).view (arch lib Call Spawn) 0) s'

/-! ## RUN: induction over the openings -/

/-- **A site's data, static**: `SitePrem` at some state, the parameters of `DrainEnds` it fixes. The premises a site
meets once, whatever the run; its state facts at a real opening are handed on by the window before (the pool's
legal state, `Gen.PoolOk`, through `Gen.legal_next`) and the stretch (`At`). -/
def SiteIn (rt : Runtime) (L : PoolLayout) (Sites : SiteData (G := G) → Prop) : Prop :=
  ∀ d, Sites d → ∃ out I Post H A, ∀ S0, Gen.PoolOk (arch lib Call Spawn) x64Rd d.cls d.site d.st S0 →
    IdleAt L d.σ d.tbs d.off d.lines (S0.view (arch lib Call Spawn) 0) →
    (∃ t, S0.thr 0 = some t ∧ At (Keeps (Mine L H)) t (S0.view (arch lib Call Spawn) 0) d.o₂) →
    SitePrem lib Call Spawn rt L S0 out I Post H A d

/-- **The caller keeps the discipline after the return**: the state `s` of `Prove`'s return, once thread 0 stands
there, in every run, from that moment on forever (there is no next opening), thread 0 keeps `Disc`. The caller's code
is not ours: a premise on the caller. -/
def CallerDisc (L : PoolLayout) (Ret : MachineState → Prop) : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) n t, (r.s n).thr 0 = some t → Ret t.st → ∀ k, n ≤ k → Disc lib Call Spawn r L n k

/-- **`Atomic` up to the first stop and to the end set `End`**: `AtomicTo` cut also at the first state of `End`. -/
def AtomicToEnd (r : Run (arch lib Call Spawn)) (End : Sys MachineState DataMem Ent G → Prop) : Prop :=
  ∀ i k, NoStopTo lib Call Spawn r (k + 1) → (∀ j ≤ k, ¬ End (r.s j)) → AtomicAt lib Call Spawn r i k

/-- **`LibOff` up to the first stop and to the end set `End`.** -/
def LibOffToEnd (r : Run (arch lib Call Spawn)) (End : Sys MachineState DataMem Ent G → Prop) : Prop :=
  ∀ i k, NoStopTo lib Call Spawn r (k + 1) → (∀ j ≤ k, ¬ End (r.s j)) → LibOffAt lib Call Spawn r i k

/-- **What happens after the return `Ret`**, for the end set `End`: at each moment thread 0 stands at the return,
the run has reached `End` by then, or thread 0 keeps `Disc` from there on. The two rulings of trap (b) are one line:
- the run's clauses end at the return: `End S := ∃ t, S.thr 0 = some t ∧ Ret t.st` (this premise holds by itself);
- they go on past it: `End := fun _ ↦ False`, and this premise is `CallerDisc`. -/
def AfterRet (L : PoolLayout) (Ret : MachineState → Prop) (End : Sys MachineState DataMem Ent G → Prop) : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) n t, (r.s n).thr 0 = some t → Ret t.st →
    (∃ j ≤ n, End (r.s j)) ∨ ∀ k, n ≤ k → Disc lib Call Spawn r L n k

variable {lib Call Spawn} in
/-- With the end set at the return, `AfterRet` holds by itself. -/
theorem afterRet_at (L : PoolLayout) (Ret : MachineState → Prop) :
    AfterRet lib Call Spawn L Ret (fun S ↦ ∃ t, S.thr 0 = some t ∧ Ret t.st) :=
  fun _ n t ht hR ↦ .inl ⟨n, Nat.le_refl _, t, ht, hR⟩

variable {lib Call Spawn} in
/-- With no end set, `AfterRet` is `CallerDisc`. -/
theorem afterRet_none (L : PoolLayout) (Ret : MachineState → Prop) :
    AfterRet lib Call Spawn L Ret (fun _ ↦ False) ↔ CallerDisc lib Call Spawn L Ret :=
  ⟨fun h r n t ht hR ↦ (h r n t ht hR).resolve_left fun ⟨_, _, h⟩ ↦ h, fun h r n t ht hR ↦ .inr (h r n t ht hR)⟩

/-- **RUN** (stated, not proved): from the three statements, for a program whose sites all meet `SitePrem` at the
states the run hands them (`SiteIn`), whose stretches from each site's `out` reach the next site's opening state
`o₂` or the return `Ret` (the return address at RSP of `Prove`'s call) by `RunsMine` (the per-stretch premise), with
an end set `End` and what follows the return (`AfterRet`): in every run from a site's `S0`, `Atomic` and `LibOff` up
to the first stop and to `End`. Trap (b)'s two rulings differ by `End` alone (`afterRet_at`, `afterRet_none`). -/
def RunThm (End : Sys MachineState DataMem Ent G → Prop) : Prop :=
  Window lib Call Spawn → BetweenStep lib Call Spawn →
  ∀ (rt : Runtime) (L : PoolLayout) (Sites : SiteData (G := G) → Prop) (Ret : MachineState → Prop),
    SiteIn lib Call Spawn rt L Sites →
    (∀ d, Sites d → ∀ s H tb, s.pc = Host.addrOf (d.kS + d.P.out) →
      RunsMine lib Call Spawn tb L (fun s' _ ↦ (∃ d', Sites d' ∧ s' = d'.o₂) ∨ Ret s') s H) →
    AfterRet lib Call Spawn L Ret End →
    ∀ d, Sites d → ∀ out I Post H A (S0 : Sys MachineState DataMem Ent G),
      SitePrem lib Call Spawn rt L S0 out I Post H A d →
      ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
      SpawnOk Call Spawn rt L →
      ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → AtomicToEnd lib Call Spawn r End ∧ LibOffToEnd lib Call Spawn r End

end

end ProverAsm.Threads.Inv
