module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-! # The concurrent machine of a dispatch, and the pool's contract on it

Three things are kept apart:

1. **Checked, for each job**: it is safe on this abstract machine (`Safe`): in each state that the machine can reach, no running claim
   may write a byte that is in another running claim's footprint. The tools are in `ProverAsm/Runtime/Realize.lean`, `LocalJob.lean` and
   `Placed.lean`.
2. **Trusted**: `DrainSpecMachine`, below. From an entry that meets its premises, the pinned pool runs to the end of the dispatch
   site's wait, with the job's post, or a thread stops.
3. **Not stated and not claimed**: that each part of a real run on x86-TSO corresponds to a run of this machine. Nothing may rest on
   it. In particular (1) says nothing about data races of the real threads.

`drain` runs a job's claims on `T` threads. This file states the run that the contract speaks of, and nothing else:

- there is one shared memory and one runtime state (`Ghost`), and `T` workers;
- a worker is idle or runs one claim; a running worker has its own registers and its own VIEW of the memory: the shared
  bytes, but for `Disp.Local` (the claims' stacks, `drain`'s scratch stack, the words that hold the threads' numbers, the pool's
  counter), where it has its own bytes;
- START (`Safe.start`): an idle worker takes the next range of tasks, and the pool enters the trampoline;
- SEGMENT (`Safe.move`): a worker runs its claim to its next boundary, and all it wrote is then shared. Each instruction
  on the way reads and writes only the claim's footprint (`step1In`), so a foreign byte that a segment writes and restores
  is refused too, whatever the memory at its end. A segment ends
  (`SegEnd`) at an atomic instruction, where `Once::call` begins its initializer, publishes or finds the word COMPLETE, at any call that uses the C library's own memory (`malloc`,
  `calloc`, `posix_memalign`, `realloc`, `free`, `__tls_get_addr`, `__cxa_thread_atexit_impl`), or anywhere (a cut);
- RETURN (`Safe.ret`): a claim that has returned leaves its worker idle;
- END (`Safe.fin`): all tasks are taken and all workers are idle.

**No footprint holds a byte that is private to the dispatcher.** `drain`'s own stack and the dispatcher's number are in `Disp.Local`, and a
footprint may hold of `Disp.Local` only its claim's own stack and its worker's own number (`Conf.Good`), for every legal place of the
claims' stacks (`Placed`). It does not matter how the code comes to an address: by RSP, by `__tls_get_addr`, or by a pointer in the
job's environment. A job that reads the dispatcher's number or stack by such a pointer is refused.

The reasons to trust (2) are these. A segment has one point where it takes effect, its end, because
it holds at most one action on memory that the claims share with each other or through the C library, the last one, and because no byte that it touches before is written by a segment
that can overlap it. What could break it, and why the text excludes it:

- a segment that publishes in its middle: an atomic instruction and `Once::call` END a segment;
- two effects on the C library's state in one segment, which cannot both be at its end: each call that uses that state ENDS
  a segment, and inside a segment there are only instructions, `memcpy`, `memmove`, `memset` and `bcmp` (`RunStepIn`);
- `Once::call`, which sets the word, runs a closure that can allocate, and sets the word again: these are ends of their own.
  It BEGINS (the word goes from INCOMPLETE to RUNNING, `OnceBeginIn`; the machine notes the open call in `Running.once`); the
  closure is code of the claim, segment by segment, each of its allocations an end; it PUBLISHES at the closure's return (the word
  goes to COMPLETE, `OnceEndIn`). In between other workers move, allocate, and can read the word RUNNING;
- a claim that calls `Once::call` on a RUNNING word: it WAITS. It has no move until the word is another one (`SegEnd`'s last case,
  which asks for another claim that has the call open, and that the claim itself has none, so that no wait is for ever);
  (std parks it on a futex.) When the word is COMPLETE it returns (`OnceDoneIn`);
- a plain read of a word that another worker writes atomically: such a word is in no other claim's footprint;
- store buffering between two shared words: a shared word is written only by a `lock`-prefixed instruction or an `xchg`,
  and a plain store goes only to bytes that no concurrent claim touches;
- the C library: each call is one atomic action on the runtime's state. It is the last action of its segment.

One case is no exception but must be named: a caller of `Once::call` that comes late runs a `lock cmpxchg` on the `Once`
word, which fails and writes back the value 0, while another claim reads that word plainly (`bounded_dlog` reads `TABLE`'s
within a 16-byte load). `OnceDoneIn` admits it only when the word is complete: from then on no instruction changes it. A
waiting caller also sets a bit of the RUNNING word (1 becomes 5, `OnceRunning`), which is no move of the machine: it has one of
the two values from the begin on. The callers in the pinned code ask only whether the word is 0. A caller whose first load reads 0 runs no `cmpxchg`.

The contract also takes for granted what is no move here: the workers' sleep and wake-up, and the pool's own words but the
counter. Four parts of it are NAMED ASSUMPTIONS of their own, because no clause and no theorem gives them
(`TCB-runtime.md`):

- **StackViews**: the real stacks are apart from each other and from all that a footprint holds, and a claim does on its worker's real
  stack what it does at a legal place (`Placed`). The job is checked for every legal place, so no post can depend on one;
- **OneGhost**: at the ends of the segments one runtime state (`Ghost`) describes the runtime's memory for all workers, though
  each trusted step may name its own state for the memory it starts from;
- **FairWorkers**: every run of the machine is finite and is stuck only at the END or at a
  stop (proved: `ProverAsm/Runtime/Progress.lean`). Assumed of the pinned pool: each worker that can go on gets processor time, each
  library call returns or stops, and a caller that waits in `Once::call` is woken after the word is published, whatever
  other wake-ups come before;
- **WaitEnds**: finitely many workers join, each adds one to `Pool::exited` after its last claim, and none joins after `Pool::entry` is
  closed. With `QuietWait.ends`, which each site proves, the site's wait then ends.

That several workers allocate at once is a fact about this abstract machine: their calls are moves in some order. That all contracts
hold together is shown on one host that runs code one instruction after the other (`contracts_hold`): it shows only that they do not
contradict each other. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- A dispatch: the runtime, the stack a claim gets (`S` bytes), the workers, their blocks of thread-local storage and
the offset of `SCRATCH` in them, the job, the address of the running thread's number (`cell`), each worker's own number
(`idAt`) and whether the entry's facts about those hold (`idsOk`: `WorkerIdsOk`), the dispatch site's slots, and, at `drain`'s entry `m`, the
runtime's state, the scratches' lines and the first task. -/
structure Disp where
  rt : Runtime
  S : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  job : Job
  cell : BitVec 64
  σ : RtState
  lines : Nat → BitVec 64 × Nat
  first : Nat
  m : MachineData
  /-- The places of the claims' stacks: the RSP at which worker `w`'s claims are entered (`Placed`). -/
  stk : Nat → BitVec 64
  /-- The memory at the entry, with the claims' stacks (`Placed`). -/
  mem : DataMem
  idAt : Nat → BitVec 64
  idsOk : Prop
  /-- The slots of its own frame that the dispatch site reads before its wait ends (`QuietWait`). -/
  slot : BitVec 64 → Prop
  /-- The stops that the claims may reach (`StopsOk`). -/
  stop : MachineState → Prop

namespace Disp

/-- The stack of worker `w`'s claims: `S` bytes, and the return address. -/
def Stk (D : Disp) (w : Nat) (q : BitVec 64) : Prop := InRange (D.stk w - BitVec.ofNat 64 D.S) (D.S + 8) q

/-- The pool's counter. -/
def Ctr (D : Disp) (q : BitVec 64) : Prop := InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q

/-- The bytes that hold a worker's number: the running thread's `WORKER_ID` at `cell`, and, if the entry's facts about them
hold, each worker's own (`__tls_get_addr` gives a claim its worker's block, so it reads its number there). -/
def Id (D : Disp) (q : BitVec 64) : Prop :=
  InRange D.cell 8 q ∨ (D.idsOk ∧ ∃ w < D.T, InRange (D.idAt w) 8 q)

/-- The claims' stacks, and the running thread's stack below `drain`'s frame. -/
def Stacks (D : Disp) (q : BitVec 64) : Prop := (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q

/-- **The bytes that each worker has for itself**: the claims' stacks and the workers' numbers; and two parts that no claim may
touch: the running thread's stack below `drain`'s frame (but for a claim's stack placed there), and the pool's counter. -/
def Local (D : Disp) (q : BitVec 64) : Prop :=
  D.Stacks q ∨ D.Id q ∨ D.Ctr q

/-- **The bytes that no claim may touch**: the `Pool` that `drain` is given, for every number of workers (its counter is read
again after each claim), the pool's memory (`PoolMem`: the `Pool`, the workers' array, the parkers' words, and
each started worker's thread block; the array's address is the `Pool`'s word at `poolWorkers`), which `drain` and the pool's threads read and write during the
claims, the GOT slot of `__tls_get_addr`, and what a worker's thread writes when it starts (`StartMem`). -/
def Barred [Kraken.Labels] (D : Disp) (q : BitVec 64) : Prop :=
  let wp := BitVec.ofNat 64 (wordOf D.m.dmem (reg D.m .rdi + BitVec.ofNat 64 poolWorkers) 8)
  InRange (reg D.m .rdi) poolBytes q ∨ PoolMem (reg D.m .rdi) wp D.T D.m.dmem q ∨
    (∃ i < D.T, 0 < i ∧ WordAt D.m.dmem (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 0 ∧
      InRange (BitVec.ofNat 64 (wordOf D.m.dmem (wp + BitVec.ofNat 64 (workerBytes * i)) 8)) threadBytes q) ∨
    InRange (gotAddr "__tls_get_addr") 8 q ∨ (2 ≤ D.T ∧ StartMem D.σ D.T D.tbs q)

/-- **The bytes that no claim may write**, as the pool's code reads them during the claims: the workers' numbers, `drain`'s
return address and the slots of the dispatch site's frame that it reads before its wait ends (`QuietWait`), the GOT slots, the slot of the trampoline in the job's vtable, `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT`. -/
def Fixed [Kraken.Labels] (D : Disp) (q : BitVec 64) : Prop :=
  DispatchStatics D.cell q ∨ InRange (D.job.vtable + BitVec.ofNat 64 vtableCall) 8 q ∨
    InRange (addrOf globalPanicCountLabel) 8 q ∨ (∃ w < D.T, InRange (D.idAt w) 8 q) ∨ InRange (rspOf D.m) 8 q ∨
    ¬ GotApart q 1 ∨ (2 ≤ D.T ∧ ThreadGot q) ∨ D.slot q

/-- **The site's slots stay as they are during the dispatch**: they are data memory off the memory that `drain`, the pool's threads and
the runtime use. (That no claim writes them is in `Disp.Fixed`.) -/
def SlotsOk [Kraken.Labels] (D : Disp) : Prop :=
  ∀ q, D.slot q → (D.m.dmem.get? q).isSome ∧ ¬ scratchRet D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧
    OffRt D.σ D.T D.tbs D.off D.lines q

/-- `d'` is another view of the memory `d`: the same shared bytes, any mapped bytes in `Local`. -/
def View (D : Disp) (d d' : DataMem) : Prop :=
  ∀ q, (¬ D.Local q → d'.get? q = d.get? q) ∧ (D.Local q → (d'.get? q).isSome)

end Disp

/-- A worker that runs the claim `c`, entered from `m0`: the segments it has left, its registers and its view, and the call
of `Once::call` that it has open, if its code is inside an initializer. -/
structure Running where
  c : Claim
  m0 : MachineData
  left : Nat
  st : MachineState
  once : Option OnceRun

/-- **A state of the machine**: the shared memory, the ghost state, the next task to take, and the workers. -/
structure Conf where
  mem : DataMem
  gh : Ghost
  next : Nat
  thr : Nat → Option Running

/-- What a claim may read and what it may write in its next segment. -/
structure Foot where
  rd : BitVec 64 → Prop
  wr : BitVec 64 → Prop

/-- `C'` is `C` after worker `w` moved: `w` is at `x`, the shared memory is `d`'s (in any view), the ghost state `γ`,
the next task `n`; each other worker is where it was, sees the new shared bytes and keeps its own. -/
def Conf.Moved (D : Disp) (C : Conf) (w : Nat) (x : Option Running) (d : DataMem) (γ : Ghost) (n : Nat) (C' : Conf) :
    Prop :=
  C'.gh = γ ∧ C'.next = n ∧ D.View d C'.mem ∧ C'.thr w = x ∧
    ∀ v, v ≠ w → (C.thr v = none → C'.thr v = none) ∧ ∀ r, C.thr v = some r → ∃ M,
      C'.thr v = some { r with st := ⟨{ r.st.data with dmem := M }, r.st.pc⟩ } ∧
      ∀ q, (¬ D.Local q → M.get? q = C'.mem.get? q) ∧ (D.Local q → M.get? q = r.st.data.dmem.get? q)

/-- A byte that worker `w`'s claim may touch at `C` by an atomic instruction or as a `Once` word: shared, mapped, not the
runtime's and not freed, and none of the pool's code's bytes. -/
def Conf.Shared [Kraken.Labels] (D : Disp) (C : Conf) (q : BitVec 64) : Prop :=
  ¬ D.Local q ∧ (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ¬ C.gh.gone q ∧ ¬ D.Barred q ∧ ¬ D.Fixed q

/-- **A state with no conflicting footprints**: the ghost state holds; each running claim's footprint is mapped memory that is neither the
runtime's nor freed, without the pool's memory and `__tls_get_addr`'s GOT slot (`Disp.Barred`), and of the bytes that workers have for
themselves (`Disp.Local`) only the claim's own stack and its own worker's number: no claim touches the dispatcher's stack below `drain`,
another claim's stack or another worker's number, however its code finds the address; it does not
write what the pool's code reads (`Disp.Fixed`); no byte of a word on which a claim has a call of `Once::call` open is in any footprint,
that claim's own included (a waiting caller sets a bit of it); and no shared byte that one claim may write is in another's footprint. -/
def Conf.Good [Kraken.Labels] (D : Disp) (fp : Nat → Foot) (C : Conf) : Prop :=
  GhostOk D.rt D.T C.gh C.mem ∧ ∀ w r, C.thr w = some r →
    (∀ q, (fp w).rd q ∨ (fp w).wr q → (r.st.data.dmem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ¬ C.gh.gone q ∧
      ¬ D.Barred q ∧ (D.Local q → D.Stk w q ∨ InRange (D.idAt w) 8 q)) ∧
    (∀ q, (fp w).wr q → ¬ D.Fixed q) ∧
    (∀ o, r.once = some o → ∀ v r', C.thr v = some r' → ∀ q, InRange (reg o.m .rdi) 4 q → ¬ (fp v).rd q ∧ ¬ (fp v).wr q) ∧
    ∀ v r', v ≠ w → C.thr v = some r' → ∀ q, (fp w).wr q → ¬ D.Local q → ¬ (fp v).rd q ∧ ¬ (fp v).wr q

/-- What the other running claims may read, and write. -/
def Conf.othRd (C : Conf) (fp : Nat → Foot) (w : Nat) (q : BitVec 64) : Prop :=
  ∃ v r, v ≠ w ∧ C.thr v = some r ∧ (fp v).rd q
def Conf.othWr (C : Conf) (fp : Nat → Foot) (w : Nat) (q : BitVec 64) : Prop :=
  ∃ v r, v ≠ w ∧ C.thr v = some r ∧ (fp v).wr q

/-- Another running claim has a call of `Once::call` open on the word at `a`. -/
def Conf.held (C : Conf) (w : Nat) (a : BitVec 64) : Prop :=
  ∃ v r o, v ≠ w ∧ C.thr v = some r ∧ r.once = some o ∧ reg o.m .rdi = a

/-- **The end of a segment** at `st`, of a claim with the footprint `Rd`, `Wr`, the others' being `oR`, `oW`, `held` the
words on which another claim has a call of `Once::call` open, `Sh` the bytes it may share, `tb` its thread's block and `on` the call of `Once::call` it has open: the next boundary, given the bytes
freed and the open call, meets `G`, and is

- here (a cut), or
- after an atomic instruction (`AtomicAt`) on a naturally aligned word that no other claim may write, and that no other
  claim may read unless the instruction only reads it; if it writes, no byte of the word is in a `Once` word on which a call is
  open, the claim's own call included (a write would lose the bit that a waiting caller sets, and nobody would wake it), or
- after a call of `free` or `realloc`, which give a block back, or
- after a call of the C library that uses the runtime's memory (`RtCallIn`), or
- at the entry of the closure of `Once::call`, which has set the word RUNNING (`OnceBeginIn`); a claim opens one call at a time, or
- at the return of the open call, which has set the word COMPLETE (`OnceEndIn`), or
- at the return of a call of `Once::call` on a COMPLETE word (`OnceDoneIn`), or
- nowhere yet: the claim is at `Once::call` with the word RUNNING, and WAITS. This state has no move. The claim moves from a later
  state, where the word is another one. Another claim must have the call open that will publish the word, and the claim that
  waits must have none open, so two claims cannot wait for each other. Each wait ends: a claim with an open call never waits, has
  finitely many segments left, and cannot
  return before it publishes (`Safe.ret`); if it stops, `drain` does not return.

The `Once` word is a shared word as an atomic instruction's: no other claim may write it, and none may read it plainly when it is
changed. A cut is no synchronization, and needs none: no footprints conflict in the state before the cut and in the state after it, and
another claim's code runs in both of them. A plain access to a word that another claim may touch is never an end. -/
def SegEnd [Kraken.Labels] (exe : Executable) (rt : Runtime) (tb : BitVec 64) (on : Option OnceRun)
    (Rd Wr oR oW held Sh : BitVec 64 → Prop) (st : MachineState)
    (G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop) : Prop :=
  let word := fun (a : BitVec 64) ↦ ∀ q, InRange a 4 q → Sh q ∧ ¬ oW q
  let quiet := fun (a : BitVec 64) ↦ ∀ q, InRange a 4 q → ¬ oR q
  let closed := fun q ↦ (∀ a, held a → ¬ InRange a 4 q) ∧ ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q
  G (fun _ ↦ False) on st ∨
  (∃ a, AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q) ∧ AtomicAt exe [a] st ∧
    (((∀ q, InRange a.1 a.2 q → ¬ oR q ∧ closed q) ∧ step1 exe st (G (fun _ ↦ False) on)) ∨
      step1In exe (fun q ↦ Rd q ∨ InRange a.1 a.2 q) Wr st (G (fun _ ↦ False) on))) ∨
  FreeIn rt Rd Wr st (fun fr ↦ G fr on) ∨ ReallocIn rt Rd Wr st (fun fr ↦ G fr on) ∨
  RtCallIn rt tb Rd Wr st (G (fun _ ↦ False) on) ∨
  (on = none ∧ word (reg st.data .rdi) ∧ quiet (reg st.data .rdi) ∧
    OnceBeginIn rt Rd Wr st fun o ↦ G (fun _ ↦ False) (some o)) ∨
  (∃ o, on = some o ∧ word (reg o.m .rdi) ∧ quiet (reg o.m .rdi) ∧ OnceEndIn Rd Wr o st (G (fun _ ↦ False) none)) ∨
  (word (reg st.data .rdi) ∧ OnceDoneIn rt Rd Wr st (G (fun _ ↦ False) on)) ∨
  (on = none ∧ held (reg st.data .rdi) ∧ word (reg st.data .rdi) ∧ st.pc = Kraken.label! onceCallLabel ∧
    OnceRunning st.data.dmem (reg st.data .rdi))

/-- **The job is safe on the machine, and its end meets `Post`**, by the invariant `Inv` with an auxiliary state in `X`
and the footprints `fp`:

- `init`: the invariant holds at the entry, with all workers idle;
- `good`: it admits only states with no conflicting footprints (`Conf.Good`);
- `start`: an idle worker may take the tasks from `next` on, any number of them, and enter the trampoline as the pool
  does (`ClaimPre`), on its worker's stack, in its own view, where its worker's number is in its place; the claim has a bound on its
  segments;
- `move`: a claim that has segments left runs, each step within its footprint, to the end of a segment, from which each
  state the machine can be in meets the invariant; or it stops, where the dispatch's claims may (`Disp.stop`);
- `ret`: a claim with no segment left has returned, no call of `Once::call` open, with the callee-saved registers kept, the direction flag clear and
  its worker's scratch at rest;
- `fin`: when all tasks are taken and all workers are idle, `Post` holds of the ghost state and of each view of the
  memory with the workers' numbers as at the entry.

No move takes a byte from another running claim's footprint. -/
structure Safe [Host] (D : Disp) (Post : Ghost → DataMem → Prop) {X : Type} (Inv : X → Conf → Prop)
    (fp : X → Conf → Nat → Foot) : Prop where
  init : ∀ C, C.mem = D.mem → C.gh = ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ → C.next = D.first →
    (∀ w, C.thr w = none) → ∃ x, Inv x C
  good : ∀ x C, Inv x C → C.Good D (fp x C)
  start : ∀ x C c m0, Inv x C → C.thr c.worker = none → ClaimOf D.T D.job.tasks c → c.start = C.next →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) → D.View C.mem m0.dmem →
    ∃ n, ∀ C', C.Moved D c.worker (some ⟨c, m0, n, ⟨m0, D.job.entry⟩, none⟩) C.mem C.gh c.stop C' →
      ∃ x', Inv x' C' ∧ ∀ v, v ≠ c.worker → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
        ∀ q, (fp x C v).wr q → (fp x' C' v).wr q
  move : ∀ x C w r k, Inv x C → C.thr w = some r → r.left = k + 1 →
    Eventually (RunStepIn Host.exe D.rt (fp x C w).rd (fp x C w).wr)
      (fun st ↦ D.stop st ∨ SegEnd Host.exe D.rt (D.tbs w) r.once (fp x C w).rd (fp x C w).wr (C.othRd (fp x C) w)
        (C.othWr (fp x C) w) (C.held w) (C.Shared D) st fun fr on st' ↦ ∃ γ,
          GhostStep w C.gh γ r.st.data.dmem st'.data.dmem ∧ (∀ q, fr q → γ.gone q) ∧
          ∀ C', C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ C.next C' →
            ∃ x', Inv x' C' ∧ ∀ v, v ≠ w → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
              ∀ q, (fp x C v).wr q → (fp x' C' v).wr q) r.st
  ret : ∀ x C w r, Inv x C → C.thr w = some r → r.left = 0 →
    (r.once = none ∧ r.st.pc = retOf r.m0 ∧ rspOf r.st.data = rspOf r.m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) ∧ r.st.data.df = false ∧
      AtRest D.tbs D.off C.gh r.st.data.dmem w) ∧
    ∀ C', C.Moved D w none C.mem C.gh C.next C' →
      ∃ x', Inv x' C' ∧ ∀ v, v ≠ w → (∀ q, (fp x C v).rd q → (fp x' C' v).rd q) ∧
        ∀ q, (fp x C v).wr q → (fp x' C' v).wr q
  fin : ∀ x C, Inv x C → (∀ w, C.thr w = none) → D.job.tasks ≤ C.next → ∀ M, D.View C.mem M →
    (∀ q, D.Id q → M.get? q = D.mem.get? q) → Post C.gh M

/-- **The workers' own numbers at `drain`'s entry**: each worker's `WORKER_ID` word, in its block of thread-local storage,
is mapped, off the runtime's state, `drain`'s stack and the pool's counter, and is the word at `cell` or apart from it.
A job whose claims read their worker's number must show this. The words' values are no part of it: the pool's threads set
their own. -/
def WorkerIdsOk [Kraken.Labels] (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∀ w < T, ∀ q, InRange (tbs w + addrOf workerIdDtpoffLabel) 8 q →
    OffRt σ T tbs off lines q ∧ (m.dmem.get? q).isSome ∧ ¬ scratchRet m (S + drainFrame) q ∧
      ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∧
      (InRange cell 8 q → tbs w + addrOf workerIdDtpoffLabel = cell)

/-- **Legal places of the claims' stacks**, `stk w` the RSP at which worker `w`'s claims are entered, and `mem` the memory `m`'s with
those stacks: each byte of a window is unmapped at `m`, not the runtime's and not in the hole, or lies in `drain`'s own scratch
stack; elsewhere `mem` is `m`'s memory. The windows of two workers may coincide, as each worker sees its own bytes there, so a
legal choice always exists: the running thread's own stack for every worker (`Placed.own`). -/
structure Placed (S T : Nat) (stk : Nat → BitVec 64) (σ : RtState) (m : MachineData) (mem : DataMem) : Prop where
  room : ∀ w < T, S ≤ (stk w).toNat ∧ (stk w).toNat + 8 ≤ 2 ^ 64 ∧ (stk w).toNat % 16 = 8
  new : ∀ w < T, ∀ q, InRange (stk w - BitVec.ofNat 64 S) (S + 8) q → (mem.get? q).isSome ∧
    (scratch m (S + drainFrame) q ∨ (m.dmem.get? q).isNone ∧ ¬ σ.own q ∧ ¬ InHole q)
  same : ∀ q, (∀ w < T, ¬ InRange (stk w - BitVec.ofNat 64 S) (S + 8) q) → mem.get? q = m.dmem.get? q

/-- **The wait for the workers is over**: the dispatcher has closed `Pool::entry` after `j` workers joined, and all of them have
left (`Pool::exited`), each after its last write to a shared byte. -/
def Waited (p : BitVec 64) (j : Nat) (d : DataMem) : Prop :=
  WordAt d (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + j) ∧ WordAt d (p + BitVec.ofNat 64 poolExited) 8 j

/-- All workers that joined have left, and `Pool::entry` is open or closed. -/
def AllLeft (p : BitVec 64) (d : DataMem) : Prop :=
  ∃ j < entryClosed, WordAt d (p + BitVec.ofNat 64 poolExited) 8 j ∧
    (WordAt d (p + BitVec.ofNat 64 poolEntry) 8 j ∨ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + j))

/-- What the other threads may do to the memory that a waiting dispatch site reads: nothing to its `slot`s, anything to
`Pool::exited` until all that joined have left, and to `Pool::entry` only while it is open. -/
def OthersWait (p : BitVec 64) (slot : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  (∀ q, slot q → d'.get? q = d.get? q) ∧ (∀ q, Counts p q → (d'.get? q).isSome) ∧
    (∀ v, WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v →
      (v < entryClosed → ∃ k < entryClosed, WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 k) ∧
      (entryClosed ≤ v → WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v)) ∧
    ∀ j, Waited p j d → Waited p j d'

/-- **What a dispatch site does before the workers are gone.** `drain` returns to the dispatcher while claims of other workers may
still run. From the return of the call entered at `m` on, whatever the other threads write (`OthersWait`), the site is in a state
of `I`; it leaves its wait at the instruction `out`, only when the wait is over; and until it is there each of its instructions reads only the pool's counts and the site's `slot`s, and writes only
`Pool::entry`, where it may only close the present count. So the site uses no byte that a claim may still write.
A call or a system call in the interval is refused: a call writes its return address, and `step1In` has no system call. The pinned
sites have none; they spin with `pause`. And the site does go on (`ends`): once all that joined have left, it reaches `out` by itself. -/
structure QuietWait (exe : Executable) (p : BitVec 64) (slot : BitVec 64 → Prop) (m : MachineData)
    (out : Int64) (I : MachineState → Prop) : Prop where
  enter : ∀ st, st.pc = retOf m → rspOf st.data = rspOf m + 8#64 →
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) → st.data.df = false →
    (∀ q, slot q → st.data.dmem.get? q = m.dmem.get? q) → (∀ q, Counts p q → (st.data.dmem.get? q).isSome) →
    (∃ k < entryClosed, WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 k) → I st
  others : ∀ st d, I st → OthersWait p slot st.data.dmem d → I ⟨{ st.data with dmem := d }, st.pc⟩
  quiet : ∀ st, I st → (st.pc = out ∧ ∃ j, Waited p j st.data.dmem) ∨
    step1In exe (fun q ↦ Counts p q ∨ slot q) (InRange (p + BitVec.ofNat 64 poolEntry) 8) st fun st' ↦ I st' ∧
      ∀ v, WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v →
        WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v ∨
          v < entryClosed ∧ WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + v)
  ends : ∀ st, I st → AllLeft p st.data.dmem →
    Eventually (step1 exe) (fun st' ↦ st'.pc = out ∧ ∃ j, Waited p j st'.data.dmem) st

/-- **The real memory `d` when the wait is over**, `mem` the machine's at its END: without the claims' stacks at their places `stk`
(mapped as at `drain`'s entry `m`, with any bytes), with the pool's counts at `j` joined workers, else `mem`. -/
def EndMem (S T : Nat) (stk : Nat → BitVec 64) (m : MachineData) (j : Nat) (mem d : DataMem) : Prop :=
  let win := fun q ↦ ∃ w < T, InRange (stk w - BitVec.ofNat 64 S) (S + 8) q
  (∀ q, win q → (d.get? q).isSome = (m.dmem.get? q).isSome) ∧ Waited (reg m .rdi) j d ∧
    ∀ q, ¬ win q → ¬ Counts (reg m .rdi) q → d.get? q = mem.get? q

/-- A stop from which no thread comes back: it ends the process. `raw_vec::handle_error` aborts on an allocation failure, and
panics on a capacity overflow (RDI `0`). -/
def AbortStop [Kraken.Labels] (st : MachineState) : Prop :=
  (∃ l ∈ abortEntries, st.pc = Kraken.label! l) ∨
    st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0

/-- **The stops that a dispatch's claims may reach**, `stop`: stop entries; and all of them end the process, or the entry at which the
dispatcher raises a claim's panic again is one of them: `drain` catches a panic of a claim, and returns. -/
def StopsOk [Kraken.Labels] (stop : MachineState → Prop) : Prop :=
  (∀ st, stop st → AtStop st) ∧
    ((∀ st, stop st → AbortStop st) ∨ ∀ st, st.pc = Kraken.label! resumeUnwindLabel → stop st)

/-- **Room for the pool's counter** in a dispatch of `n` tasks among `T` workers from the counter's value `c`. `drain`'s
`lock xaddq` adds modulo `2 ^ 64`. One fetch takes at most `max 1 (n / (4 * T))` tasks, and each worker makes at most one fetch at or
past `n`, so the counter stays at most `n + max T (n / 4)` and no task is taken twice (the arithmetic is proved:
`ProverAsm/Runtime/Counter.lean`). -/
def CounterRoom (T n c : Nat) : Prop := c ≤ n ∧ n + max T (n / 4) < 2 ^ 64

/-- **The pool's dispatch contract on the machine**: from `drain`'s entry, with the runtime
and the workers' scratches in place, apart from the GOT slots (`CellsGot`) and off `drain`'s stack, the running thread's number and the pool's counter, these
three apart from each other, and room for the counter (`CounterRoom`), the pool
open with nobody joined yet, for a site that leaves the workers' memory alone until they
are gone (`QuietWait`), and a job that is safe on the machine (`Safe`) for all legal places of the claims' stacks (`Placed`) with an
end that meets `Post`: the machine either reaches
a stop that the claims may reach (`stop`: with none, it does not stop), or the END OF THE SITE'S WAIT, at the instruction `out`, in a state of the site's `I`, where `Post`
holds of the memory for some ghost state. That the wait ENDS is assumed (**WaitEnds**, with FairWorkers above). If a claim has
panicked, `drain` returns too and the site waits too, but it then raises the panic again (`std::panic::resume_unwind`, in all pinned
sites): this run is among those that stop (`StopsOk`), and nothing is said of its memory. Of the memory before that, `drain`'s return included, nothing is said. -/
def DrainSpecMachine [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop) (out : Int64)
    (I stop : MachineState → Prop) (m : MachineData),
    DrainPre S T job cell c 0 m → cell = tbs 0 + addrOf workerIdDtpoffLabel → RtAt rt σ m.dmem →
    TlsScratch σ T tbs off lines m.dmem → CellsGot T tbs off →
    (∀ p, scratchRet m (S + drainFrame) p ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p ∨
      InRange cell 8 p → OffRt σ T tbs off lines p) →
    (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p →
      ¬ scratchRet m (S + drainFrame) p ∧ ¬ InRange cell 8 p) →
    (∀ p, InRange cell 8 p → ¬ scratchRet m (S + drainFrame) p) → CounterRoom T job.tasks c →
    WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 → WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 →
    QuietWait Host.exe (reg m .rdi) slot m out I → StopsOk stop →
    (∀ stk mem, Placed S T stk σ m mem →
      let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
        WorkerIdsOk S T tbs off cell σ lines m, slot, stop⟩
      D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (fun γ M ↦ ∀ j < T, ∀ d, EndMem S T stk m j M d → Post γ d) Inv fp) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨
      st.pc = out ∧ I st ∧ (∃ j < T, Waited (reg m .rdi) j st.data.dmem) ∧ ∃ γ, Post γ st.data.dmem) ⟨m, Kraken.label! drainLabel⟩

/-- **The pool's dispatch contract**, for every job: `DrainSpecMachine`. -/
abbrev DrainSpec [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop := DrainSpecMachine rt S cell off

end

end ProverAsm.Runtime
