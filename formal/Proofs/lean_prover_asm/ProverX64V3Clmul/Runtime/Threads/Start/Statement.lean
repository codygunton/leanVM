import ProverX64V3Clmul.Runtime.Threads.Drain.Run
import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
import ProverX64V3Clmul.Runtime.Threads.Start.Places

/-!
# A thread's start: the statement (threads, C12.09)

`StartSafe` is the safety form of `drain_safe` for a pool worker's start: thread `i` enters `thread_start` with the
box that the pool's setup made (`StartBox`) and its thread-locals as a new thread has them (`FreshTls`); the other
threads keep the rely `R` on its view. Then at every moment `M` the thread is still in its start and can step
(`RunsAt`), or it came, at some moment up to `M`, to one of the named ends of `StartEnd`, its steps up to there
writing no byte of `F` and meeting `Atomic`'s clauses:

- `refused`: a thread-local key could not be made or set (`Spawn.StartRefused`: `key::unix::fail` after a failed
  `pthread_setspecific` or `pthread_key_delete`, or the message on keys after a failed `pthread_key_create`);
- `alloc`: an allocation failed (`handle_alloc_error`; `register`'s list of destructors, which would grow, is the
  fallback for a library without `__cxa_thread_atexit_impl`, not reached: `Start/Callees.lean`);
- `fatal`: the C library ended the process (`FatalStop`: `abort` called from the library's places `lib`), as
  `__cxa_thread_atexit_impl` does when it has no memory for the destructor's record;
- `ready`: the first generation load of the pool's loop (`Closure0Closure1Closure12`, directive 51, asm 233803),
  with RSP `sp - 376`, R14 the pool `p`, R13 `0`, and on the thread's view `WORKER_ID` its number, `IN_TASK` `1`,
  `CURRENT` the handle `t` plus `16`, the worker's entry of the workers' array holding `t` with its `Once` word `0`
  (futex `Once`'s COMPLETE), the handle's strong count `c + 2` for some `c ≤ x0`, and std's `DTORS` key not `0`;
  and what the loop keeps for its way back (55, 195, `Pool/SegsR.lean`'s `WRegs`): RBX `syscall`'s address, RBP
  `__errno_location`'s (the head's GOT loads, 48 and 49), DF clear, the frame's word at 16 `CURRENT`'s address and
  at 56 the record's index `3 * num`.

**Why the count is `c + 2`, `c ≤ x0`.** At `thread_start`'s entry the handle's strong count is `x0 + 1`: the box's
reference (std's `their_thread`, which `Builder::spawn` cloned for the thread) and the `x0` references the other
threads hold (the pool's setup's `JoinHandle`, which `pool()` drops right after the spawn: `.spawn(..).unwrap_or_else
(..)` is discarded, so `x0` is `1`, or `0` once it is dropped). The thread takes a reference for `CURRENT`
(`thread_start`'s `lock incq`, directive 9) and drops the box's (`lock decq`, 60; `drop_slow` at 63 is
not reached, the thread's own reference remaining); then `worker_main`'s `handle.set(current())` takes another
(the loop head's `lock incq`, 27), which `OnceLock::initialize` (247) keeps in the worker's record, so the
`lock decq` at 39 is not reached. At the generation load the thread holds two references (`CURRENT` and the
record's), and the others the `c ≤ x0` they still hold: they only drop theirs (`CountOn`). So neither `drop_slow`
nor the overflow's `ud2` (10, 99; the loop head's 282) is reached: `x0 + 3 < 2 ^ 63`.

Every thread-local word is read through ONE accessor, `blockOf tb o`: the thread's block of thread-local storage
`tb` (its `Thr.tb`, what `__tls_get_addr` returns) plus the variable's `@DTPOFF` `o`.

The proof is OPEN. It composes the walks of `Start/*`: `thread_start`
(`ThreadStart.lean`, the call through the vtable `Call68.lean`), `LazyKey::lazy_init` (`LazyInit.lean`,
`LazyCas.lean`), the shim and the spawn hooks (`Hooks.lean`: the vector of hooks is empty, `StartBox.cap`,
`StartBox.len`), and the pool's loop head (`Walks.lean`), with the library's calls at their cuts.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **A thread-local variable's address**: the thread's block `tb` plus the variable's `@DTPOFF` `o`. -/
def blockOf (tb o : BitVec 64) : BitVec 64 := tb + o

/-- std's thread id `ID`'s `@DTPOFF` label. -/
def startIdDtpoffLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"

/-- **The box a worker starts with**, in the memory `d`: `pthread_create`'s argument `box` (std's
`Box<ThreadInit>`, made by the pool's setup) holds the handle `t` (the `Thread`'s `ArcInner`), the closure's data
`dp` and the pool's vtable for a worker's closure (`startVtableLabel`, whose `call_once` slot the image gives:
`ThreadImage`). The closure's data holds the vector of spawn hooks to run, empty (capacity and length `0`: the program
installs no spawn hook), no spawn hooks (`0`), the pool `p` and the worker's number `num`. The box's 24 bytes do not
wrap, and the closure's data's 56 bytes are mapped and do not wrap (heap blocks). -/
structure StartBox [Kraken.Labels] (d : DataMem) (box t dp p : BitVec 64) (num : Nat) : Prop where
  handle : WordAt d box 8 t.toNat
  data : WordAt d (box + 8#64) 8 dp.toNat
  vtable : WordAt d (box + 16#64) 8 (addrOf startVtableLabel).toNat
  cap : WordAt d dp 8 0
  len : WordAt d (dp + 16#64) 8 0
  hooks : WordAt d (dp + 24#64) 8 0
  pool : WordAt d (dp + 32#64) 8 p.toNat
  num : WordAt d (dp + 40#64) 8 num
  noWrap : NoWrap box 24
  dpMapped : Mapped d dp 56
  dpNoWrap : NoWrap dp 56

/-- **The closure's data**, in `d`: of `StartBox`, the words at `dp` that the start reads after it has freed the box
(the shim reads the closure's 56 bytes, mapped and not wrapping): the vector of spawn hooks to run, empty (capacity
and length `0`), no spawn hooks (`0`), the pool `p` and the worker's number `num`. -/
structure StartClosure (d : DataMem) (dp p : BitVec 64) (num : Nat) : Prop where
  cap : WordAt d dp 8 0
  len : WordAt d (dp + 16#64) 8 0
  hooks : WordAt d (dp + 24#64) 8 0
  pool : WordAt d (dp + 32#64) 8 p.toNat
  num : WordAt d (dp + 40#64) 8 num
  dpMapped : Mapped d dp 56
  dpNoWrap : NoWrap dp 56

/-- The box's closure data. -/
theorem StartBox.closure [Kraken.Labels] {d : DataMem} {box t dp p : BitVec 64} {num : Nat}
    (h : StartBox d box t dp p num) : StartClosure d dp p num :=
  ⟨h.cap, h.len, h.hooks, h.pool, h.num, h.dpMapped, h.dpNoWrap⟩

/-- **A new thread's thread-locals**, as the loader copies `.tdata` into its block `tb`: `CURRENT` and `ID` `0`, and
`SPAWN_HOOKS` empty, its state byte `1` (its destructor not registered yet). -/
def FreshTls [Kraken.Labels] (d : DataMem) (tb : BitVec 64) : Prop :=
  WordAt d (blockOf tb (addrOf currentDtpoffLabel)) 8 0 ∧ WordAt d (blockOf tb (addrOf startIdDtpoffLabel)) 8 0 ∧
    WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel)) 8 0 ∧
    WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel) + 8#64) 1 1

/-- **A new thread's `SPAWN_HOOKS`** (`FreshTls`' last two words), what a worker's start keeps of its fresh
thread-locals after it has set its `ID`: the word `0` (no hooks) and its state byte `1`. -/
def HooksTls [Kraken.Labels] (d : DataMem) (tb : BitVec 64) : Prop :=
  WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel)) 8 0 ∧
    WordAt d (blockOf tb (addrOf spawnHooksDtpoffLabel) + 8#64) 1 1

/-- The thread-local words a worker's start touches, each its `@DTPOFF` label and its size: `CURRENT`, `ID`,
`SPAWN_HOOKS` (its word and its state byte), `WORKER_ID` and `IN_TASK`. -/
def startTlsWords : List (Label × Nat) :=
  [(currentDtpoffLabel, 8), (startIdDtpoffLabel, 8), (spawnHooksDtpoffLabel, 9), (workerIdDtpoffLabel, 8),
    (inTaskDtpoffLabel, 1)]

/-- **The start's thread-locals are the thread's** (with `L`): each word of `startTlsWords` at the thread's block `tb`
is in `L.tls i`. Discharged at the pool's setup: the loader's block of the new thread holds its `.tdata`/`.tbss`. -/
def StartTlsIn [Kraken.Labels] (L : PoolLayout) (i : Nat) (tb : BitVec 64) : Prop :=
  ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → InRange (L.tls i).1 (L.tls i).2 q

/-- **The start's thread-locals lie below the block pointer** (a fact of the program's labels, decidable at a host):
each word of `startTlsWords` has its label, at an offset `a` from the block pointer, and its width is at most `-a`.
So it is in the bytes from its place up to the block pointer, which `ThreadsAt`'s `TlsIn` puts in the thread's block
(`StartTlsIn`, `startTlsIn_of`). -/
def StartTlsFit [Kraken.Labels] : Prop :=
  ∀ w ∈ startTlsWords, ∃ a : Int64, Kraken.Labels.label? w.1 = some a ∧ w.2 ≤ (0#64 - a.toBitVec).toNat

/-- **The start's thread-locals are mapped** in `d`: each word of `startTlsWords` at the thread's block `tb`. -/
def StartTls [Kraken.Labels] (d : DataMem) (tb : BitVec 64) : Prop :=
  ∀ w ∈ startTlsWords, Mapped d (blockOf tb (addrOf w.1)) w.2 ∧ NoWrap (blockOf tb (addrOf w.1)) w.2

/-- The frames of a worker's start below its entry's RSP `sp`, a bound: the deepest is `sp - 552`. `thread_start`'s
frame reaches `sp - 80`, the shim's (called at 68) `sp - 248`, the spawn hooks' `sp - 360` and their callees
(`register`, `SpawnHooks::drop`, `drop_glue` of the hooks' slice) `sp - 424`; the loop head's `sp - 376`,
`OnceLock::initialize` (247) `sp - 424`, futex `Once::call` (`initialize`'s 16: six pushes and `subq $56`) `sp - 536`
and the `call_once_force` closure it calls (`pushq %rax`) `sp - 552`. The deepest library call is `Once::call`'s
futex `syscall`, at RSP `sp - 536`. -/
def startFrames : Nat := 2048

/-- **The stack a worker's start uses** below its entry's RSP: `startFrames` and, below the deepest frame, the
library calls' scratch `rt.budget`. -/
def startDepth (rt : Runtime) : Nat := startFrames + rt.budget

/-- **The start's stack is the thread's** (with `L`): the `startDepth rt` bytes below `sp` and the return address
are in `L.stack i`. Discharged at the pool's setup: `pthread_create` starts the thread at the top of its stack. -/
def StartStackIn (L : PoolLayout) (i : Nat) (rt : Runtime) (sp : BitVec 64) : Prop :=
  ∀ q, InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q → InRange (L.stack i).1 (L.stack i).2 q

/-- **The start's stack is mapped** in `d`: the `startDepth rt` bytes below `sp` and the return address, not
wrapping, and `sp` 8 modulo 16 (System V, at a function's entry). -/
structure StartStack (d : DataMem) (rt : Runtime) (sp : BitVec 64) : Prop where
  mapped : Mapped d (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)
  noWrap : NoWrap (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)
  align : sp.toNat % 16 = 8

/-- The bytes of a thread's name that `thread_start` copies: at most 15, the name's length `nl` less its `NUL`. -/
def nameCopy (nl : Nat) : Nat := min (nl - 1) 15

/-- **The handle's `Thread`** in `d`, which `thread_start` reads: of the `ArcInner` at `tp` (its count, weak count,
id, name and the name's length, 40 bytes, not wrapping) the count and the `Thread`'s words at `tp + 16` mapped (the
weak count is never read, and the others may change it), the name `np` (a `CString`: its length `nl` counts the
`NUL`), whose first `nameCopy nl` bytes are mapped, and `tp` is 8-aligned (an `ArcInner`'s alignment: the count's
`lock incq` and `lock decq` read it in one piece) and not `0`: `tp` is the heap pointer of the `Arc<Inner>` of a
live `Thread` handle, a `NonNull` that `spawn_unchecked_`'s `Arc::new` made (an allocation that succeeded), so the
pool's setup discharges it with the rest of `StartHandle`. The loop head reads the handle back as an
`Option<Thread>` (`OnceLock::initialize`'s closure), whose `None` is `0`. The pool names its workers
(`parallel-{id}`). -/
structure StartHandle (d : DataMem) (tp np : BitVec 64) (nl : Nat) : Prop where
  cnt : Mapped d tp 8
  words : Mapped d (tp + 16#64) 24
  arcNoWrap : NoWrap tp 40
  align : tp.toNat % 8 = 0
  nz : tp ≠ 0
  name : WordAt d (tp + 24#64) 8 np.toNat
  len : WordAt d (tp + 32#64) 8 nl
  pos : 1 ≤ nl
  bytes : Mapped d np (nameCopy nl)
  bytesNoWrap : NoWrap np (nameCopy nl)

/-- **The worker's record** in `d`, as the pool's setup made it: the workers' array at `p` is longer than `num`, the
record's `Once` word is futex `Once`'s INCOMPLETE (`3`; the pool makes the records fresh and only this worker
initialises its own) and its handle word is mapped. -/
structure StartRecord (d : DataMem) (p wp : BitVec 64) (num : Nat) : Prop where
  len : ∃ n, WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 n ∧ num < n
  once : WordAt d (onceAddr wp num) 4 3
  handle : Mapped d (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8
  /-- The pool's two words of the workers' array (at `p + 576`) do not wrap: a part of the `Pool`'s block, which
  does not wrap at the pool's setup (`NoWrap p poolBytes`, `StartRecord.poolNoWrap_of`). -/
  poolNoWrap : NoWrap (p + BitVec.ofNat 64 poolWorkers) 16
  /-- The worker's record's handle and `Once` words (12 bytes) do not wrap: a part of the records' block, which does
  not wrap at the pool's setup (`NoWrap wp (workerBytes * T)`, `num < T`, `StartRecord.noWrap_of`). -/
  noWrap : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12

/-- `StartRecord.poolNoWrap` from the setup's `NoWrap p poolBytes`. -/
theorem StartRecord.poolNoWrap_of {p : BitVec 64} (h : NoWrap p poolBytes) :
    NoWrap (p + BitVec.ofNat 64 poolWorkers) 16 := by
  unfold NoWrap poolBytes poolWorkers at *
  bv_omega

/-- `StartRecord.noWrap` from the setup's `NoWrap wp (workerBytes * T)`, the worker's number below `T`. -/
theorem StartRecord.noWrap_of {wp : BitVec 64} {T num : Nat} (h : NoWrap wp (workerBytes * T)) (hn : num < T) :
    NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12 := by
  unfold NoWrap workerBytes workerThread at *
  bv_omega

/-- **How a worker's start ends**, at the state `st` (the thread's state on its view); `lib` the C library's places,
`sp` its RSP at `thread_start`'s entry, `tb` its block of thread-local storage, `p` the pool, `wp` the workers'
array, `t` its handle, `x0` the handle's strong count at the start, `num` its number. -/
inductive StartEnd [Host] (lib : Int64 → Prop) (sp tb p wp t : BitVec 64) (x0 num : Nat) (st : MachineState) : Prop
  | refused (at_ : Spawn.StartRefused st)
  | fatal (at_ : FatalStop lib st)
  | alloc (at_ : st.pc = Kraken.label! handleAllocErrorLabel)
  | ready {k : Nat} (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k)
      (at_ : st.pc = Host.addrOf (k + 51)) (rsp : rspOf st.data = sp - 376#64) (pool : reg st.data .r14 = p)
      (r13 : reg st.data .r13 = 0#64)
      (id : WordAt st.data.dmem (blockOf tb (addrOf workerIdDtpoffLabel)) 8 num)
      (inTask : WordAt st.data.dmem (blockOf tb (addrOf inTaskDtpoffLabel)) 1 1)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (t + 16#64).toNat)
      (entry : WordAt st.data.dmem (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 t.toNat)
      (once : WordAt st.data.dmem (onceAddr wp num) 4 0)
      (count : ∃ c ≤ x0, WordAt st.data.dmem t 8 (c + 2))
      (dtors : ¬ WordAt st.data.dmem (addrOf dtorsKeyLabel) 8 0)
      (rbx : reg st.data .rbx = (Kraken.label! "syscall").toBitVec)
      (rbp : reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec)
      (df : st.data.df = false)
      (w16 : WordAt st.data.dmem (sp - 376#64 + 16#64) 8 (blockOf tb (addrOf currentDtpoffLabel)).toNat)
      (w56 : WordAt st.data.dmem (sp - 376#64 + 56#64) 8 (3 * num % 2 ^ 64))

/-- **The runtime's GOT slots that a worker's start reads**, beside `threadSyms`' (`ThreadImage`'s), which are not in
`threadSyms`: `syscall` (the loop head's 48, `Once::call`'s futex calls), `memcpy` (`thread_start` 49), `free`
(`thread_start` 66, the shim, the hooks, `SpawnHooks`' drop and the boxed closures' drop), `__cxa_thread_atexit_impl`
(`register`'s test and tail call) and `__tls_get_addr` (the `__tls_get_addr@PLT` stub's jump, from `thread_start` 14,
the hooks and the loop head). -/
def startRtSyms : List Label := ["syscall", "memcpy", "free", "__cxa_thread_atexit_impl", "__tls_get_addr"]

/-- **The image's words that the start reads**: the GOT slots of the functions it calls, the worker closure's vtable
(its 32 bytes: the size word `thread_start` reads at 69 and the `call_once` slot at 24), the handle closure's vtable
slot and the `tls_index`es' 16 bytes. The GOT slots, by function of the start (`startCodes`, the loop head):

- `thread_start`: `pthread_setspecific` (29, 93), `memcpy` (49), `pthread_self` (53), `pthread_setname_np` (56),
  `free` (66, 72), `__tls_get_addr` (the stub at 14);
- `LazyKey::lazy_init`: `pthread_key_create`, `pthread_key_delete`;
- the shim, `SpawnHooks`' drop, the boxed closures' drop: `free`;
- the hooks: `free`, `__tls_get_addr`;
- `register`: `pthread_setspecific`, `__cxa_thread_atexit_impl`, `__tls_get_addr`;
- the loop head: `pthread_setspecific`, `__errno_location`, `syscall`, `__tls_get_addr`;
- `Once::call`: `__errno_location`, `syscall`.

That is `threadSyms` (`ThreadImage`'s words) and `startRtSyms`. Last, std's `DTORS` key's destructor word at
`DTORS + 8`, which `lazy_init` reads (5, 14) and passes to `pthread_key_create`: std's `LazyKey`'s destructor is
written only by its static initializer (in `.data`, never at run time), so it is an image word like the others. -/
def StartImage [Kraken.Labels] (q : BitVec 64) : Prop :=
  (∃ l ∈ threadSyms, InRange (gotAddr l) 8 q) ∨ (∃ l ∈ startRtSyms, InRange (gotAddr l) 8 q) ∨
    InRange (addrOf startVtableLabel) 32 q ∨
    InRange (addrOf handleVtableLabel + 32#64) 8 q ∨ (∃ l ∈ threadTlsIndexes, InRange (addrOf l) 16 q) ∨
    InRange (addrOf dtorsKeyLabel + 8#64) 8 q

/-- **The bytes the other threads keep while thread `i` starts**: its stack and its block of thread-local storage
(`L`'s), the closure's 56 bytes at `dp`, the pool's workers' array and its length (at `p`), the worker's record (its
handle's word and its `Once` word), the handle's id, name and length (at `tp + 16`) and the name's copied bytes (`np`,
`nameCopy nl`), and the image's words the start reads (`StartImage`). At the pool's setup the handle's words are kept
because a `Thread`'s id and name never change, and the image's because it is read-only to every thread: the GOT after
RELRO, the vtables in `.data.rel.ro`. The closure's data stays kept through the whole start: `thread_start` frees it
only at 72, after the call through the vtable at 68 returns, and that call is the pool's loop, which does not return
before the start's end. The name is never freed by the start. The box is not here: the start frees it at 66, and then
its bytes may be another thread's. The others keep it only while it is live (`BoxOn`, `BoxLive`). -/
def StartKept [Kraken.Labels] (L : PoolLayout) (i : Nat) (_box tp dp p wp np : BitVec 64) (nl num : Nat)
    (q : BitVec 64) : Prop :=
  InRange (L.stack i).1 (L.stack i).2 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨ InRange dp 56 q ∨
    InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∨
    InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q ∨ InRange (onceAddr wp num) 4 q ∨
    InRange (tp + 16#64) 24 q ∨ InRange np (nameCopy nl) q ∨ StartImage q

/-- **The bytes the others keep while the box is live** (`BoxLive`): `StartKept` and the box's 24 bytes at `box`. The
start's stages before the free run within a rely that keeps them (`StartKept`'s rely and `BoxOn`). -/
def StartKeptB [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat)
    (q : BitVec 64) : Prop :=
  InRange (L.stack i).1 (L.stack i).2 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨ InRange box 24 q ∨ InRange dp 56 q ∨
    InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∨
    InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q ∨ InRange (onceAddr wp num) 4 q ∨
    InRange (tp + 16#64) 24 q ∨ InRange np (nameCopy nl) q ∨ StartImage q

/-- The bytes the others keep are kept while the box is live. -/
theorem StartKept.toB [Kraken.Labels] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    {q : BitVec 64} (h : StartKept L i box tp dp p wp np nl num q) : StartKeptB L i box tp dp p wp np nl num q :=
  h.imp_right (·.imp_right .inr)

/-- **The bytes thread `i`'s start writes** (its own steps, and its library calls' footprints): its stack and its
block of thread-local storage, the box (which it frees), the handle's count at `tp`, the worker's record (handle and
`Once` word, `OnceLock::initialize`), std's `DTORS` key (`lazy_init`'s `lock cmpxchg`) and its `errno` word (`L`'s,
`L.errnoOff` from its block: the TLS call, `pthread_setspecific` and `__cxa_thread_atexit_impl` may write it). -/
def StartWr [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp wp : BitVec 64) (num : Nat) (q : BitVec 64) : Prop :=
  InRange (L.stack i).1 (L.stack i).2 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨ InRange box 24 q ∨ InRange tp 8 q ∨
    InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q ∨ InRange (onceAddr wp num) 4 q ∨
    InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q

/-- **The bytes thread `i`'s start reads**: those the others keep while the box is live (`StartKeptB`, the box being in
`StartWr` too) and those it writes (`StartWr`: the
handle's count and std's `DTORS` key, which the others may change, are read in one piece). Every step of the start
reads within it (`ReadOn`), which tells the other threads which of their bytes the start may read. -/
def StartRd [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat)
    (q : BitVec 64) : Prop :=
  StartKeptB L i box tp dp p wp np nl num q ∨ StartWr L i box tp wp num q

/-- **The start's bytes off its stack**: those of `StartKeptB` and `StartWr` that are not the stack's: its block of
thread-local storage and its `errno` word, the box, the closure's data, the workers' array and the record's words,
the handle's `ArcInner` and name, the image's words and std's `DTORS` key. -/
def StartOff [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat)
    (q : BitVec 64) : Prop :=
  InRange (L.tls i).1 (L.tls i).2 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange box 24 q ∨
    InRange dp 56 q ∨ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∨
    InRange (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 8 q ∨ InRange (onceAddr wp num) 4 q ∨
    InRange tp 40 q ∨ InRange np (nameCopy nl) q ∨ StartImage q ∨ InRange (addrOf dtorsKeyLabel) 8 q

/-- **The start's bytes off its stack are apart from its stack's region** (`StartOff`): each lies outside the
`startDepth rt` bytes below `sp` and the return address (the box, the records and the handle are on the heap, in
`.bss` or the image, the block of thread-local storage the loader's; the stack is `pthread`'s mapping), so the
start's frames write none of them. Discharged at the pool's setup. -/
def StartStackApart [Kraken.Labels] (L : PoolLayout) (i : Nat) (rt : Runtime) (sp box tp dp p wp np : BitVec 64)
    (nl num : Nat) : Prop :=
  ∀ q, StartOff L i box tp dp p wp np nl num q →
    ¬ InRange (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) q

/-- **The handle's count is apart from the bytes the others keep while the box is live** (`StartKeptB`): its 8 bytes
at `tp` are none of them (the `ArcInner` and the box are their own heap blocks; its words at `tp + 16`, which
`StartKeptB` holds, are other bytes of that
block), so the count's `lock incq`/`lock decq` change no kept byte. Discharged at the pool's setup. -/
def StartCountApart [Kraken.Labels] (L : PoolLayout) (i : Nat) (box tp dp p wp np : BitVec 64) (nl num : Nat) :
    Prop :=
  ∀ q, InRange tp 8 q → ¬ StartKeptB L i box tp dp p wp np nl num q

/-- **The box is apart from the kept objects that `StartWordsApart.reads` does not cover**: its 24 bytes are none of
the closure's 56 at `dp`, the pool's workers' array and its length, the name's copied bytes and the image's words
(`StartImage`). The start frees the box at 66 and carries these objects past the free. The box's apartness from the
stored words is `StartWordsApart.reads`, from the stack `StartStackApart`. Discharged at the pool's setup: the box is
its own heap block. -/
def StartBoxApart [Kraken.Labels] (box dp p np : BitVec 64) (nl : Nat) : Prop :=
  ∀ q, InRange box 24 q → ¬ InRange dp 56 q ∧ ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
    ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q

/-- The thread-local words of a worker's start that are cells of the image's thread-locals (`setupImage.locals`,
`ImageLink.cellsApart`): `SPAWN_HOOKS` (16 bytes there; the start touches its first 9), `WORKER_ID` and `IN_TASK`. -/
def startTlsCells : List (Label × Nat) :=
  [(spawnHooksDtpoffLabel, 16), (workerIdDtpoffLabel, 8), (inTaskDtpoffLabel, 1)]

/-- std's thread-locals that a worker's start writes and that are not cells of the image's thread-locals
(`setupImage.locals` has neither; `TCB-runtime.md` counts `CURRENT` as the runtime's): `CURRENT` and `ID`. -/
def startTlsStd : List (Label × Nat) := [(currentDtpoffLabel, 8), (startIdDtpoffLabel, 8)]

/-- **The words a worker's start stores, by block**: its thread-local words (`startTlsWords` at its block `tb`), the
worker's record (its handle's word and its `Once` word), std's `DTORS` key, the thread's `errno` word (`L`'s; the
library's calls write it), and the handle's `ArcInner` (its count, and the words at `tp + 16`, which it only reads). -/
def startBlocks [Kraken.Labels] (L : PoolLayout) (i : Nat) (tb tp wp : BitVec 64) (num : Nat) :
    List (List (BitVec 64 × Nat)) :=
  [startTlsWords.map (fun w ↦ (blockOf tb (addrOf w.1), w.2)),
    [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)],
    [(addrOf dtorsKeyLabel, 8)], [((L.tb i) + L.errnoOff, 4)], [(tp, 40)]]

/-- **The words a worker's start stores are apart from the other bytes it uses** (an internal premise of `StartSafe`,
discharged at the pool's setup, row-checked clause by clause as `StartStackApart`):

- `cells`: two different thread-local cells of `startTlsCells` at the block `tb` are apart. This is
  `ImageLink.cellsApart` of the image the pool's setup runs with (`startTlsCells ⊆ setupImage.locals`), at the
  worker's block instead of the dispatcher's: `InRange` is translation-invariant, so the one fact gives it at every
  block (`Start.cells_of_imageLink`, `Start/WordsApart.lean`).
- `std`: `CURRENT` and `ID` (`startTlsStd`, not among the image's cells) are apart from each other thread-local word
  of `startTlsWords`, in the same form as `cellsApart`.
- `blocks`: a region of one block of `startBlocks` is apart from every region of a later one; `reads`: each is apart
  from the box's 24 bytes, the closure's 56, the pool's workers' array and its length, the name's copied bytes and
  the image's words (`StartImage`). They are different objects (the heap blocks, `.bss`, the loaded image, the
  program's and glibc's thread-local storage: the `errno` word's offset `L.errnoOff` and the `@DTPOFF` offsets are
  the layout's, not constants, so their apartness is this premise). Within one block the regions are apart from
  their offsets (the record's handle word at `workerBytes * num`, its `Once` word 8 further; the count at `tp`, the
  words at `tp + 16`), which is proved, not assumed (`Start/WordsApart.lean`). -/
structure StartWordsApart [Kraken.Labels] (L : PoolLayout) (i : Nat) (tb box tp dp p wp np : BitVec 64)
    (nl num : Nat) : Prop where
  cells : ∀ a ∈ startTlsCells, ∀ b ∈ startTlsCells, a ≠ b →
    ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q
  std : ∀ a ∈ startTlsStd, ∀ b ∈ startTlsWords, a ≠ b →
    ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q
  blocks : (startBlocks L i tb tp wp num).Pairwise fun x y ↦
    ∀ r ∈ x, ∀ r' ∈ y, ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q
  reads : ∀ x ∈ startBlocks L i tb tp wp num, ∀ r ∈ x, ∀ q, InRange r.1 r.2 q →
    ¬ InRange box 24 q ∧ ¬ InRange dp 56 q ∧ ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
    ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q

/-- The thread-local words the start stores are apart from std's `DTORS` key (`StartWordsApart.blocks`). -/
theorem StartWordsApart.tls_dtors [Kraken.Labels] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64}
    {nl num : Nat} (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange (addrOf dtorsKeyLabel) 8 q := by
  have hb := hw.blocks
  unfold startBlocks at hb
  exact fun w hw' q hq ↦ (List.pairwise_cons.1 hb).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    _ (List.mem_map_of_mem hw') _ List.mem_cons_self q hq

/-- **`X` holds all or none of std's `DTORS` word's 8 bytes.** A write to part of the word could make a zero key
nonzero on one side only, so no rely that keeps a set key could hold after it. -/
def DtorsWhole [Kraken.Labels] (X : BitVec 64 → Prop) : Prop :=
  (∀ q, InRange (addrOf dtorsKeyLabel) 8 q → X q) ∨ ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → ¬ X q

/-- A write set apart from `DTORS` holds none of its bytes. -/
theorem DtorsWhole.apart [Kraken.Labels] {X : BitVec 64 → Prop}
    (h : ∀ q, X q → ¬ InRange (addrOf dtorsKeyLabel) 8 q) : DtorsWhole X :=
  .inr fun q hq hX ↦ h q hX hq

/-- The empty write set holds none of `DTORS`' bytes. -/
theorem DtorsWhole.none [Kraken.Labels] : DtorsWhole fun _ ↦ False := .inr fun _ _ h ↦ h

/-- **What the start's proof asks of the rely `R`**: reflexive and transitive; it keeps the bytes `K`; it keeps
std's `DTORS` key once it is set (another thread's `lazy_init` sets it only from `0`); it holds after writes of the
thread to bytes `X` of `W` alone, the same on both sides, `X` holding all or none of `DTORS`' bytes (`DtorsWhole`; as
`drain`'s `Rely.wr`, for each step's `X`: a segment's frame, a word); and it ignores the bytes that the library owns
(`Lg`'s states); and it keeps std's `DTORS` key and the handle's count at `tp`, the two words the start reads that it
does not keep, mapped (`DTORS` is in `.bss`; the count's `ArcInner` is live while this thread holds a reference). A
premise of `StartSafe`, to be discharged at the pool's setup, where the workers are spawned. -/
structure StartHyp [Kraken.Labels] {G : Type} (Call : LibCalls G) (Lg : G → Prop) (R : DataMem → DataMem → Prop)
    (tp : BitVec 64) (K W : BitVec 64 → Prop) : Prop where
  refl : ∀ d, R d d
  trans : ∀ a b c, R a b → R b c → R a c
  keep : ∀ d d', R d d' → ∀ q, K q → d'.get? q = d.get? q
  dtors : ∀ d d', R d d' → ¬ WordAt d (addrOf dtorsKeyLabel) 8 0 → ¬ WordAt d' (addrOf dtorsKeyLabel) 8 0
  wr : ∀ X : BitVec 64 → Prop, (∀ q, X q → W q) → DtorsWhole X → ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ X →
    SameOutside d₂ e₂ X → (∀ q, X q → e₂.get? q = e₁.get? q) → R e₁ e₂
  lib : ∀ g d₁ d₂ d₃, Lg g → R d₁ d₂ → (∀ q, ¬ Call.own g q → d₃.get? q = d₂.get? q) → R d₁ d₃
  mapped : ∀ d d', R d d' → ∀ q, InRange (addrOf dtorsKeyLabel) 8 q ∨ InRange tp 8 q → (d.get? q).isSome →
    (d'.get? q).isSome

/-- **A place of a worker's start** (`Start/Places.lean`): a place of the C library (a call's entry), a directive of
one of the start's functions (`CodePc`: `startCodes`), or of the pool loop's head before the first generation load
(`HeadPath`). -/
def StartPlace [Host] (lib : Int64 → Prop) (pc : Int64) : Prop :=
  lib pc ∨ CodePc pc ∨
    ∃ k j, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k ∧ HeadPath j ∧ pc = Host.addrOf (k + j)

/-- `thread_start`'s entry, where `pthread_create` starts a worker. -/
def threadStartLabel : Label :=
  "_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start"

/-- **A worker's box is live at the state `st`** (`sp` its RSP at `thread_start`'s entry): the worker has not yet
freed it at 66. This reads only `st`'s `pc` and RSP. It holds at `thread_start`'s entry, at `thread_start`'s directives
up to 66 and from 83 to 97 (the id's store and the path that registers `DTORS`, between 20 and 35), at `lazy_init`'s
directives, and at a
place off the start's functions (`CodePc`: a library's entry) or at the stub `__tls_get_addr@PLT` (one of the start's
functions, `startCodes`), with RSP in the 160 bytes below `sp`. The start's calls of the library (and of the stub)
before the free enter at RSP `sp - 80` (from `thread_start`) or `sp - 128` (from `lazy_init`); those after it, at RSP
`sp - 368` or lower (the spawn hooks, the loop head, `Once::call`). -/
def BoxLive [Host] (sp : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Kraken.label! threadStartLabel ∨
    (∃ k j, Placed ProverX64V3Clmul.Runtime.ThreadStart.code k ∧ (j ≤ 66 ∨ (83 ≤ j ∧ j ≤ 97)) ∧
      st.pc = Host.addrOf (k + j)) ∨
    (∃ k j, Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code k ∧
      j < ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code.length ∧ st.pc = Host.addrOf (k + j)) ∨
    ((¬ CodePc st.pc ∨ st.pc = Kraken.label! "__tls_get_addr@PLT") ∧ InRange (sp - 160#64) 160 (rspOf st.data))

/-- **What holds of the view at every place of a worker's start**: the image's words (`ThreadImage`, and the GOT
slots of `startRtSyms`), the start's stack and thread-locals mapped (`StartStack`, `StartTls`), the handle
(`StartHandle`), the workers' array at `p`, std's `DTORS` key mapped (in `.bss`; its loads at 24 and 86 read it), and
the GOT slots of `threadSyms` and `startRtSyms` not wrapping. That last fact is about addresses only. It is a setup
obligation: the pool's setup has it as premises, `PoolSlots` for the five `workerLibcSyms`, `OnceErrnoSlot` for
`__errno_location` and the runtime's `GotSlots` for `startRtSyms` (`Statement/Runtime/Setup.lean`, `Once.lean`); no
alignment fact gives it. And `DTORS`' destructor word at `DTORS + 8` mapped (an image word, `StartImage`, which
`lazy_init` reads). -/
structure StartCommon [Host] (rt : Runtime) (sp tb tp p wp np : BitVec 64) (nl : Nat) (d : DataMem) : Prop where
  image : ThreadImage d
  rtGot : ∀ l ∈ startRtSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  roMapped : (∀ l ∈ threadTlsIndexes, Mapped d (addrOf l) 16 ∧ NoWrap (addrOf l) 16) ∧
    Mapped d (addrOf startVtableLabel) 32 ∧ NoWrap (addrOf startVtableLabel) 32
  stack : StartStack d rt sp
  tlsMap : StartTls d tb
  handle : StartHandle d tp np nl
  workers : WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  dtors : Mapped d (addrOf dtorsKeyLabel) 8
  gotNoWrap : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8
  /-- The handle closure's vtable slot (`ThreadImage`'s word at `handleVtableLabel + 32`, read by `Once::call`'s call
  of the closure at 76) does not wrap. About addresses only, like `gotNoWrap`; the pool's setup has it
  (`Statement/Runtime/Setup.lean`). -/
  vtNoWrap : NoWrap (addrOf handleVtableLabel + 32#64) 8
  dtorsFn : Mapped d (addrOf dtorsKeyLabel + 8#64) 8

/-- **A worker in its start, at the place of stage `j`** (the state `st`, its view `d`): what holds of a worker
there, place by place, so that a worker caught mid-start (at an opening of the pool) is described and `StartSafe`
goes on from it. `sp` is RSP at `thread_start`'s entry, `tb` the thread's block of thread-local storage, `box`, `tp`,
`dp`, `p`, `wp`, `np`, `num`, `nl` as `StartSafe`'s; `c` is the count's references that the other threads hold (the
handle's strong count on `d` is the thread's own references plus `c`). One constructor for each place the start's
proof passes through (`start_safe`'s invariant), its stage `j` growing along the start:

The kept bytes' facts are stated on the state's own memory `st.data.dmem` (the rely keeps them, so the view has them
too; at a worker caught on its view, `st` is `view t.st d` and its memory is `d`), the count on the view `d`. Every
stage has `StartCommon`; the stages so far:

- `entry` (stage `0`): `thread_start`'s entry, RSP `sp`, RDI the box, DF clear (the ABI), with the box
  (`StartBox`), the thread-locals of a new thread (`FreshTls`), the worker's record as the pool made it
  (`StartRecord`) and the count `1 + c` (the box's reference);
- `at8` (stage `1`): after `thread_start`'s prologue, at its directive 8 (the box's first load), its frame the 88
  bytes at `sp - 80` (RSP 8 above it, RBP 72 above it), RDI still the box, DF clear, the rest as at `entry`;
- `at14` (stage `2`): after the handle's `lock incq`, at the call of `__tls_get_addr` (14), RBX the box, R15 the
  handle, RDI `CURRENT`'s `tls_index`, the count `2 + c` (the thread's reference for `CURRENT` taken), the rest as at
  `at8`;
- `at15` (stage `3`): back from `__tls_get_addr`, at `CURRENT`'s test (15), RAX the thread's block `tb`, the rest as at
  `at14`;
- `at85` (stage `4`): at the id's store (85, `ID` still `0`), R14 the block, RAX `ID`'s address, the rest as at
  `at15`;
- `at86` (stage `5`): after the id's store, at `DTORS`' load (86), of the fresh thread-locals `SPAWN_HOOKS` only
  (`HooksTls`), the rest as at `at85` but RAX;
- `at87` (stage `6`): after `DTORS`' load (87), RDI the key it read, which the view `d` holds in `DTORS` (the key at
  this moment: another thread may set a `DTORS` that was `0`, and keeps one that is set, `StartHyp.dtors`), the rest
  as at `at86`;
- `at90` (stage `7`): `DTORS` read as `0`, at the call of `LazyKey::lazy_init` (90), the rest as at `at86`;
- `at30` (stage `8`): back from `pthread_setspecific` (30, its result in EAX), the rest as at `at86`, the facts on the
  view the call returned to, and `DTORS` set on the view (the key the call was given; the others keep a set key,
  `StartHyp.dtors`, so every later stage has it too);
- `at94` (stage `8` too): as `at30`, back from the `pthread_setspecific` at 93 that follows `lazy_init` (94), the key
  the one `DTORS` holds;
- `at35` (stage `9`): `pthread_setspecific` succeeded, at `CURRENT`'s store (35), R15 the handle's `Thread` (`tp + 16`),
  RAX `CURRENT`'s address, the rest as at `at30`;
- `at40` (stage `10`): `CURRENT` holds the handle's `Thread` (`tp + 16`; every later stage has it, for
  `StartEnd.ready`), at the name's length's load (40), R15 the handle `tp`, RSI its name `np`, not `0`, the rest as
  at `at35` but RAX;
- `at49` (stage `11`): at the call of `memcpy` (49), RDI the frame's buffer (`sp - 56`, its 16 bytes cleared, so its
  last byte, which the at most 15 copied bytes do not reach, is `0`), RSI the name `np`, RDX the bytes to copy
  (`nameCopy nl`), the rest as at `at40`;
- `at53` (stage `12`): the name copied, or empty, at the call of `pthread_self` (53), the buffer copied to the frame at
  `sp - 72` (its last byte `0`: the name there ends within its 16 bytes), the rest as at `at40` but RSI;
- `at56` (stage `13`): at the call of `pthread_setname_np` (56), RSI the name's copy at `sp - 72`, the rest as at
  `at53`;
- `at58` (stage `14`): the thread named, or without a name, at the box's load (58), R15 the handle, the rest as at
  `at40` but RSI;
- `atFree` (stage `15`): at `free`'s entry, called at 66 to free the box (RDI and RBX the box, RSP `sp - 80`, the
  return address 67), the thread's reference for `CURRENT` alone left (the count `1 + c`), R14 the closure's data `dp`
  and R12 its vtable, both read from the box, the rest as at `at58`;
- `at67` (stage `16`): back from `free` at 67, the box freed: of the box's facts the closure's data alone
  (`StartClosure`), RSP and RBP as at `at58`, R12, R14 and R15 as at `atFree`, the rest as at `atFree`;
- `atShim` (stage `17`): called through the closure's vtable at 68, at the entry of the worker closure's `call_once`
  shim (placed at `ks`), RSP `sp - 80` (the return address 69 pushed), RDI the closure's data `dp`, the rest as at
  `at67` but the registers;
- `atHooks` (stage `18`): at the shim's call of the spawn hooks (its directive 23), its frame the 176 bytes at
  `sp - 248` (RSP its base), the closure's 56 bytes copied into the frame at `sp - 248 + 64` (`StartClosure` of
  the copy, which the hooks and the pool's loop read), RDI the copy, the rest as at `atShim` but the closure's data;
- `atHkReg` (stage `19`): in the spawn hooks (placed at `kh`, called from the shim's 23, the return address the shim's
  24 at `sp - 256`), at the call of `register` (91) for `SPAWN_HOOKS` of a new thread (its state byte `1`), the hooks'
  frame the 112 bytes at `sp - 360` (RSP its base), RDI and R14 `SPAWN_HOOKS`' word in the block, R15 the closure's
  hooks (`0`), RBX the copy, the rest as at `atHooks`;
- `atHk92` (stage `20`): back from `register` in the spawn hooks (92, `SPAWN_HOOKS`' state byte still `1`), the rest
  as at `atHkReg` but RDI;
- `atSh24` (stage `21`): back from the spawn hooks in the shim (24), RSP `sp - 248` (the shim's frame's base), the
  copy of the closure (`StartClosure`), the rest as at `atHooks` but the registers and `SPAWN_HOOKS` (the hooks set
  it);
- `atHd11` (stage `22`): in the pool's loop (placed at `kl`, called from the shim's 26), at its call of
  `__tls_get_addr` (11), its frame the 128 bytes at `sp - 376` (RSP its base), R14 the pool `p`, RBX the worker's
  number `num`, RDI `WORKER_ID`'s `tls_index`, the rest as at `atSh24` but the closure's copy;
- `atHd12` (stage `23`): back from `__tls_get_addr` in the loop head (12), RAX the thread's block `tb`, the rest as
  at `atHd11` but RDI. -/
inductive StartAt [Host] (rt : Runtime) (sp tb box tp dp p wp np : BitVec 64) (num nl c : Nat) :
    Nat → MachineState → DataMem → Prop
  | entry {st : MachineState} {d : DataMem} (common : StartCommon rt sp tb tp p wp np nl st.data.dmem)
      (pc : st.pc = Kraken.label! threadStartLabel) (rsp : rspOf st.data = sp) (rdi : reg st.data .rdi = box)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (tls : FreshTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 0 st d
  | at8 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 8))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rdi : reg st.data .rdi = box) (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num)
      (tls : FreshTls st.data.dmem tb) (record : StartRecord st.data.dmem p wp num)
      (count : WordAt d tp 8 (1 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 1 st d
  | at14 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 14))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r15 : reg st.data .r15 = tp)
      (rdi : reg st.data .rdi = addrOf currentTlsIndexLabel) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (tls : FreshTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 2 st d
  | at15 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 15))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r15 : reg st.data .r15 = tp) (rax : reg st.data .rax = tb)
      (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (tls : FreshTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 3 st d
  | at85 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 85))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (rax : reg st.data .rax = blockOf tb (addrOf startIdDtpoffLabel)) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (tls : FreshTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 4 st d
  | at86 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 86))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 5 st d
  | at87 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 87))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num)
      (key : WordAt d (addrOf dtorsKeyLabel) 8 (reg st.data .rdi).toNat) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 6 st d
  | at90 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 90))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c)) :
      StartAt rt sp tb box tp dp p wp np num nl c 7 st d
  | at30 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 30))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 8 st d
  | at94 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 94))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 8 st d
  | at35 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 35))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp + 16#64)
      (rax : reg st.data .rax = blockOf tb (addrOf currentDtpoffLabel)) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 9 st d
  | at40 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 40))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (rsi : reg st.data .rsi = np) (named : np ≠ 0#64) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 10 st d
  | at49 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 49))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (rdi : reg st.data .rdi = sp - 80#64 + 24#64) (rsi : reg st.data .rsi = np)
      (rdx : reg st.data .rdx = BitVec.ofNat 64 (nameCopy nl)) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) (nul : st.data.dmem.get? (sp - 80#64 + 39#64) = some 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 11 st d
  | at53 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 53))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) (nul : st.data.dmem.get? (sp - 80#64 + 23#64) = some 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 12 st d
  | at56 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 56))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (rsi : reg st.data .rsi = sp - 80#64 + 8#64) (df : st.data.df = false)
      (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) (nul : st.data.dmem.get? (sp - 80#64 + 23#64) = some 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 13 st d
  | at58 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 58))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (rbx : reg st.data .rbx = box) (r14 : reg st.data .r14 = tb) (r15 : reg st.data .r15 = tp)
      (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (2 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 14 st d
  | atFree {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Kraken.label! glibcAlloc.free)
      (ret : retOf st.data = Host.addrOf (k + 67)) (rsp : rspOf st.data = sp - 80#64)
      (rbp : reg st.data .rbp = sp - 80#64 + 72#64) (rbx : reg st.data .rbx = box) (rdi : reg st.data .rdi = box)
      (r12 : reg st.data .r12 = (addrOf startVtableLabel)) (r14 : reg st.data .r14 = dp)
      (r15 : reg st.data .r15 = tp) (df : st.data.df = false) (boxW : StartBox st.data.dmem box tp dp p num)
      (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 15 st d
  | at67 {st : MachineState} {d : DataMem} {k : Nat} (code : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (k + 67))
      (rsp : rspOf st.data = sp - 80#64 + 8#64) (rbp : reg st.data .rbp = sp - 80#64 + 72#64)
      (r12 : reg st.data .r12 = (addrOf startVtableLabel)) (r14 : reg st.data .r14 = dp)
      (r15 : reg st.data .r15 = tp) (df : st.data.df = false) (clos : StartClosure st.data.dmem dp p num)
      (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 16 st d
  | atShim {st : MachineState} {d : DataMem} {ks : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (ks + 0))
      (rsp : rspOf st.data = sp - 80#64) (rdi : reg st.data .rdi = dp) (df : st.data.df = false)
      (clos : StartClosure st.data.dmem dp p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 17 st d
  | atHooks {st : MachineState} {d : DataMem} {ks : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (ks + 23))
      (rsp : rspOf st.data = sp - 248#64) (rdi : reg st.data .rdi = sp - 248#64 + 64#64) (df : st.data.df = false)
      (clos : StartClosure st.data.dmem (sp - 248#64 + 64#64) p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 18 st d
  | atHkReg {st : MachineState} {d : DataMem} {ks kh : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
      (hkCode : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (kh + 91))
      (rsp : rspOf st.data = sp - 360#64)
      (ret : Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt st.data.dmem (sp - 256#64) 8).getD 0)) =
        Host.addrOf (ks + 24))
      (rdi : reg st.data .rdi = blockOf tb (addrOf spawnHooksDtpoffLabel))
      (r14 : reg st.data .r14 = blockOf tb (addrOf spawnHooksDtpoffLabel)) (r15 : reg st.data .r15 = 0#64)
      (rbx : reg st.data .rbx = sp - 248#64 + 64#64) (df : st.data.df = false)
      (clos : StartClosure st.data.dmem (sp - 248#64 + 64#64) p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 19 st d
  | atHk92 {st : MachineState} {d : DataMem} {ks kh : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
      (hkCode : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (kh + 92))
      (rsp : rspOf st.data = sp - 360#64)
      (ret : Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt st.data.dmem (sp - 256#64) 8).getD 0)) =
        Host.addrOf (ks + 24))
      (r14 : reg st.data .r14 = blockOf tb (addrOf spawnHooksDtpoffLabel)) (r15 : reg st.data .r15 = 0#64)
      (rbx : reg st.data .rbx = sp - 248#64 + 64#64) (df : st.data.df = false)
      (clos : StartClosure st.data.dmem (sp - 248#64 + 64#64) p num) (hooks : HooksTls st.data.dmem tb)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 20 st d
  | atSh24 {st : MachineState} {d : DataMem} {ks : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (ks + 24))
      (rsp : rspOf st.data = sp - 248#64) (df : st.data.df = false)
      (clos : StartClosure st.data.dmem (sp - 248#64 + 64#64) p num)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 21 st d
  | atHd11 {st : MachineState} {d : DataMem} {kl : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (kl + 11))
      (rsp : rspOf st.data = sp - 376#64) (r14 : reg st.data .r14 = p)
      (rbx : reg st.data .rbx = BitVec.ofNat 64 num)
      (rdi : reg st.data .rdi = addrOf workerIdTlsIndexLabel) (df : st.data.df = false)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 22 st d
  | atHd12 {st : MachineState} {d : DataMem} {kl : Nat}
      (code : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
      (common : StartCommon rt sp tb tp p wp np nl st.data.dmem) (pc : st.pc = Host.addrOf (kl + 12))
      (rsp : rspOf st.data = sp - 376#64) (r14 : reg st.data .r14 = p)
      (rbx : reg st.data .rbx = BitVec.ofNat 64 num) (rax : reg st.data .rax = tb) (df : st.data.df = false)
      (current : WordAt st.data.dmem (blockOf tb (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat)
      (record : StartRecord st.data.dmem p wp num) (count : WordAt d tp 8 (1 + c))
      (dtors : ¬ WordAt d (addrOf dtorsKeyLabel) 8 0) :
      StartAt rt sp tb box tp dp p wp np num nl c 23 st d

/-- **A worker in its start, at one of its places** (`StartAt` of some stage). -/
def StartMid [Host] (rt : Runtime) (sp tb box tp dp p wp np : BitVec 64) (num nl c : Nat) (st : MachineState)
    (d : DataMem) : Prop :=
  ∃ j, StartAt rt sp tb box tp dp p wp np num nl c j st d

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The handle's count, as the other threads hold it**, from `n` up to `M`: `o k` the references the others hold at
`k`, which never grows, changes only at their moves, and by which alone their moves change the count at `tp` (the
thread's own references `v` kept). A premise of `StartSafe` with `o n = x0`, discharged at the pool's setup (the
`JoinHandle`, dropped once). -/
def CountOn (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (tp : BitVec 64) (o : Nat → Nat)
    (n M : Nat) : Prop :=
  ∀ k, n ≤ k → k < M → Lift.Quiet r i F n k → o (k + 1) ≤ o k ∧ (Lift.IS r i k → o (k + 1) = o k) ∧
    (¬ Lift.IS r i k → ∀ v, WordAt ((r.s k).view (arch lib Call Spawn) i) tp 8 (v + o k) →
      WordAt ((r.s (k + 1)).view (arch lib Call Spawn) i) tp 8 (v + o (k + 1)))

/-- **The others keep the box while it is live**, from `n` up to `M`: a move of another thread at `k`, thread `i`
standing where its box is live (`BoxLive`), changes none of the box's 24 bytes on `i`'s view. The guards are
`CountOn`'s. A premise of `StartSafe`, discharged at the pool's setup: a live block of the allocator is its holder's,
and no other thread writes it. -/
def BoxOn (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (sp box : BitVec 64) (n M : Nat) :
    Prop :=
  ∀ k, n ≤ k → k < M → Lift.Quiet r i F n k → ¬ Lift.IS r i k →
    (∃ t, (r.s k).thr i = some t ∧ BoxLive sp t.st) → ∀ q, InRange box 24 q →
      ((r.s (k + 1)).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q

/-- **No library state owns a byte of the box while it is live**, from `n` up to `M`: at a moment where thread `i`
stands where its box is live (`BoxLive`), and at the moment just after a step of `i` from such a place other than
`free`'s entry. A premise of `StartSafe`, discharged at the pool's setup from `AllocCalls`: a live block is not the
allocator's, and only its holder's `free` hands it over. In the start the box is freed only by `thread_start`'s own
call at directive 66 (`callq *free@GOTPCREL(%rip)`, RDI the box); that call's step from `free`'s entry is the one step
excluded. A library call is one step of the model (`LibCallAt`), so no call inside another library function is a step
of `i` at `free`'s entry, and the start's other `free` (directive 72) comes only after the call at 68 returns, which the
pool's loop never does. -/
def BoxNotLib (r : Run (arch lib Call Spawn)) (i : Nat) (sp box : BitVec 64) (n M : Nat) : Prop :=
  ∀ k, n ≤ k → k ≤ M →
    ((∃ t, (r.s k).thr i = some t ∧ BoxLive sp t.st) ∨
      (n < k ∧ ∃ t, (r.s (k - 1)).thr i = some t ∧ BoxLive sp t.st ∧ t.st.pc ≠ Kraken.label! glibcAlloc.free)) →
    ∀ q, InRange box 24 q → ¬ Call.own (r.s k).lib q

/-- **Thread `i`'s start, entered at `n`, up to `M`**: it runs at `M` (`RunsAt`) and stands at a place of the start
(`StartPlace`), or it came to an end of `StartEnd` at some `n'` up to `M`, its steps up to there having kept `F` and
met `Atomic`'s clauses. -/
def StartSafeAt (r : Run (arch lib Call Spawn)) (i n : Nat) (F : BitVec 64 → Prop)
    (sp tb p wp t : BitVec 64) (x0 num M : Nat) : Prop :=
  (DrainWalk.RunsAt r i n (F := F) M ∧ ∃ t', (r.s M).thr i = some t' ∧ StartPlace lib t'.st.pc) ∨
    ∃ n', n ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧ Lift.AtomOn r i n n n' ∧
    ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s n').view (arch lib Call Spawn) i))

variable (lib Call Spawn) in
/-- **The start's statement** (`start_safe`'s shape), the pool's threads at `L`, the runtime's stack budget `rt`, the
library's states from which the thread's calls start `Lg`, the rely `R` of the thread's view and what it writes not `F`:
as `DrainEnds`, it holds of a library that owns none of the threads' own bytes (`OwnApart`, `ThreadsOwn L`), with `L`
tied to the real threads (`ThreadsAt`), the library's calls meeting their contracts at `L`'s `errno` offset and `lib`
the library's text (`LibModel`), and `pthread_create` changing no byte of the caller's (`SpawnOk`; the use parameters
`Lg`, `R`, `F`: `DrainEnds`' comment). In every run, a thread `i` that stands at the run's first moment `0` at a place
of its start (`StartMid`, on its view: its
entry, RSP `sp` and RDI the box `box` there, is one), its stack in `L`'s (`StartStackIn`; its thread-locals are in its
block by `TlsIn` and the labels' `StartTlsFit`), its bytes off the stack apart from the stack's region
(`StartStackApart`), the handle's count apart from
the kept bytes (`StartCountApart`), the box apart from the other objects it keeps (`StartBoxApart`), the words it
stores apart from the other bytes it uses (`StartWordsApart`),
std's `DTORS` key 8-aligned
(the image's alignment, `LinkOk.align` at the pool's setup: its loads read it in one piece), the others holding
`o 0 ≤ x0` of the handle's references (`x0 + 3 < 2 ^ 63`),
the others keeping `R` on its view from `0` to `M` (`KeepOn`; `R` as `StartHyp` asks, keeping `StartKept` and
allowing the thread's writes `StartWr`, which hold no byte of `F`), dropping their references only (`CountOn`) and
keeping the box while it is live (`BoxOn`; no library state owning a byte of it then, `BoxNotLib`), the
library's state in `Lg` at each moment up to `M`, is at `StartSafeAt` at `M`, for every `M` before the first of: a
stop of any thread (`EndStop`, as `Ends`: the state `M` itself may be the first stop) and an end of its start
(`StartEnd`, `ready` among them). So every premise speaks only of the moments from the start to that end; after
`ready` the pool's own statements take over, and `StartSafeAt` at the end carries to every later `M` (its second
case). A worker whose start lies later in a run is covered by the run re-based at its first moment (`Run.after`), its
premises there given by the setup at that moment. -/
def StartSafe (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (Lg : G → Prop)
    (R : DataMem → DataMem → Prop) (F : BitVec 64 → Prop) : Prop :=
  ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
  SpawnOk Call Spawn rt L →
  ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 →
  ∀ i M (t0 : Thr MachineState) (sp box tp dp p wp np : BitVec 64) (x0 num nl : Nat) (o : Nat → Nat),
    (∀ k, k ≤ M → Lg (r.s k).lib) →
    StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num) →
    (∀ q, StartWr L i box tp wp num q → ¬ F q) → x0 + 3 < 2 ^ 63 → (addrOf dtorsKeyLabel).toNat % 8 = 0 →
    (r.s 0).thr i = some t0 → t0.mode = .run →
    StartStackIn L i rt sp → StartTlsFit → StartStackApart L i rt sp box tp dp p wp np nl num →
    StartCountApart L i box tp dp p wp np nl num → StartBoxApart box dp p np nl →
    StartWordsApart L i t0.tb box tp dp p wp np nl num →
    StartMid rt sp t0.tb box tp dp p wp np num nl (o 0) (view t0.st ((r.s 0).view (arch lib Call Spawn) i))
      ((r.s 0).view (arch lib Call Spawn) i) →
    (∀ j, j < M → NoStop (EndStop lib) (r.s j)) →
    (∀ j, j < M → ∀ t', (r.s j).thr i = some t' →
      ¬ StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
    Lift.KeepOn r i F R 0 0 M → o 0 ≤ x0 → CountOn r i F tp o 0 M → BoxOn r i F sp box 0 M →
    BoxNotLib r i sp box 0 M →
    StartSafeAt r i 0 F sp t0.tb p wp tp x0 num M

end

end ProverAsm.Threads.Start
