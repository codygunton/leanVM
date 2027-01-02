import Bridge.ProverAsm.Statement.Runtime.Machine
import Bridge.ProverAsm.Statement.Runtime.SetupEnds
import ProverX64V3Clmul.Runtime.Threads.Design.Fence
import ProverX64V3Clmul.Runtime.Threads.Design.Run
import ProverX64V3Clmul.Runtime.Threads.LibApart
import ProverAsm.Runtime.X64.CallRule

/-!
# The run relation on x86-64, with store buffers (DESIGN DRAFT)

Not trusted, not used (`Run.lean`). The machine of a thread (`arch`):

- **An instruction** is Kraken's `step1` on the thread's registers and its VIEW (memory through its own buffer).
  What it wrote is read off its effect tree (`stepS`, the `require_write_access` spans on the way to its end), not
  off what changed: every byte of a write span is an entry, with its value after the step, CHANGED OR NOT (a silent
  store is buffered and can land over another thread's later write). A naturally aligned span of 1, 2, 4 or 8 bytes is
  one entry and reaches memory whole (Intel SDM vol. 3A, 9.1.1); any other span (a vector store, a string store, a
  store that is not aligned) is one entry per byte, so it reaches memory in pieces (`entriesOf`). Bytes the
  step changed outside its spans, of which Kraken's semantics has none, are buffered after them (`Changed`).
- **One instruction's entries are one group**: they land in any order among themselves (`Flush.pass`), as the
  pieces of `rep movs` and of stores wider than 8 bytes may (SDM vol. 3A, 9.2.4).
- **Draining steps** (`direct`): a locked instruction, `xchg` with memory, `mfence`, and a futex call of `syscall`
  (RDI `202`) are taken only on an empty buffer and write memory at once. A locked instruction and `mfence` drain
  streaming stores too (Ex86, POPL 2022, Fig. 2, cells I10 and I11). The futex's wait and wake both pass a full
  barrier in the kernel (Linux v6.18.1, `kernel/futex/futex.h:381` and `406`). The clause drains at ANY futex
  operation; the pin makes only the wait (RDX `128` or `137`) and the wake (`129`), and other operations have no
  contract here (`FutexCalls` constrains only those two). Other calls of `syscall` do not
  drain: a system call in general does not order the caller's buffered stores (`getrandom` need not), and the pin
  makes them only in its setup, before a second thread runs. `clone` is not among them: glibc's `pthread_create`
  makes it itself, not through `syscall`, and a new thread is `Arch.spawn`.
- **Streaming stores** (`vmovntdq`): their entries are marked `nt`. An entry may land before an older one when either
  is a streaming store and the two name no common byte (`pass`), so a later plain store can become visible before
  an older streaming one: weakly ordered, SDM vol. 3A, 9.2.2. A core's own stores to one byte keep program order
  (Ex86, POPL 2022, for Intel; APM vol. 2, 7.1.1, 7.1.2 and 7.5.2, for AMD). `sfence` appends a marker entry (`fence`)
  that nothing passes and that passes nothing; it does not hold the thread back, so later loads run early. `mfence`
  and locked instructions drain the whole buffer, streaming stores included: Intel SDM vol. 3A, 8.2.2; AMD64 APM
  vol. 2, 7.1.3 ("Locked Instructions"). By APM vol. 2, 7.1.2 write-combining writes may pass other writes, so a
  job's `sfence` after its streaming stores stays the job's obligation; on `drain`'s exit path (directive 104) no
  lock follows the last job.
- **A library call** (`lib`) is one step of its contract at the thread's OWN thread pointer (`Call tb`), from its
  view and the library's state: it may start with the thread's own writes still buffered. Its writes are one group,
  one entry per byte, by ANY list of bytes that turns the view into the call's end and touches only its footprint
  `wr`, the library's bytes and the bytes it changed, each marked streaming or not (`LibEntries`: glibc's large
  `memcpy`, `memmove` and `memset` store by streaming stores, which may pass the caller's older stores to other
  bytes); a call that drains is the case where they reach memory at once, which flushes can give. A call that leaves
  no streaming store unfenced at its return (`LibCalls.fenced`; `MemCalls` and `OthersFenced` say which) marks its
  streaming entries `fence` too: they may still pass the caller's older entries on other bytes, but no later entry
  passes them, as glibc's `sfence` after its last `vmovntdq` orders them (SDM vol. 3A, 11.10).
- **The C library's private state** (`Sys.lib`: its live blocks, its pthread keys, whether it is in order) is a
  component of the process's state of its own, not bytes: the library's calls read and change it one after another,
  in the run's order (glibc's locks and atomics, trusted: the calls are linearizable). The bytes the library owns in
  a state `g` (`LibCalls.own g`: the heap's free chunks and its metadata, the `dtv` blocks, the thread descriptors,
  each thread's `rseq` area) carry NO meaning: any library call may change them, and the library reads none of
  them for its state. A call's entry on bytes that are the library's after the call lands in memory in its step
  (`now`). This rests on a named assumption: **a library call's writes to its own bytes are seen by other threads
  only through library calls, which see them in order**. No instruction of the program reads those bytes
  (`LibOff`), the library reads `Sys.lib`, whose calls are linearizable, and not the bytes, and the bytes pass to a
  thread only by a call that takes them from the library (`gives`). So no step of the program, and no library call
  outside a lock, can tell the early landing apart. The case that matters is a `free` of a block in thread A, then a
  `malloc` of the same block in thread B. A's stores to the block before the `free` are plain entries of A's
  buffer, not `now`'s: the block was A's, not the library's, when A wrote it. B's `malloc` takes the block from the
  library, and `gives` holds it back until no entry of A's is left on the block, plain or streaming, fenced or not.
  On the machine every path by which A's freed chunk reaches another thread passes a LOCKED instruction of A's after
  its stores, and a locked instruction is ordered after every earlier store, streaming ones included (Ex86, Fig. 2,
  I10; AMD APM vol. 2, 7.1.3). In glibc 2.41, which we read (a distribution's patches are assumed not to touch these
  paths):
  (1) a free before the first spawn reaches another thread only through `pthread_create`, whose `lock xadd` on
  `__nptl_nthreads` (`nptl/pthread_create.c:772`) and stack-cache lock come before the `clone` (in the model
  `Step.spawn` asks the creator's buffer empty);
  (2) `pthread_create` clears `SINGLE_THREAD_P` at its entry (`pthread_create.c:637-643`) and nothing sets it back,
  so `free` takes its locked branches after it (`malloc/malloc.c:4623`, `4642`, `4661-4665`);
  (3) `_int_free` takes the arena's mutex (`malloc.c:4665`: `lll_lock` is a `lock cmpxchg`, the unlock an `xchg`);
  a fast bin's push is a conditional lock (`atomic-machine.h:89-101`, on the thread block's `multiple_threads`,
  set for a worker before it runs and for thread 0 once its first `pthread_create` returns);
  (4) the thread cache NEVER hands a block to another thread: a full cache sends the chunk down the locked paths, and
  a cached chunk leaves only through the same thread's `tcache_get` or at the thread's exit (no pool thread ends);
  (5) `munmap` of an mmapped chunk runs under the kernel's mmap write lock.
  One window is left: inside thread 0's first `pthread_create` (`pthread_create.c:640-898`) a fast-bin free by
  thread 0 would be an unlocked `cmpxchg`; none was found on its success path, and the pool makes its threads only
  at its setup, before any job. This is a fact of glibc's allocator, not of C11 (7.22.3p2 alone gives no order for
  streaming stores): another allocator must be read again (`TCB-runtime.md`, the C library's calls).
  The model has one order that x86 does not: an older buffered store of A's
  to a byte can land after a later call's `now` entry on the same byte (after A's `free`, over the chunk's
  metadata; after a `free` that unmaps an mmapped chunk, it can show the byte mapped again). It is harmless for the
  same reasons: the byte is the library's, the program reads none (`LibOff`), the library reads `Sys.lib`, not the
  byte, and `gives` still holds another thread's allocation back. Its writes to the block it hands out
  (`calloc`'s zeroes, `realloc`'s copy)
  and to the caller's live blocks go through the CALLER's buffer, in order with the caller's older stores. Each
  thread's stack, its block of
  thread-local storage and its `errno` are the thread's own, not the library's. A call reads the caller's bytes
  through its VIEW, as the machine does by store forwarding. That no instruction of the program reads or writes a
  byte the library owns is the obligation `LibOff`, proved, not assumed.
- **A region taken from the library** (bytes it owns before a step and not after: an allocation's block, all of the
  old chunk it reuses) is taken only when no other thread's buffer still holds an entry on it, plain or streaming
  (`gives`): a deallocation synchronizes with the allocation that returns the same memory (C11 7.22.3p2), and the
  allocator that the program is linked with, trusted, hands a chunk to another thread only after a locked instruction
  of the freeing thread, which orders its streaming stores too (above).
- A futex wait is `syscall` with RDI `202`, RDX `FUTEX_WAIT_PRIVATE` (128) or `FUTEX_WAIT_BITSET_PRIVATE` (137) and
  no time limit (R8 `0`); a wake is RDX `FUTEX_WAKE_PRIVATE` (129) of RCX's low 32 bits, a signed `int` (`syscall`'s
  fourth argument, the kernel's `val`): a count from `1` to `2^31 - 1` wakes that many sleepers (`i32::MAX`: all of
  them); RCX `0` is no wake in the model (the kernel would wake one): the step then falls outside the futex calls, in
  the other library calls' class, unconstrained; the pin never wakes with `0`. A negative count wakes one (the
  kernel's `futex_wake` stops once `++ret >= nr_wake`). The wait's shape does not ask the `137` wait's bitset to be
  nonzero (the kernel returns `-EINVAL` for `0`): until that is in the shape or shown of the pin's bitset store
  (`FutexWaitPre`'s all-ones seventh argument) in the site facts, no proof may rest on "a `137` wait sleeps until
  woken". Shared (non-private) futex
  operations are not modeled: Linux keys them apart from private ones, and the pinned code uses none.

What the model takes as ONE step but the machine does in pieces is left to a proof obligation (`Atomic`): a read of
more than one aligned word (a vector, string or misaligned load, a library call) reads bytes that no other thread
changes between the thread's previous step and this one. Mixed-size accesses to one shared word, which x86-TSO does
not describe, are excluded by reading (`formal/LIMITATIONS.md`).

**Thread pointers.** Kraken's `MachineData` has no FS base, and `TlsGetAddrSpec` gives one block `tb` for every
state: a run of `step1` has no thread. The pinned file has no `%fs` operand, and every one of its 75 calls of
`__tls_get_addr` passes a `@TLSLD` index, which names the program's own module. So `Thr.tb` is the address of the
THREAD'S BLOCK OF THAT MODULE (the `dtv` entry that `__tls_get_addr` adds the offset to), not the FS base, and the
module id in the index is not read (`tls_own`). A thread's blocks being apart is `Spawn`'s to give.
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

/-- A thread's state `l` with the memory `m` it sees. The memory field of `l` is never read. -/
def view (l : MachineState) (m : DataMem) : MachineState := ⟨{ l.data with dmem := m }, l.pc⟩

/-- The low 32 bits of a register, as a number. -/
def low32 (x : BitVec 64) : Nat := (x.setWidth 32).toNat

/-! ## Entries -/

/-- **A buffer's entry**: bytes and their values (`none`: the byte is no longer data memory), reaching memory
together; `nt` marks a streaming store's; `fence` an entry that no later entry passes: an `sfence`'s marker (no
bytes), or a streaming store of a library call that fences it before it returns (`LibCalls.fenced`). -/
structure Ent where
  bytes : List (BitVec 64 × Option UInt8)
  nt : Bool
  fence : Bool

/-- **`e` may reach memory before the older entry `a`** of an older step: one of them is a streaming store, `a` is
no `fence` entry, `e` is no fence marker (a `fence` entry with bytes is streaming and passes as one), and the two
name no common byte: a core's own stores to one byte reach memory in program order, streaming or not, since a later
read of the byte by the same core must return the last store in program order. Intel: Ex86 (Raad, Maranget and
Vafeiadis, POPL 2022, Fig. 2, p. 22:10: plain and streaming store pairs are ordered iff on the same location; not in
Intel's SDM). AMD: APM vol. 2 rev. 3.43, 7.1.2 (fourth bullet, p. 188), 7.1.1 (p. 187), and for a streaming store
then any store 7.1.2 (p. 188) and 7.5.2 (pp. 203-204, Table 7-4 note h). "No common byte" extends "same location"
to partial overlaps; the model excludes mixed-size accesses. -/
def Ent.Pass (a e : Ent) : Prop :=
  a.fence = false ∧ (e.fence = false ∨ e.nt = true) ∧ (a.nt = true ∨ e.nt = true) ∧
    ∀ x ∈ a.bytes, ∀ y ∈ e.bytes, x.1 ≠ y.1

/-- `sfence`'s marker. -/
def fenceEnt : Ent := ⟨[], false, true⟩

/-- An entry reaching memory. -/
def Ent.apply (m : DataMem) (e : Ent) : DataMem :=
  e.bytes.foldl (fun m x ↦ match x.2 with | some b => m.insert x.1 b | none => m.erase x.1) m

/-- The addresses of an access span. -/
def addrs (sp : Std.Rco Kraken.AddressBound) : List (BitVec 64) :=
  (List.range (sp.upper.val - sp.lower.val)).map fun i ↦ BitVec.ofNat 64 (sp.lower.val + i)

/-- A span of 1, 2, 4 or 8 bytes, naturally aligned: one access on the machine (SDM vol. 3A, 9.1.1). -/
def Whole (sp : Std.Rco Kraken.AddressBound) : Bool :=
  let n := sp.upper.val - sp.lower.val
  (n == 1 || n == 2 || n == 4 || n == 8) && sp.lower.val % n == 0

/-- **The entries of a step** that wrote the spans `ws` and ended with the memory `m`: each span's bytes with their
values in `m`, changed or not; one entry for a whole span, one per byte for any other. -/
def entriesOf (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m : DataMem) : List Ent :=
  ws.flatMap fun sp ↦ if Whole sp then [⟨(addrs sp).map fun a ↦ (a, m.get? a), nt, false⟩]
    else (addrs sp).map fun a ↦ ⟨[(a, m.get? a)], nt, false⟩

/-- **An effect tree's ends, with the spans it read and wrote on the way** (`Effects.All`, which forgets them). -/
def AllS (post : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop) :
    Effects → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop
  | .done a, rs, ws => post a rs ws
  | @Kraken.Effects.undefined _ α _ cont, rs, ws => ∀ v : α, AllS post (cont v) rs ws
  | .require_read_access sp cont, rs, ws => AllS post (cont ()) (rs ++ [sp]) ws
  | .require_write_access sp cont, rs, ws => AllS post (cont ()) rs (ws ++ [sp])
  | .require_exec_access _ cont, rs, ws => AllS post (cont ()) rs ws
  | _, _, _ => False

/-- **One step of `exe` from `s`**, as `step1`, each end with the spans the step read and wrote. -/
def stepS (exe : Executable) (s : MachineState)
    (post : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop) : Prop :=
  AllS post (Executable.step exe s .done) [] []

/-- **The bytes a step changed outside its write spans** (`cs`), one entry each, with which the spans' entries turn
the memory `m` it saw into the memory `m'` it ended with. On Kraken's semantics there are none (`cs = []`): a step
changes only bytes it asked write access for. The model does not rest on that; it buffers them too. Such a list
always exists, as both memories are finite maps, so no step of the machine is lost. -/
def Changed (nt : Bool) (m m' : DataMem) (ws : List (Std.Rco Kraken.AddressBound)) (cs : List Ent) : Prop :=
  (entriesOf nt ws m' ++ cs).foldl Ent.apply m = m' ∧
    ∀ e ∈ cs, ∃ a, e = ⟨[(a, m'.get? a)], nt, false⟩ ∧ (∀ sp ∈ ws, a ∉ addrs sp) ∧ m.get? a ≠ m'.get? a

/-- **A library call's entries**: single bytes at distinct addresses, each a streaming store or not, that turn `m`
into `m'`, each a byte of the footprint `W` or one the call changed. Distinct, so each lands the byte's value at the
call's end, whatever order they land in. A call that fences its streaming stores before it returns (`fd`) marks them
`fence`: no later entry passes them. -/
def LibEntries (m m' : DataMem) (W : BitVec 64 → Prop) (fd : Bool) (es : List Ent) : Prop :=
  es.foldl Ent.apply m = m' ∧ (es.flatMap fun e ↦ e.bytes.map Prod.fst).Nodup ∧
    ∀ e ∈ es, ∃ a v f, e = ⟨[(a, v)], f, f && fd⟩ ∧ (W a ∨ m.get? a ≠ m'.get? a)

/-! ## Which instruction drains (the instructions: `Fence.lean`) -/

open Classical in
/-- The instruction at the address `pc` is a streaming store. -/
noncomputable def ntAt [Host] (pc : Int64) : Bool :=
  decide (∃ k i sz, Host.exe.program[k]? = some { directive := .instr i, size := sz } ∧ Host.exe.addrOf k = pc ∧
    NtStore i)

open Classical in
/-- The instruction at the address `pc` is an `sfence`. -/
noncomputable def sfAt [Host] (pc : Int64) : Bool :=
  decide (∃ k i sz, Host.exe.program[k]? = some { directive := .instr i, size := sz } ∧ Host.exe.addrOf k = pc ∧
    SFence i)

/-! ## The machine -/

/-- **The C library, as the thread model takes it** (trusted), its private state in `G`: `call tb g st P`, a call at
`st` by the thread whose block is at `tb`, the library's state being `g`, returns, as one step, only to states `g'`,
`st'` of `P`; `rd tb g st` and `wr tb g st`, the caller's bytes it reads and writes; `own g`, the bytes the library
owns in `g`, which carry no meaning: the heap's free chunks and its metadata, the `dtv` blocks, the thread
descriptors, and each thread's `rseq` area (glibc's `struct rseq`, 28 bytes at `__rseq_offset` from the thread
pointer, which the kernel writes at any moment, with no step of the model for those writes and no instruction of the
program reading them); `ok g`, that the library's state is in order (its heap not corrupted, its key table sound),
which every call keeps (`ok_keep`): the contracts that say what a call does hold only where it holds, and that it
holds at a run's start is a premise of the theorem that uses them. A contract whose footprint is too small is caught:
a call changes nothing but `wr` and the bytes the library owns before or after it (`frame`), and from a memory that
agrees on its footprint it does the same (`agree`). `own g` may hold bytes that are not data memory: where the
sequential contracts (`RtPostRel`) let a call write any byte unmapped at its entry, here a byte the library maps (a new
heap arena, a `dtv` block, a thread's descriptor) is one it owned before the call or owns after it, the ghost state
choosing so; no byte of the program's (a live block, the image, a thread's own) is ever the library's
(`AllocCalls`, `OwnApart`). A call that returns only to states of `P` returns only to states
of any weaker `Q` (`mono`). `fenced tb g st`: the call leaves no streaming store unfenced at its return (`NtFenced`
of its runs), so no later entry of the caller passes its streaming entries (`LibEntries`). -/
structure LibCalls (G : Type) where
  call : BitVec 64 → G → MachineState → (G → MachineState → Prop) → Prop
  rd : BitVec 64 → G → MachineState → BitVec 64 → Prop
  wr : BitVec 64 → G → MachineState → BitVec 64 → Prop
  own : G → BitVec 64 → Prop
  ok : G → Prop
  ok_keep : ∀ tb g st P, call tb g st P → call tb g st fun g' st' ↦ P g' st' ∧ (ok g → ok g')
  mono : ∀ tb g st P Q, (∀ g' s, P g' s → Q g' s) → call tb g st P → call tb g st Q
  frame : ∀ tb g st P, call tb g st P → call tb g st fun g' st' ↦ P g' st' ∧
    SameOutside st.data.dmem st'.data.dmem fun q ↦ wr tb g st q ∨ own g q ∨ own g' q
  agree : ∀ tb g st P d, call tb g st P → (∀ q, rd tb g st q ∨ wr tb g st q → st.data.dmem.get? q = d.get? q) →
    call tb g ⟨{ st.data with dmem := d }, st.pc⟩ fun g' st' ↦ ∃ s₁, P g' s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, rd tb g st q ∨ wr tb g st q → s₁.data.dmem.get? q = st'.data.dmem.get? q
  fenced : BitVec 64 → G → MachineState → Bool

/-- The address `pc` is the entry of `memcpy`, `memmove`, `memset` or `bcmp`. -/
def MemPc [Host] (pc : Int64) : Prop :=
  pc = Kraken.label! "memcpy" ∨ pc = Kraken.label! "memmove" ∨ pc = Kraken.label! "memset" ∨
    pc = Kraken.label! "bcmp"

/-- The bytes a call of `memcpy`, `memmove`, `memset` or `bcmp` at `st` reads by its contract, with the runtime's
stack budget: its stack and return address, the source (`memcpy`, `memmove`, `bcmp`'s second string), and `bcmp`'s
first string. -/
def memRd [Host] (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  let m := st.data; let n := (reg m .rdx).toNat
  scratchRet m rt.budget q ∨
    ((st.pc = Kraken.label! "memcpy" ∨ st.pc = Kraken.label! "memmove" ∨ st.pc = Kraken.label! "bcmp") ∧
      InRange (reg m .rsi) n q) ∨
    (st.pc = Kraken.label! "bcmp" ∧ InRange (reg m .rdi) n q)

/-- The bytes it writes: its stack below the return address, and the destination (`memcpy`, `memmove`, `memset`). -/
def memWr [Host] (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  let m := st.data; let n := (reg m .rdx).toNat
  scratch m rt.budget q ∨
    ((st.pc = Kraken.label! "memcpy" ∨ st.pc = Kraken.label! "memmove" ∨ st.pc = Kraken.label! "memset") ∧
      InRange (reg m .rdi) n q)

/-- **`memcpy`, `memmove`, `memset` and `bcmp` in the thread model** (trusted). At the entry of one of them, a call by
any thread is the sequential contract that the sequential proofs use (`MemCallIn`), taken on the thread's VIEW, the
library's state unchanged: it reads `memRd` and writes `memWr`, and returns, as one step, to exactly the states that
contract allows; `arch` buffers its writes as `LibEntries`, in any order. The iff fixes the call's stack at
`rt.budget` bytes, the least that `MemCallIn` allows: a use with more stack passes to it. glibc's vector `memcpy`
and `bcmp` read whole vectors, past the ends of their strings: those reads change nothing and are not in `memRd`.
That no other thread writes `memRd`, or reads `memWr`, while the call runs is `Atomic`'s obligation. `MemCallIn`'s
`bcmp` takes the direction flag clear and returns it clear, which `BcmpSpec` does not say: true of glibc's `bcmp`,
which neither reads nor writes the flag.

The call is `fenced`: at its return no streaming store of it is unfenced, so no later entry of the caller passes its
streaming entries. OBLIGATION, not yet proved: `NtFenced` of every run of glibc's `memmove` and `memset` from its
entry to its return (the `sfence` after the last `vmovntdq` on every path; `memcpy` is `memmove`, `bcmp` stores
nothing), which lane B's sequential theorems on glibc's code (`MemmoveAvx2`, `MemsetAvx2`) are to conclude; until
then the evidence is the scan `scripts/nt-fence.py --glibc`. -/
def MemCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) : Prop :=
  ∀ tb g st, MemPc st.pc →
    C.rd tb g st = memRd rt st ∧ C.wr tb g st = memWr rt st ∧
      (∀ P, C.call tb g st P ↔ MemCallIn rt (memRd rt st) (memWr rt st) st (P g)) ∧ C.fenced tb g st = true

/-- **The other functions of the C library leave no streaming store unfenced** (trusted, by the scan): every call
at a place of the library `lib` that is not `memcpy`, `memmove`, `memset` or `bcmp` is `fenced`. OBLIGATION, not
yet proved: `scripts/nt-fence.py --glibc` finds a non-temporal store in no other function the prover calls but
through `memmove` and `memset` (calloc's clearing is `memset`'s, which fences), so their runs meet `NtFenced`. -/
def OthersFenced [Host] {G : Type} (lib : Int64 → Prop) (C : LibCalls G) : Prop :=
  ∀ tb g st, lib st.pc → ¬ MemPc st.pc → C.fenced tb g st = true

/-- The address `pc` is an entry of the allocator `A` that allocates: `malloc`, `calloc`, `realloc` or
`posix_memalign`. -/
def AllocPc [Host] (A : AllocEntries) (pc : Int64) : Prop :=
  pc = Kraken.label! A.malloc ∨ pc = Kraken.label! A.calloc ∨ pc = Kraken.label! A.realloc ∨
    pc = Kraken.label! A.posixMemalign

open Classical in
/-- **A thread of the prover's process on x86-64**, with the C library's places `lib`, its calls `Call` (at the
caller's thread pointer, on the library's state) and `pthread_create`'s contract `Spawn`. A library call, and a spawn
for its creator, keep the caller's FS base, as `HostLib.fs` says of every answer of the sequential library. -/
noncomputable def arch [Host] {G : Type} (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) :
    Arch MachineState DataMem Ent G where
  apply := Ent.apply
  pass := Ent.Pass
  step tb g s P := (lib s.1.pc ∧ Call.call tb g (view s.1 s.2) fun g' st ↦ st.data.fsBase = s.1.data.fsBase →
      ∀ es, LibEntries s.2 st.data.dmem (fun q ↦ Call.wr tb g (view s.1 s.2) q ∨ Call.own g q ∨ Call.own g' q)
        (Call.fenced tb g (view s.1 s.2)) es → P g' (st, es)) ∨
    (¬ lib s.1.pc ∧ stepS Host.exe (view s.1 s.2) fun st _ ws ↦
      ∀ cs, Changed (ntAt s.1.pc) s.2 st.data.dmem ws cs →
        P g (st, (if sfAt s.1.pc then [fenceEnt] else []) ++ entriesOf (ntAt s.1.pc) ws st.data.dmem ++ cs))
  ready _ _ := True
  direct l := FlushAt Host.exe l ∨ (l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64)
  wait l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧
      (reg l.data .rdx = 128#64 ∨ reg l.data .rdx = 137#64) ∧ reg l.data .r8 = 0#64
    then some (reg l.data .rsi, low32 (reg l.data .rcx)) else none
  wake l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧ reg l.data .rdx = 129#64 ∧
      1 ≤ low32 (reg l.data .rcx)
    then some (reg l.data .rsi, if low32 (reg l.data .rcx) < 2 ^ 31 then low32 (reg l.data .rcx) else 1) else none
  word m a := wordOf m a 4
  spawn tb g s g' s' o := Spawn tb g (view s.1 s.2) g' s'.1 o ∧ s'.2 = s'.1.data.dmem ∧ s'.1.data.fsBase = s.1.data.fsBase
  now l g e := decide (lib l.pc ∧ e.bytes ≠ [] ∧ ∀ x ∈ e.bytes, Call.own g x.1)
  gives g g' e := ∃ x ∈ e.bytes, Call.own g x.1 ∧ ¬ Call.own g' x.1

/-! ## The calls of a worker's start and of the allocator -/

/-- **What a call of the C library at `m` may read of the caller's bytes**: its stack and return address
(`rt.budget` bytes), and the bytes `R` that its contract names. -/
def libRd (rt : Runtime) (R : MachineData → BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m rt.budget q ∨ R m q

/-- **What it may write of them**: its stack below the return address, and the bytes `W` that its contract names. -/
def libWr (rt : Runtime) (W : MachineData → BitVec 64 → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m rt.budget q ∨ W m q

/-- **The premises of `__tls_get_addr`** at `m` (`TlsGetAddrSpec`, `RtCallIn`'s first case), the library in order
being `ok` and its bytes `own`: `rt.budget` bytes of stack, RSP `8` modulo `16` and the direction flag clear (as
`LibCallAt`), the library in order, the call's stack and return address none of the library's (`RtPre`), and the
16-byte `tls_index` at RDI data memory that does not wrap. -/
def TlsPre (rt : Runtime) (ok : Prop) (own : BitVec 64 → Prop) (m : MachineData) : Prop :=
  ok ∧ StackOk m rt.budget ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ q, scratchRet m rt.budget q → ¬ own q) ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16

/-- `__tls_get_addr` as one step of a thread whose block is at `tb`, its `errno` word at `tb + off`, the library in
order being `ok` and its bytes `own`: its contract (`TlsGetAddrSpec`), cut to the result, with `rt.budget` bytes of
stack: entered as `TlsPre` asks, it returns RAX `tb` plus the offset in the `tls_index`, having changed only its stack
below the return address, the thread's `errno` word and the library's bytes (glibc's slow path pushes, and may
allocate the module's block by `malloc`, which may set `errno`), with the callee-saved registers kept, every byte of
data memory but the library's still data memory, the hole still unmapped and the direction flag clear (as
`LibCallAt`'s return, and the System V ABI's that `TlsGetAddrSpec` follows). -/
def TlsCall [Host] (rt : Runtime) (ok : Prop) (own : BitVec 64 → Prop) (off tb : BitVec 64)
    (st : MachineState) (P : MachineState → Prop) : Prop :=
  st.pc = Kraken.label! "__tls_get_addr" ∧ TlsPre rt ok own st.data ∧
    ∀ st', RetOf (fun m m' ↦ reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ own q) ∧
      SavedOff own m m' ∧ HoleKept m m' ∧ m'.df = false) st.data st' →
      P st'

/-- **`__tls_get_addr` in the thread model** (trusted): at glibc's entry `__tls_get_addr` (a place of the library; the
program's `callq __tls_get_addr@PLT` reaches it through the stub `__tls_get_addr@PLT`, an instruction of the program
that jumps through the function's GOT slot), a call by any thread is `TlsCall` on the thread's
view, the library's state unchanged, reading `libRd` with the `tls_index` (the 16 bytes at RDI) as its named read, and
writing `libWr` with the thread's `errno` word (`off` from its block, as `ErrnoCalls`). -/
def TlsCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off : BitVec 64) : Prop :=
  ∀ tb g st, st.pc = Kraken.label! "__tls_get_addr" →
    C.rd tb g st = libRd rt (fun m ↦ InRange (reg m .rdi) 16) st.data ∧
      C.wr tb g st = libWr rt (fun _ ↦ InRange (tb + off) 4) st.data ∧
      ∀ P, (C.call tb g st P ↔ TlsCall rt (C.ok g) (C.own g) off tb st (P g))

/-- **A call of the C library at `l`, by its contract in the thread model** (`ThreadCallIn`, `FreeIn`, `RtCallIn` and
the allocators' contracts, with the runtime's state `σ` replaced by the library's state `g`): entered with
`rt.budget` bytes of stack, RSP `8` modulo `16` and the direction flag clear, the library in order (`ok`), its stack
and the caller's bytes `R` and `W` none of the library's, and `Pre`; it returns, with the callee-saved registers
kept, having changed only `libWr` and the bytes the library owns before or after it; every byte of data memory that
the library does not own after the call, but `Rel`, stays data memory (a byte the library unmaps is one it owns
after the call: `free` and `realloc` take a block back first, and a block handed out is mapped, `Handed`), the hole
stays unmapped, and `Post` holds of the library's new state. -/
def LibCallAt [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (l : Label)
    (R W Rel : MachineData → BitVec 64 → Prop) (Pre : MachineData → Prop)
    (Post : G → MachineData → MachineData → Prop) (g : G) (st : MachineState) (P : G → MachineState → Prop) :
    Prop :=
  let m := st.data
  st.pc = Kraken.label! l ∧ C.ok g ∧ StackOk m rt.budget ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ q, scratchRet m rt.budget q ∨ R m q ∨ W m q → ¬ C.own g q) ∧ Pre m ∧
    ∀ g' st', RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦ libWr rt W m q ∨ C.own g q ∨ C.own g' q) ∧
      SavedOff (fun q ↦ C.own g' q ∨ Rel m q) m m' ∧ HoleKept m m' ∧ m'.df = false ∧ Post g' m m')
      m st' → P g' st'

/-- **`__errno_location` in the thread model, by its sequential contract** (`ErrnoLocationSpec`: RAX `e`,
`NoEffectPost`, the direction flag clear), one step of `LibCallAt` by the thread whose block is at `tb`: it reads and
writes none of the caller's bytes, returns RAX `tb + off`, and leaves the library's state as it was. glibc's
`errno` is a thread-local of the C library, at a fixed offset (`@TPOFF`) from the thread pointer, and the
program's block of thread-local storage is at a fixed offset from it too (both static TLS, variant II), so the word
is at a fixed distance `off` from `tb`. The sequential contract's `ErrnoOwned` (the word none of the runtime's) is
not here: the word is the thread's own (`ThreadsOwn`), and `OwnApart` keeps it from the library. -/
def ErrnoCallIn [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off tb : BitVec 64) (g : G)
    (st : MachineState) (P : G → MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  LibCallAt rt C "__errno_location" no no no (fun _ ↦ True) (fun g' _ m' ↦ g' = g ∧ reg m' .rax = tb + off) g st P

/-- **`__errno_location` in the thread model** (trusted): at its entry a call by any thread is `ErrnoCallIn` on the
thread's view and the library's state, reading `libRd` and writing `libWr` with no footprint of the caller's; and a
call whose contract's premises hold returns. `off` is the real distance from a thread's block to its `errno` word. -/
def ErrnoCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off : BitVec 64) : Prop :=
  ∀ tb g st, st.pc = Kraken.label! "__errno_location" →
    C.rd tb g st = libRd rt (fun _ _ ↦ False) st.data ∧ C.wr tb g st = libWr rt (fun _ _ ↦ False) st.data ∧
      (∀ P, C.call tb g st P ↔ ErrnoCallIn rt C off tb g st P) ∧
      (C.call tb g st (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ ∀ P, C.call tb g st P → P g' st')

/-- The caller's bytes that a futex call of `syscall` reads: the seventh argument, the 8 bytes above the return
address (on the caller's stack), which `syscall` loads whether the call has one or not. The futex word is not among
them: glibc's wrapper does not read it, and the kernel reads it once, in the wait's step (`arch`'s `wait`). -/
def futexRd (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (rspOf m + 8#64) 8 q

/-- **A futex wake as the pinned code makes it** (`FUTEX_WAKE_PRIVATE`): RDI `202`, RDX `129`, the futex word's
address (RSI) a multiple of `4`, and the seventh argument's 8 bytes data memory. Nothing of the word's memory. -/
def FutexWakeArgs (m : MachineData) : Prop :=
  (reg m .rdi).toNat = 202 ∧ (reg m .rdx).toNat = 129 ∧ (reg m .rsi).toNat % 4 = 0 ∧
    Mapped m.dmem (rspOf m + 8#64) 8

/-- **A futex wait as the pinned code makes it** (`FUTEX_WAIT_BITSET_PRIVATE`, the parker's):
`syscall(SYS_futex, addr, 137, val, NULL, 0, FUTEX_BITSET_MATCH_ANY)`: RDI `202`, the futex word's address (RSI) a
multiple of `4`, RDX `137`, R8 `0` (no time limit), and the seventh argument's low 32 bits, in the 8 bytes above the
return address (data memory), all ones. Nothing of the word's memory. -/
def FutexWaitPre (m : MachineData) : Prop :=
  (reg m .rdi).toNat = 202 ∧ (reg m .rdx).toNat = 137 ∧ (reg m .rsi).toNat % 4 = 0 ∧ reg m .r8 = 0#64 ∧
    Mapped m.dmem (rspOf m + 8#64) 8 ∧ ∀ j < 4, m.dmem.get? (rspOf m + 8#64 + BitVec.ofNat 64 j) = some 0xff

/-- **A futex call's failure**: RAX `-1`, and the thread's `errno` word (the 4 bytes at `e`) data memory holding a
value other than `0`. -/
def FutexFailed (e : BitVec 64) (m' : MachineData) : Prop :=
  reg m' .rax = BitVec.allOnes 64 ∧ (∀ j < 4, (m'.dmem.get? (e + BitVec.ofNat 64 j)).isSome) ∧
    ¬ ∀ j < 4, m'.dmem.get? (e + BitVec.ofNat 64 j) = some 0

/-- The 4 bytes at `e` of `m'` are those of `m`. -/
def ErrnoKept (e : BitVec 64) (m m' : MachineData) : Prop :=
  ∀ q, InRange e 4 q → m'.dmem.get? q = m.dmem.get? q

/-- **A futex wake in the thread model, by its sequential contract** (`FutexWakeSpec`'s `NoEffectPost`, with the
arguments `FutexWakeArgs`), one step of `LibCallAt` by the thread whose block is at `tb`, its `errno` word at
`tb + off`: it reads `futexRd`, leaves the library's state as it was, and returns with the `errno` word as it was, RAX
(the count of woken threads) not stated, or fails (`FutexFailed`: `EFAULT` at an unmapped word). -/
def FutexWakeIn [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off tb : BitVec 64) (g : G)
    (st : MachineState) (P : G → MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  LibCallAt rt C "syscall" futexRd (fun _ ↦ InRange (tb + off) 4) no FutexWakeArgs
    (fun g' m m' ↦ g' = g ∧ (ErrnoKept (tb + off) m m' ∨ FutexFailed (tb + off) m')) g st P

/-- **A futex wait's return in the thread model**, one step of `LibCallAt` by the thread whose block is at `tb`, its
`errno` word at `tb + off`: it reads `futexRd`, leaves the library's state as it was, and returns RAX `0` (woken, or
for no reason) with the `errno` word as it was, or fails (`FutexFailed`). A return says nothing of the futex word: the
caller reads it again. The sequential contract (`WaitStepIn`) does not state RAX or `errno`; this one does, as is true
of Linux and glibc: `FUTEX_WAIT_BITSET` without a time limit returns `0` or fails (`EAGAIN`, `EINTR`), and glibc's
`syscall` returns the kernel's result and writes `errno` only on a failure, with the (nonzero) error number. -/
def FutexWaitIn [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off tb : BitVec 64) (g : G)
    (st : MachineState) (P : G → MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  LibCallAt rt C "syscall" futexRd (fun _ ↦ InRange (tb + off) 4) no FutexWaitPre
    (fun g' m m' ↦ g' = g ∧ ((reg m' .rax = 0#64 ∧ ErrnoKept (tb + off) m m') ∨ FutexFailed (tb + off) m')) g st P

/-- **The futex in the thread model** (trusted): at `syscall`'s entry, a call by any thread with a wake's arguments
(`FutexWakeArgs`) is `FutexWakeIn`, with the pinned wait's (`FutexWaitPre`) `FutexWaitIn`; each reads `libRd` with
`futexRd` and writes `libWr` with the thread's `errno` word (`off` from its block, as `ErrnoCalls`); a call whose
contract's premises hold returns. Other calls of `syscall` are not constrained. `arch` takes a wait's comparison and
sleep as one step on memory (`Step.sleep`, when the word holds RCX's low 32 bits); this contract is only the wait's
return, taken by `Step.execD` when the word does not hold them (the kernel's `EAGAIN`) or by `Step.resume` after the
thread was woken, so a call never both sleeps and returns, and returns from a sleep only once woken. -/
def FutexCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off : BitVec 64) : Prop :=
  ∀ tb g st, st.pc = Kraken.label! "syscall" →
    (FutexWakeArgs st.data →
      C.rd tb g st = libRd rt futexRd st.data ∧ C.wr tb g st = libWr rt (fun _ ↦ InRange (tb + off) 4) st.data ∧
        (∀ P, C.call tb g st P ↔ FutexWakeIn rt C off tb g st P) ∧
        (C.call tb g st (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ ∀ P, C.call tb g st P → P g' st')) ∧
    (FutexWaitPre st.data →
      C.rd tb g st = libRd rt futexRd st.data ∧ C.wr tb g st = libWr rt (fun _ ↦ InRange (tb + off) 4) st.data ∧
        (∀ P, C.call tb g st P ↔ FutexWaitIn rt C off tb g st P) ∧
        (C.call tb g st (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ ∀ P, C.call tb g st P → P g' st'))

/-- The live blocks `B` and keys `K` of the library's state `g` are those of `g'`, but the keys of `D`. -/
def LiveKept {G : Type} (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (D : Nat → Prop) (g g' : G) : Prop :=
  (∀ p n, B g p n → B g' p n) ∧ ∀ n, K g n → ¬ D n → K g' n

/-- The pthread and `atexit` entries that a pool worker's start calls, beside `memcpy` and `__tls_get_addr`. -/
def startLabels : List Label :=
  ["__cxa_thread_atexit_impl", "pthread_self", "pthread_setname_np", "pthread_setspecific", "pthread_key_delete",
    "pthread_key_create"]

/-- The address `pc` is one of them. -/
def StartPc [Host] (pc : Int64) : Prop := ∃ l ∈ startLabels, pc = Kraken.label! l

/-- The caller's bytes that a call at `pc` reads by its contract: `pthread_setname_np`'s name. -/
def startR [Host] (pc : Int64) (m : MachineData) (q : BitVec 64) : Prop :=
  pc = Kraken.label! "pthread_setname_np" ∧ InRange (reg m .rsi) 16 q

/-- The caller's bytes that it writes, the calling thread's `errno` word being the 4 bytes at `e`:
`pthread_key_create`'s out word, and the `errno` word at `__cxa_thread_atexit_impl` and `pthread_setspecific`, which
may allocate (glibc's `calloc` of the destructor's record, and of a key's second-level block): an allocation may set
`errno` (`ENOMEM`, or left by a failed `brk` or `mmap` before a fallback succeeds), as `RtPost` lets these calls
write it. -/
def startW [Host] (e : BitVec 64) (pc : Int64) (m : MachineData) (q : BitVec 64) : Prop :=
  (pc = Kraken.label! "pthread_key_create" ∧ InRange (reg m .rdi) 4 q) ∨
    ((pc = Kraken.label! "__cxa_thread_atexit_impl" ∨ pc = Kraken.label! "pthread_setspecific") ∧ InRange e 4 q)

/-- The key argument of a pthread call: EDI, an `unsigned int`. -/
def keyOf (m : MachineData) : Nat := ((reg m .rdi).setWidth 32).toNat

/-- **The C library ends the process**: the machine is at the entry of `abort`, called from a place in `lib`, the
library's code. Rust's own abort is not meant: std's `abort_internal` calls `abort` from the program's code (asm
402869, the pin's only reference to `abort`: `scripts/abort-scan.sh`), and its return address is no entry of the
library, as no directive of the program with bytes is at an entry (`TextOk.off`). Nor is it reached before a stop:
`abort_internal`'s only caller is `std::process::abort` (asm 326030), a stop entry (`stopEntries`, `abortEntries`),
so a thread stands at a stop before it calls it. (Lane B's text, `ATEXIT-END.diff`, with `lib` the library's places;
this copy goes with the one rebuild, where `lib` is `Host.lib`.) -/
def FatalStop [Host] (lib : Int64 → Prop) (st : MachineState) : Prop :=
  st.pc = Kraken.label! "abort" ∧ lib (retOf st.data)

/-- **A call of the C library at `st` that may end the process** (the library's state `g`, its named writes `W`):
every state at which the library ends the process (`FatalStop lib`), its RSP and return address within the call's
own stack below the caller's return address, memory changed only on `libWr` and the bytes the library owns before or
after, no byte unmapped that the library does not own at the end (`abort` unmaps nothing before the process dies),
the hole still unmapped, is an end of the call, at a library state `g'` fenced so: every byte `g` owns it owns (it may
own more: `__libc_message` maps a fresh block for its message), and every live block and key (`B`, `K`) stays live.
Ghost state after the process's death has no meaning, so no real run is lost; the fence keeps what the other threads'
premises speak of (a live key, a live block) as it was. No fence on the bytes `g'` takes is needed, nor could one be
kept (`LibCalls.agree` restates the call from a memory that agrees only on its footprint, where a byte unmapped in one
memory may be mapped in the other): a live block stays none of the library's (`LiveKept` with `AllocCalls`), the
threads' own bytes stay none of it (`OwnApart`, of every state), and so does the image (`AllocCalls`' `Img`).
glibc's `__cxa_thread_atexit_impl` ends so when it has no memory for the destructor's record
(`calloc(1, 32)` refused, then `__libc_fatal`: the sequential `DtorNoMemory` names the cause; in the thread model the
end is allowed at every such call). -/
def FatalEnd [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (lib : Int64 → Prop)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (W : MachineData → BitVec 64 → Prop) (g : G)
    (st : MachineState) (P : G → MachineState → Prop) : Prop :=
  ∀ g' st', (∀ q, C.own g q → C.own g' q) → LiveKept B K (fun _ ↦ False) g g' → FatalStop lib st' →
    (∀ j < 8, scratchRet st.data rt.budget (rspOf st'.data + BitVec.ofNat 64 j)) →
    SameOutside st.data.dmem st'.data.dmem (fun q ↦ libWr rt W st.data q ∨ C.own g q ∨ C.own g' q) →
    KeptOff (C.own g') st.data.dmem st'.data.dmem → HoleKept st.data st'.data → P g' st'

/-- **The pthread and `atexit` calls of a worker's start**, each one step of its contract (`LibCallAt`) by the thread
whose block is at `tb`, its `errno` word at `tb + off`, `B` the live blocks and `K` the live pthread keys of the
library's state; all keep every live block and key but as said, and hand no byte of the library's to the caller: each
byte the library owns before the call it owns after (its internal allocations, `atexit`'s record and a new key's
data, stay its own):

- `__cxa_thread_atexit_impl(dtor, obj, dso)`: RDX the address of `__dso_handle`'s word (`dsoHandleWordLabel`; with
  `0` glibc can follow a null pointer); it may write the `errno` word (`startW`), and nothing more (`RtCallIn`'s
  clause, `ATEXIT-OWN`); it returns EAX `0`, or the library ends the process (`FatalEnd`, `lib` its places);
- `pthread_self()`: any word; `pthread_setname_np(h, name)`: `name` a string of at most 15 bytes and its zero, the
  result not stated; `pthread_setspecific(key, v)`: `key` live, EAX `0` or an error number, the `errno` word written;
  `pthread_key_delete(key)`: `key` live, EAX `0`, and it alone may die; `pthread_key_create(out, dtor)`: on EAX `0`,
  the 4 bytes at `out` hold a live key that was not live before (`PthreadCallIn`). `STD-KEY` (a nonzero `DTORS` is a
  live key) is not here: the library does not read `DTORS`, and a proof that needs it takes it of the others. -/
def StartCallIn [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (lib : Int64 → Prop) (off tb : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (g : G) (st : MachineState)
    (P : G → MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  let keep : G → MachineData → MachineData → Prop := fun g' _ _ ↦
    LiveKept B K (fun _ ↦ False) g g' ∧ ∀ q, C.own g q → C.own g' q
  (LibCallAt rt C "__cxa_thread_atexit_impl" no (fun _ ↦ InRange (tb + off) 4) no
    (fun m ↦ reg m .rdx = addrOf dsoHandleWordLabel) (fun g' m m' ↦ keep g' m m' ∧ (reg m' .rax).setWidth 32 = 0)
    g st P ∧ FatalEnd rt C lib B K (fun _ ↦ InRange (tb + off) 4) g st P) ∨
  LibCallAt rt C "pthread_self" no no no (fun _ ↦ True) keep g st P ∨
  LibCallAt rt C "pthread_setname_np" (fun m ↦ InRange (reg m .rsi) 16) no no
    (fun m ↦ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
      ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0) keep g st P ∨
  LibCallAt rt C "pthread_setspecific" no (fun _ ↦ InRange (tb + off) 4) no (fun m ↦ K g (keyOf m)) keep g st P ∨
  LibCallAt rt C "pthread_key_delete" no no no (fun m ↦ K g (keyOf m))
    (fun g' m m' ↦ LiveKept B K (· = keyOf m) g g' ∧ (∀ q, C.own g q → C.own g' q) ∧ (reg m' .rax).setWidth 32 = 0)
    g st P ∨
  LibCallAt rt C "pthread_key_create" no (fun m ↦ InRange (reg m .rdi) 4) no
    (fun m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
      ∀ q, InRange (reg m .rdi) 4 q → ¬ scratchRet m rt.budget q)
    (fun g' m m' ↦ keep g' m m' ∧ ((reg m' .rax).setWidth 32 = 0 →
      ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K g' n ∧ ¬ K g n)) g st P

/-- **The pthread and `atexit` calls of a worker's start in the thread model** (trusted): at each of their entries
(`StartPc`) a call by any thread is `StartCallIn` on the thread's view and the library's state, reading `libRd` and
writing `libWr` with the footprints `startR` and `startW` (the thread's `errno` word `off` from its block, as
`ErrnoCalls`); and a call whose contract's premises hold returns (`__cxa_thread_atexit_impl` also may end the
process, `lib` the library's places). -/
def StartCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (lib : Int64 → Prop) (off : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) : Prop :=
  ∀ tb g st, StartPc st.pc →
    C.rd tb g st = libRd rt (startR st.pc) st.data ∧ C.wr tb g st = libWr rt (startW (tb + off) st.pc) st.data ∧
      (∀ P, C.call tb g st P ↔ StartCallIn rt C lib off tb B K g st P) ∧
      (C.call tb g st (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ ∀ P, C.call tb g st P → P g' st')

/-- The address `pc` is an entry of the allocator `A`: an allocation or `free`. -/
def HeapPc [Host] (A : AllocEntries) (pc : Int64) : Prop := AllocPc A pc ∨ pc = Kraken.label! A.free

/-- **The live block at RDI**, of the library's state `g`: its bytes. -/
def oldBlk {G : Type} (B : G → BitVec 64 → Nat → Prop) (g : G) (m : MachineData) (q : BitVec 64) : Prop :=
  ∃ n, B g (reg m .rdi) n ∧ InRange (reg m .rdi) n q

/-- The caller's bytes that the allocator `A` reads at `pc`: the old block of `realloc` and of `free` (a `free` may
read the freed block: glibc's reads tcache's `key`). -/
def heapR [Host] {G : Type} (A : AllocEntries) (B : G → BitVec 64 → Nat → Prop) (g : G) (pc : Int64)
    (m : MachineData) (q : BitVec 64) : Prop :=
  (pc = Kraken.label! A.realloc ∨ pc = Kraken.label! A.free) ∧ oldBlk B g m q

/-- The caller's bytes that it writes, the calling thread's `errno` word being the 4 bytes at `e`: the old block of
`realloc` and of `free` (a `free` may write the freed block: glibc's writes tcache's `next` and `key` into it),
`posix_memalign`'s out word, and the `errno` word at an allocation (`AllocPc`: `ENOMEM` on a failure, or left by a
failed `brk` or `mmap` before a fallback succeeds, as `RtPost` lets these calls write it). Not at `free`: glibc's
`free` keeps `errno` since glibc 2.33 (bug 17924, "free preserves errno"), and the C library the prover's
measurements ran on is glibc 2.44. Nothing in the repository pins the C library's version: linked with a glibc older
than 2.33, a `free` may change `errno` and this clause is false of it. -/
def heapW [Host] {G : Type} (A : AllocEntries) (B : G → BitVec 64 → Nat → Prop) (g : G) (e : BitVec 64)
    (pc : Int64) (m : MachineData) (q : BitVec 64) : Prop :=
  ((pc = Kraken.label! A.realloc ∨ pc = Kraken.label! A.free) ∧ oldBlk B g m q) ∨
    (pc = Kraken.label! A.posixMemalign ∧ InRange (reg m .rdi) 8 q) ∨ (AllocPc A pc ∧ InRange e 4 q)

/-- **A block handed out**: the `n` bytes at `p`, live in `g'`, and live in `g` only as `realloc`'s old block
(`Old`: glibc's `realloc` may grow or shrink a block in place and return its argument), the library's in `g` (or
`Old`'s) and not in `g'`, data memory in `m'` that does not wrap, of fewer than `2 ^ 56` bytes (a live heap block
is assumed smaller than `2 ^ 56` bytes, as the addresses of an x86-64 process are below `2 ^ 56`), and not at `0` (a successful answer is
not null, as in the sequential contract, where `0` is the failure). Its alignment is each call's. -/
def Handed {G : Type} (C : LibCalls G) (B : G → BitVec 64 → Nat → Prop) (Old : BitVec 64 → Prop) (g g' : G)
    (m' : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  B g' p n ∧ (∀ n', B g p n' → Old p) ∧
    (∀ i < n, (C.own g (p + BitVec.ofNat 64 i) ∨ Old (p + BitVec.ofNat 64 i)) ∧ ¬ C.own g' (p + BitVec.ofNat 64 i)) ∧
    Mapped m'.dmem p n ∧ NoWrap p n ∧ n < 2 ^ 56 ∧ p ≠ 0

/-- **The allocator's calls**, at the entries `A`, each one step of its C contract (`LibCallAt`) by the thread whose
block is at `tb`, its `errno` word at `tb + off`, `B` the live blocks and `K` the live keys of the library's state;
all keep every live key (true of glibc's allocator, which deletes no key; its contracts do not say), and every live
block but as said; the allocations (not `free`) may write the `errno` word:

- `free(p)`: `p` null, or the live block of `n` bytes at `p`, data memory, not wrapping, off the stack, none of it
  the library's; the block is live no more and the library's (`FreeIn`), and every byte the library owned before it
  still owns: it hands none to the caller. Memory that it unmaps counts as still its own: nothing of the program's may
  touch it, and only the library maps it again, so the clause holds with `munmap` too;
- `malloc(n)`, `n > 0`: RAX null, or a block of `n` bytes handed out, `MallocAligned` (`RtCallIn`'s clause);
- `calloc(k, s)`, `k * s > 0`: RAX null, or a block of `k * s` bytes handed out, `MallocAligned`, all zero
  (`CallocIn`);
- `realloc(p, n)`, `p` the live block of `n0` bytes, `n > 0`: RAX null and the old block as it was, or a block of
  `n` bytes handed out from the library's bytes or the old block, `MallocAligned`, holding the old block's first
  `min n0 n` bytes; the old block is live no more and its bytes outside the new one are the library's (`ReallocIn`);
- `posix_memalign(out, a, n)`, `a` a power of two and at least 8, `n > 0`, the 8 bytes at `out` data memory, apart
  from the stack and the GOT slots (`PosixMemalignPre`): on EAX `0` they hold a block of `n` bytes handed out,
  aligned to `a`.

The blocks' contents are not stated (but `calloc`'s and `realloc`'s): the bytes of a block handed out were the
library's, and any call may change those. -/
def AllocCallIn [Host] {G : Type} (rt : Runtime) (A : AllocEntries) (C : LibCalls G) (off tb : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (g : G) (st : MachineState)
    (P : G → MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  let err : MachineData → BitVec 64 → Prop := fun _ ↦ InRange (tb + off) 4
  let others : (BitVec 64 → Prop) → G → Prop := fun X g' ↦
    (∀ p n, B g p n → ¬ X p → B g' p n) ∧ ∀ n, K g n → K g' n
  LibCallAt rt C A.free (oldBlk B g) (oldBlk B g) no
    (fun m ↦ reg m .rdi = 0 ∨ ∃ n, B g (reg m .rdi) n ∧ Mapped m.dmem (reg m .rdi) n ∧ NoWrap (reg m .rdi) n ∧
      ∀ i < n, ¬ scratchRet m rt.budget (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ C.own g (reg m .rdi + BitVec.ofNat 64 i))
    (fun g' m _ ↦ others (· = reg m .rdi) g' ∧ (∀ q, C.own g q → C.own g' q) ∧
      (reg m .rdi ≠ 0 → ∀ n, B g (reg m .rdi) n →
        (∀ n', ¬ B g' (reg m .rdi) n') ∧ ∀ i < n, C.own g' (reg m .rdi + BitVec.ofNat 64 i))) g st P ∨
  LibCallAt rt C A.malloc no err no (fun m ↦ 0 < (reg m .rdi).toNat)
    (fun g' m m' ↦ others (fun _ ↦ False) g' ∧ (reg m' .rax ≠ 0 →
      Handed C B (fun _ ↦ False) g g' m' (reg m' .rax) (reg m .rdi).toNat ∧
      MallocAligned (reg m .rdi).toNat (reg m' .rax))) g st P ∨
  LibCallAt rt C A.calloc no err no (fun m ↦ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat)
    (fun g' m m' ↦ others (fun _ ↦ False) g' ∧ (reg m' .rax ≠ 0 →
      Handed C B (fun _ ↦ False) g g' m' (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat) ∧
      MallocAligned ((reg m .rdi).toNat * (reg m .rsi).toNat) (reg m' .rax) ∧
      ∀ i < (reg m .rdi).toNat * (reg m .rsi).toNat, m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = some 0))
    g st P ∨
  LibCallAt rt C A.realloc (oldBlk B g) (fun m q ↦ oldBlk B g m q ∨ err m q) no
    (fun m ↦ 0 < (reg m .rsi).toNat ∧ ∃ n0, B g (reg m .rdi) n0 ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ ∀ i < n0, ¬ scratchRet m rt.budget (reg m .rdi + BitVec.ofNat 64 i))
    (fun g' m m' ↦ ∀ n0, B g (reg m .rdi) n0 →
      (reg m' .rax = 0 → others (fun _ ↦ False) g' ∧
        ∀ i < n0, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)) ∧
      (reg m' .rax ≠ 0 → others (· = reg m .rdi) g' ∧
        Handed C B (InRange (reg m .rdi) n0) g g' m' (reg m' .rax) (reg m .rsi).toNat ∧
        MallocAligned (reg m .rsi).toNat (reg m' .rax) ∧
        BytesAt m'.dmem (reg m' .rax) (bytesOf m.dmem (reg m .rdi) (min n0 (reg m .rsi).toNat)) ∧
        (reg m' .rax ≠ reg m .rdi → ∀ n', ¬ B g' (reg m .rdi) n') ∧
        ∀ i < n0, ¬ InRange (reg m' .rax) (reg m .rsi).toNat (reg m .rdi + BitVec.ofNat 64 i) →
          C.own g' (reg m .rdi + BitVec.ofNat 64 i))) g st P ∨
  LibCallAt rt C A.posixMemalign no (fun m q ↦ InRange (reg m .rdi) 8 q ∨ err m q) no
    (fun m ↦ (∃ k, 3 ≤ k ∧ (reg m .rsi).toNat = 2 ^ k) ∧ Mapped m.dmem (reg m .rdi) 8 ∧ NoWrap (reg m .rdi) 8 ∧
      (∀ q, InRange (reg m .rdi) 8 q → ¬ scratchRet m rt.budget q) ∧ GotApart (reg m .rdi) 8 ∧
      0 < (reg m .rdx).toNat)
    (fun g' m m' ↦ others (fun _ ↦ False) g' ∧ ((reg m' .rax).setWidth 32 = 0 →
      Handed C B (fun _ ↦ False) g g' m' (BitVec.ofNat 64 (wordOf m'.dmem (reg m .rdi) 8)) (reg m .rdx).toNat ∧
        (BitVec.ofNat 64 (wordOf m'.dmem (reg m .rdi) 8)).toNat % (reg m .rsi).toNat = 0)) g st P

/-- **The program's image, as the Host places it**: the bytes of the host's sections (`Host.secs`, each at its address
for its length) but those that start at an entry of the host's library (`Host.library.entry`). On the end theorems'
host (`mkX64HostExt` of the certificate's pieces `Xs` and the library's sections `lib`) the sections are the pieces
that have a byte: the prover's functions, the read-only tables, the GOT slots, each static of `.data` and `.bss` (its
label and its bytes: `TOPOLOGY`, `POOL`, std's `DTORS` key and `ThreadId` counter among them), the paddings and the
`__tls_get_addr` stub; and the library's one-byte placeholders, one at each of its entries, which the filter drops
(they stand for the library's text, which no live block and no byte of the allocator's ever is). The directives that
only fill a gap between two sections are in no section, so the gaps (where the heap, the threads' stacks and the
library are) are not the image; `Host.secs_law` makes each section the bytes of directives of the program.

At the recorded host (`ProverAsm/P03/HostImage.lean`) this is the image's 3665 pieces with a byte (1320896 bytes), below `0x1a6da8`
(the end of `.bss`): no byte of a template of thread-locals (`.tdata` has no piece, `.tbss` no address of its own),
and the piece `[0, 16)` of the thread-locals' `@TLSLD` labels, below any mapping, so no block and no owned byte is
there. Each static the pool's threads use is a piece, so in the image, but the pool's statics are deliberately not
in `Mine`, which leaves out `L.statics`. Every byte of it is a byte the library never owns in a state in order
(`AllocCalls`' `Img`): the loaded segments, and the `[0, 16)` piece of the `@TLSLD` labels, below every mapping; every
end statement and row instantiates `AllocCalls`' image with it, and the parameter stays only inside lemmas. -/
def HostImage [Host] (q : BitVec 64) : Prop :=
  ∃ s ∈ Host.secs, ¬ Host.library.entry (Int64.ofNat s.1) ∧ InRange (BitVec.ofNat 64 s.1) s.2 q

/-- **The allocator in the thread model** (trusted of the allocator that the program is linked with, whose entries
are `A`: `glibcAlloc` at the current pin), a structure apart from `StartCalls` so that it can be dropped as a whole:
a block's size is told by its address; in a state in order the library owns no byte of a live block and none of the
program's own image `Img` (`HostImage` in every end statement and row): glibc's use of a chunk's last word as the next
chunk's `prev_size` applies only to a FREE chunk; and no live block has a byte of the image (glibc's blocks are in
its heaps and its mappings, never in the file's segments; the blocks the process holds when a theorem's run starts
included, which no other clause covers, the blocks handed out later having been the library's); at each of its
entries (`HeapPc A`) a call by any thread is
`AllocCallIn` on the thread's view and the library's state, reading `libRd` and writing `libWr` with the footprints
`heapR` and `heapW` (the thread's `errno` word `off` from its block, as `ErrnoCalls`); and a call whose contract's
premises hold returns. -/
def AllocCalls [Host] {G : Type} (rt : Runtime) (A : AllocEntries) (C : LibCalls G) (off : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (Img : BitVec 64 → Prop) : Prop :=
  (∀ g p n n', B g p n → B g p n' → n = n') ∧
  (∀ g, C.ok g → (∀ p n, B g p n → ∀ i < n, ¬ C.own g (p + BitVec.ofNat 64 i)) ∧ (∀ q, Img q → ¬ C.own g q) ∧
    ∀ p n, B g p n → ∀ i < n, ¬ Img (p + BitVec.ofNat 64 i)) ∧
  ∀ tb g st, HeapPc A st.pc →
    C.rd tb g st = libRd rt (heapR A B g st.pc) st.data ∧
      C.wr tb g st = libWr rt (heapW A B g (tb + off) st.pc) st.data ∧
      (∀ P, C.call tb g st P ↔ AllocCallIn rt A C off tb B K g st P) ∧
      (C.call tb g st (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = st.data.fsBase ∧ ∀ P, C.call tb g st P → P g' st')

/-- **The library owns no byte of the image** in a state in order (`AllocCalls`' `Img`). -/
theorem img_not_own [Host] {G : Type} {rt : Runtime} {A : AllocEntries} {C : LibCalls G} {off : BitVec 64}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt A C off B K Img)
    {g : G} (hok : C.ok g) {q : BitVec 64} (hq : Img q) : ¬ C.own g q :=
  (hA.2.1 g hok).2.1 q hq

/-- **No live block has a byte of the image** in a state in order (`AllocCalls`). -/
theorem block_not_img [Host] {G : Type} {rt : Runtime} {A : AllocEntries} {C : LibCalls G} {off : BitVec 64}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt A C off B K Img)
    {g : G} (hok : C.ok g) {p : BitVec 64} {n : Nat} (hB : B g p n) {i : Nat} (hi : i < n) :
    ¬ Img (p + BitVec.ofNat 64 i) :=
  (hA.2.1 g hok).2.2 p n hB i hi

/-- **The library hands out no byte of the image**: a block handed out from a state in order is the library's bytes
there, or `Old`'s (`realloc`'s old block), so a byte of the image in it is `Old`'s. With `Old` empty (`malloc`,
`calloc`, `posix_memalign`) the block has no byte of the image. -/
theorem handed_img [Host] {G : Type} {rt : Runtime} {A : AllocEntries} {C : LibCalls G} {off : BitVec 64}
    {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop} {Img : BitVec 64 → Prop} (hA : AllocCalls rt A C off B K Img)
    {Old : BitVec 64 → Prop} {g g' : G} {m' : MachineData} {p : BitVec 64} {n : Nat} (hok : C.ok g)
    (h : Handed C B Old g g' m' p n) {i : Nat} (hi : i < n) (hq : Img (p + BitVec.ofNat 64 i)) :
    Old (p + BitVec.ofNat 64 i) :=
  (h.2.2.1 i hi).1.resolve_left (img_not_own hA hok hq)

/-! ## Every call: no byte of the caller's unmapped; the other functions; the library's text -/

/-- **A call never unmaps memory of the caller's that it does not get back** (trusted): a byte that is data memory
where a call starts and that the library does not own where it returns is data memory there. It holds at every place
of the library, those with no contract included, which `frame` alone does not give: `frame` lets a call change its
`wr` bytes, unmapping among them. Checked against each function that unmaps:

- `free(p)`: the block may be unmapped at once (glibc `munmap`s an `mmap`ed chunk); its bytes are the library's after
  the call (`AllocCallIn`, `free`'s post `∀ i < n, C.own g' (p + i)`), so the clause holds;
- `realloc(p, n)`: the old block's bytes outside the new one are the library's after the call (`ReallocIn`'s last
  conjunct), also when it moves the block and unmaps the old chunk at once; the new block's bytes are data memory
  (`Handed.mapped`); on failure the old block is as it was;
- `pthread_create` is `Spawn`, not a `C.call`: `SpawnOk` says the same of it;
- `munmap` and `mmap64` are called only by std's backtrace symbolizer, after a panic (group B of `otherRows`): the
  clause holds of them because the library takes the symbolizer's mapping back into its own bytes (`own g'`) when it
  unmaps it. Group B has no clause of its own, and no thread stands at one in a window (the proofs' ends).

Presumed with it, together with `OwnApart (ThreadsOwn L)`: no thread of `L` ends. A thread's end lets glibc unmap its
stack and TLS block (at a later `pthread_create`, `__nptl_free_stacks`), which `OwnApart` keeps off `own`, so the two
clauses are false of a library whose thread of `L` ended. True of the pinned pool, whose workers never end, and of the
dispatcher during a call (`formal/LIMITATIONS.md`, no thread exit). -/
def MapsKept {G : Type} (C : LibCalls G) : Prop :=
  ∀ tb g st P, C.call tb g st P → C.call tb g st fun g' st' ↦ P g' st' ∧
    ∀ q, ¬ C.own g' q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome

/-- **A function of the C library that the pinned program calls, in group A of `otherRows`**: its name, the number
in RDI that it is entered with (`syscall`'s rows only), the caller's bytes that it reads (`rd`) and writes (`wr`) at
the state `m` beside its stack and the thread's `errno` word (its NAMED inputs and outputs), and the bytes of stack
below the return address that it may use beyond the runtime's budget (`stack`). -/
structure OtherRow where
  name : Label
  num : Option Nat
  rd : MachineData → BitVec 64 → Prop
  wr : MachineData → BitVec 64 → Prop
  stack : Nat

/-- **The C library's other functions that the pinned program calls on a path without a panic** (group A; trusted as
a list, kept equal to the pin's calls by `scripts/lib-calls-scan.sh`, against `scripts/lib-calls-expected.txt`). Each
row names the function's outputs by glibc 2.41's manual pages (`drafts/live/MALLOC-OTHERS.md` read all 63 of the
pin's C library symbols); `any` reads: a string, whose length is its content's, the environment (`getenv`), the
loader's tables (`dlsym`), an `iovec` array and its buffers (`writev`):

- `log10(x)`: no memory (`Log10Spec`), called in a claim (`execute_once`, asm 181598);
- `getpid()`, `sysconf(n)` (8 KiB of stack: `_SC_NPROCESSORS_ONLN` reads `/sys`'s list of CPUs into a buffer of
  1 KiB on it, and its fallback asks `sched_getaffinity` with a mask of 4 KiB on it, glibc 2.41 `getsysstats.c`),
  `close(fd)`, `lseek64(fd, o, w)`, `pthread_detach(h)`: none (`pthread_detach` of a thread that has ended gives
  its stack and descriptor back to the library; in the model no thread ends, `MapsKept`'s presumption and
  `formal/LIMITATIONS.md`, and the pin detaches, once, at asm 239179 in the pool's setup, a worker that loops
  forever);
- `sched_getaffinity(pid, size, mask)`: the `size` bytes at `mask` (RDX, RSI);
- `open64(path, flags, mode)`: reads the path; `getenv(name)`, `strlen(s)`, `dlsym(h, name)` (16 KiB of stack, the
  loader's lookup): read, write none. A FAILED `dlsym` writes the library's `dlerror` word, a thread-local of the C
  library in the caller's block of thread-local storage, which the row does not name; the pin's one lookup (std's
  `min_stack_size`, `dlsym(RTLD_DEFAULT, "__pthread_get_minstack")`, asm 239277) succeeds, glibc exporting the name
  since 2.34;
- `read(fd, buf, n)`: the `n` bytes at `buf` (RSI, RDX);
- `fstat64(fd, buf)`, `stat64(path, buf)`: the 144 bytes of a `struct stat64` at `buf` (RSI);
- `statx(fd, path, flags, mask, buf)`: the 256 bytes of a `struct statx` at `buf` (R8), none for a null `buf`;
- `getrandom(buf, n, flags)`: the `n` bytes at `buf` (RDI, RSI);
- `pthread_attr_init(a)`, `pthread_attr_setstacksize(a, n)`, `pthread_attr_destroy(a)`: the 56 bytes of a
  `pthread_attr_t` at `a` (RDI), which the last two read;
- `write(fd, buf, n)`: reads the `n` bytes at `buf`; `writev(fd, iov, k)`: reads; neither writes;
- `__xpg_strerror_r(e, buf, n)` (4 KiB of stack, glibc's message for an unknown number is formatted on it): the
  `n` bytes at `buf` (RSI, RDX);
- `syscall(318, buf, n, flags)` (`getrandom` of a library without it): the `n` bytes at `buf` (RSI, RDX);
- `syscall(332, fd, path, flags, mask, buf)` (`statx` of a library without it): the 256 bytes at `buf` (R9), none
  for a null `buf`.

`close`, `read`, `write`, `open64` and `writev` are cancellation points, where a thread may end if another cancels
it; the pin references no `pthread_cancel`, `pthread_setcancelstate`, `pthread_setcanceltype` or
`pthread_testcancel`, so no thread is cancelled: none ends at one (whether it returns is not said: `OtherCallIn`).

**Group B**, reached only behind a panic, a backtrace, a thread's end or an abort, have NO clause: at their places a
call is not constrained. That no thread stands at one in a window is what the proofs give (a claim does not panic,
the start's named ends): `_Unwind_Backtrace` and `dl_iterate_phdr` (they run a callback of the program's code),
`_Unwind_RaiseException` (it does not return), `_Unwind_DeleteException`, `_Unwind_GetDataRelBase`, `_Unwind_GetIP`,
`_Unwind_GetIPInfo`, `_Unwind_GetLanguageSpecificData`, `_Unwind_GetRegionStart`, `_Unwind_GetTextRelBase`,
`_Unwind_SetGR`, `_Unwind_SetIP` (the unwinder's, during a panic; the last two write the unwinder's context),
`getcwd`, `readlink`, `realpath` (the last hands out a block by `malloc`), `mmap64`, `munmap` (the backtrace
symbolizer), `gettid` and `syscall(186, …)` (the panic hook), `pause` (it does not return; std's stack-overflow
handler's drop, at a thread's end). `abort` and `_Unwind_Resume` are stop entries (`stopEntries`). -/
def otherRows : List OtherRow :=
  let none' : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  let any : MachineData → BitVec 64 → Prop := fun _ _ ↦ True
  [⟨"log10", none, none', none', 0⟩,
   ⟨"getpid", none, none', none', 0⟩,
   ⟨"sysconf", none, none', none', 8192⟩,
   ⟨"close", none, none', none', 0⟩,
   ⟨"lseek64", none, none', none', 0⟩,
   ⟨"pthread_detach", none, none', none', 0⟩,
   ⟨"sched_getaffinity", none, none', fun m ↦ InRange (reg m .rdx) (reg m .rsi).toNat, 0⟩,
   ⟨"open64", none, any, none', 0⟩,
   ⟨"getenv", none, any, none', 0⟩,
   ⟨"strlen", none, any, none', 0⟩,
   ⟨"dlsym", none, any, none', 16384⟩,
   ⟨"read", none, none', fun m ↦ InRange (reg m .rsi) (reg m .rdx).toNat, 0⟩,
   ⟨"fstat64", none, none', fun m ↦ InRange (reg m .rsi) 144, 0⟩,
   ⟨"stat64", none, any, fun m ↦ InRange (reg m .rsi) 144, 0⟩,
   ⟨"statx", none, any, fun m q ↦ reg m .r8 ≠ 0 ∧ InRange (reg m .r8) 256 q, 0⟩,
   ⟨"getrandom", none, none', fun m ↦ InRange (reg m .rdi) (reg m .rsi).toNat, 0⟩,
   ⟨"pthread_attr_init", none, none', fun m ↦ InRange (reg m .rdi) 56, 0⟩,
   ⟨"pthread_attr_setstacksize", none, fun m ↦ InRange (reg m .rdi) 56, fun m ↦ InRange (reg m .rdi) 56, 0⟩,
   ⟨"pthread_attr_destroy", none, fun m ↦ InRange (reg m .rdi) 56, fun m ↦ InRange (reg m .rdi) 56, 0⟩,
   ⟨"write", none, fun m ↦ InRange (reg m .rsi) (reg m .rdx).toNat, none', 0⟩,
   ⟨"writev", none, any, none', 0⟩,
   ⟨"__xpg_strerror_r", none, none', fun m ↦ InRange (reg m .rsi) (reg m .rdx).toNat, 4096⟩,
   ⟨"syscall", some 318, none', fun m ↦ InRange (reg m .rsi) (reg m .rdx).toNat, 0⟩,
   ⟨"syscall", some 332, any, fun m q ↦ reg m .r9 ≠ 0 ∧ InRange (reg m .r9) 256 q, 0⟩]

/-- The state `st` is at the entry of `row`, with its number in RDI. -/
def OtherAt [Kraken.Labels] (row : OtherRow) (st : MachineState) : Prop :=
  st.pc = Kraken.label! row.name ∧ ∀ n, row.num = some n → (reg st.data .rdi).toNat = n

/-- The runtime with the stack that `row` may use: the runtime's budget, or more. -/
def otherRt (rt : Runtime) (row : OtherRow) : Runtime := { rt with budget := max rt.budget row.stack }

/-- **A call of a group A function in the thread model** (`LibCallAt`, at the runtime `otherRt rt row`), by the thread
whose block is at `tb`, its `errno` word at `tb + off`, `B` the live blocks and `K` the live keys of the library's
state: entered as `LibCallAt` asks, its named outputs data memory off its stack, it returns to its return address
with RSP 8 higher, the callee-saved registers and the direction flag kept (clear), having written only its stack, the
`errno` word, the library's bytes and its named outputs, unmapped nothing that the library does not own after it,
kept every live block and key, and handed none of the library's bytes to the caller. That it returns is not said
(`read` on a pipe may not). -/
def OtherCallIn [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) (row : OtherRow) (tb : BitVec 64) (g : G)
    (st : MachineState) (P : G → MachineState → Prop) : Prop :=
  LibCallAt (otherRt rt row) C row.name (fun _ _ ↦ False) (fun m q ↦ row.wr m q ∨ InRange (tb + off) 4 q)
    (fun _ _ ↦ False)
    (fun m ↦ ∀ q, row.wr m q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m (otherRt rt row).budget q)
    (fun g' _ _ ↦ LiveKept B K (fun _ ↦ False) g g' ∧ ∀ q, C.own g q → C.own g' q) g st P

/-- **The C library's other functions in the thread model** (trusted): at the entry of each row of `otherRows`
(group A), a call by any thread is `OtherCallIn` on the thread's view and the library's state, reading `libRd` with
the row's `rd` and writing `libWr` with its `wr` and the thread's `errno` word (`off` from its block, as
`ErrnoCalls`), at the row's stack; and at `pthread_create`'s entry no call steps: `pthread_create` is `Spawn`
(`SpawnOk`), never a `C.call`. -/
def OtherCalls [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (off : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) : Prop :=
  (∀ row ∈ otherRows, ∀ tb g st, OtherAt row st →
    C.rd tb g st = libRd (otherRt rt row) row.rd st.data ∧
      C.wr tb g st = libWr (otherRt rt row) (fun m q ↦ row.wr m q ∨ InRange (tb + off) 4 q) st.data ∧
      ∀ P, C.call tb g st P ↔ OtherCallIn rt C off B K row tb g st P) ∧
  ∀ tb g st P, st.pc = Kraken.label! "pthread_create" → ¬ C.call tb g st P

/-- The names of group A's functions but `syscall`, and `pthread_create`. -/
def otherNames : List Label :=
  (otherRows.filter (·.num.isNone)).map (·.name) ++ ["pthread_create"]

/-- **The entries of group A and `pthread_create` are apart** from each other and from the other clauses' entries,
the same kind of premise as `LibApart`: the memory functions, `__tls_get_addr`, `syscall`, a worker's start's and the
allocator's (`startHeapAddrs`). -/
def OtherApart [Host] : Prop :=
  (otherNames.map Kraken.label!).Nodup ∧ ∀ a ∈ otherNames.map Kraken.label!,
    a ∉ [Kraken.label! "memcpy", Kraken.label! "memmove", Kraken.label! "memset", Kraken.label! "bcmp",
      Kraken.label! "__tls_get_addr", Kraken.label! "syscall"] ++ startHeapAddrs glibcAlloc

/-- The entries of the C library that the contracts name: those of each clause, `pthread_create` and `abort`. -/
def libEntries : List Label :=
  ["memcpy", "memmove", "memset", "bcmp", "__tls_get_addr", "__errno_location", "syscall", "pthread_create",
    "abort"] ++ startLabels ++
  [glibcAlloc.malloc, glibcAlloc.calloc, glibcAlloc.realloc, glibcAlloc.posixMemalign, glibcAlloc.free] ++
  otherRows.map (·.name)

/-- **The library's places `lib` are its text** (trusted of the instance, until `Host.lib`; the rebuild's `TextOk`
and `HostLib.off`, `REBUILD-TEXT-2.diff`): each function that the contracts name is at a place of `lib`
(`entries`), and the program has no code at a place of `lib`: a directive of the host with bytes at one is data,
which the machine does not run (`off`; an import's label and the placeholder bytes of the library's section pass,
`BinaryBridge.libEntry_off` shows it of P.02's host). So no instruction of the program is a library call, and std's
`abort_internal` is not the library's `abort` (`FatalStop`). No claim is made on the image's other bytes. -/
structure TextOk [Host] (lib : Int64 → Prop) : Prop where
  entries : ∀ l ∈ libEntries, lib (Kraken.label! l)
  off : ∀ k d, Host.prog[k]? = some d → 0 < Host.layout.size k → lib (Host.addrOf k) → IsData d

/-- **The C library's contracts in the thread model, at one `errno` offset** (trusted, of the library that the program
is linked with): every clause that names a thread's `errno` word takes it `off` from the thread's block, and the
pthread calls and the allocator share the live blocks `B` and keys `K`. The clauses: `memcpy`, `memmove`, `memset` and
`bcmp` (`MemCalls`), `__tls_get_addr` (`TlsCalls`), `__errno_location` (`ErrnoCalls`), the futex (`FutexCalls`), a
worker's start's pthread and `atexit` calls (`StartCalls`) and glibc's allocator with the Host's image (`AllocCalls`),
their entries apart (`LibApart`, `StartApart`); every call unmaps nothing of the caller's (`mapsKept`); the other
functions the program calls on a path without a panic (`OtherCalls`, group A of `otherRows`, their entries apart:
`OtherApart`); `lib` the library's text (`TextOk`), where a fatal end is called from.

`mem` is at `rt.loose`, the runtime with no fixed byte: a call of a memory function asks for the calling rule, and not that the bytes which the library fixed at its start (glibc's thresholds) are still in place.
So it is trusted here that no thread has changed them. -/
structure LibContracts [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (lib : Int64 → Prop) (off : BitVec 64)
    (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop) : Prop where
  mem : MemCalls rt.loose C
  tls : TlsCalls rt C off
  errno : ErrnoCalls rt C off
  futex : FutexCalls rt C off
  start : StartCalls rt C lib off B K
  alloc : AllocCalls rt glibcAlloc C off B K HostImage
  libApart : LibApart
  startApart : StartApart glibcAlloc
  mapsKept : MapsKept C
  others : OtherCalls rt C off B K
  otherApart : OtherApart
  text : TextOk lib

/-- **The library's calls meet their contracts at the `errno` offset `off`** (`LibContracts`, for some live blocks and
keys of the library's state): the one premise on the library's calls and places of `DrainEnds` and `StartSafe`, which
take it at the layout's offset, so that `__errno_location`'s word and the word the other calls may write are one; `lib`
the library's text (`TextOk`) until `Host.lib`. -/
def LibModel [Host] {G : Type} (rt : Runtime) (C : LibCalls G) (lib : Int64 → Prop) (off : BitVec 64) : Prop :=
  ∃ B K, LibContracts rt C lib off B K

/-- **A thread's `__tls_get_addr` returns its own block**: `tb` plus the offset in the `tls_index`. -/
theorem tls_own [Host] {G : Type} {lib : Int64 → Prop}
    {Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    {tb : BitVec 64} {rt : Runtime} {C : LibCalls G} {off : BitVec 64} (hC : TlsCalls rt C off) {g g' : G}
    {s : MachineState × DataMem} {s' : MachineState × List Ent} (hl : lib s.1.pc)
    (hpc : s.1.pc = Kraken.label! "__tls_get_addr") (h : Moves (arch lib C Sp) tb g s g' s') :
    reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8) := by
  have hiff := (hC tb g (view s.1 s.2) hpc).2.2
  obtain ⟨-, hc⟩ | ⟨hn, -⟩ := h.1
  · exact h.2 (fun _ s' ↦ reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8))
      (.inl ⟨hl, (hiff _).2 ⟨hpc, ((hiff _).1 hc).2.1, fun _ hr _ _ _ ↦ hr.2.2.1⟩⟩)
  · exact absurd hl hn

/-- **Two threads with two blocks get two addresses** from the same call. -/
theorem tls_two [Host] {G : Type} {lib : Int64 → Prop}
    {Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    {tb tb' : BitVec 64} {g g' g'' : G} {s : MachineState × DataMem} {s' s'' : MachineState × List Ent}
    (hl : lib s.1.pc) (hpc : s.1.pc = Kraken.label! "__tls_get_addr")
    (ht : tb ≠ tb') {rt : Runtime} {C : LibCalls G} {off : BitVec 64} (hC : TlsCalls rt C off)
    (h : Moves (arch lib C Sp) tb g s g' s')
    (h' : Moves (arch lib C Sp) tb' g s g'' s'') :
    reg s'.1.data .rax ≠ reg s''.1.data .rax := by
  rw [tls_own hC hl hpc h, tls_own hC hl hpc h']
  intro e
  exact ht (by simpa using congrArg (· - BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8)) e)

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-! ## Atomicity: what the model takes as one step -/

/-- **The step of a thread at `l`, seeing `m`, the library's state `g`, reads the byte `q`**: a byte of a read span of
its instruction, or of its library call's footprint. -/
def Reads (tb : BitVec 64) (g : G) (l : MachineState) (m : DataMem) (q : BitVec 64) : Prop :=
  (lib l.pc ∧ Call.rd tb g (view l m) q) ∨
    (¬ lib l.pc ∧ ¬ stepS Host.exe (view l m) fun _ rs _ ↦ ∀ sp ∈ rs, q ∉ addrs sp)

/-- **The step reads in one piece**: an instruction whose reads are at most one whole span (`Whole`). -/
def OnePiece (l : MachineState) (m : DataMem) : Prop :=
  ¬ lib l.pc ∧ stepS Host.exe (view l m) fun _ rs _ ↦ rs.length ≤ 1 ∧ ∀ sp ∈ rs, Whole sp = true

/-- **The proof obligation `Atomic`** on a run: each step of thread `i` that does not read in one piece (a vector,
string or misaligned load, a library call) reads only bytes that its view keeps from its previous step (or from the
start) to this one. The machine reads such a step's bytes at several moments in that window; the model at one. And a
library call's writes, which on the machine become visible before it returns, are read by no other thread's step in
that window: the model has no run in which another thread sees them half done. -/
def Atomic (r : Run (arch lib Call Spawn)) : Prop :=
  ∀ i k t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ OnePiece lib t.st ((r.s k).view (arch lib Call Spawn) i) →
    ∀ j ≤ k, (∀ j', j ≤ j' → j' < k → ¬ (r.who j' = i ∧ Step (arch lib Call Spawn) i (r.s j') (r.s (j' + 1)))) →
      (∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q →
        ((r.s j).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q) ∧
      (lib t.st.pc → ∀ q, Call.wr t.tb (r.s k).lib (view t.st ((r.s k).view (arch lib Call Spawn) i)) q →
        ∀ j', j ≤ j' → j' < k → ∀ t', (r.s j').thr (r.who j') = some t' →
          Step (arch lib Call Spawn) (r.who j') (r.s j') (r.s (j' + 1)) →
          ¬ Reads lib Call t'.tb (r.s j').lib t'.st ((r.s j').view (arch lib Call Spawn) (r.who j')) q)

/-! ## The pool's end -/

/-- **Where the pool is**: the `Pool` at `p` (its words: generation 0, counter 128, entry 256, exited 384, the job
512 to 535), the workers' array at `wp` of `T` records, and each worker's thread-local block and stack. -/
structure PoolLayout where
  p : BitVec 64
  wp : BitVec 64
  T : Nat
  /-- Thread `i`'s block of the PROGRAM's thread-local storage, `(start, size)`: the executable's static TLS block,
  which x86-64 (variant II) places directly below the thread pointer, so the block ENDS at the thread's block pointer
  (`PoolLayout.tb`, `Thr.tb`, what its `__tls_get_addr` returns: with local-dynamic relaxed in the executable, the
  thread pointer `%fs:0` itself). Every thread-local of the program is in it (`ThreadsAt`, `TlsIn`). The libraries'
  static TLS blocks, farther below, and the TCB (glibc's `struct pthread`) at the thread pointer and above are the C
  library's own bytes (`Call.own`), but for the thread's `errno` word and its `rseq` area, which have clauses of their
  own (`errnoOff`, `rseqOff`). -/
  tls : Nat → BitVec 64 × Nat
  stack : Nat → BitVec 64 × Nat
  /-- Worker `i`'s thread record: the `Arc` block of its `std::thread::Thread` (`threadBytes`, `RtState.thr`), which
  the spawn allocates before the worker runs. Its strong count (offset 0) changes at each `thread::current()` of the
  worker (its start, each `park`), and its parker word (offset `threadParker`) at each sleep and wake. It is never
  freed: the pool is leaked and no worker ends, so the count stays positive (`PoolLive`). -/
  record : Nat → BitVec 64
  /-- The distance from a thread's block pointer (`PoolLayout.tb`) to its `errno` word (4 bytes, a thread-local of
  the C library, in its static TLS block, below the program's): what `__errno_location` adds to the thread's block
  pointer (`ErrnoCalls`). One value for the process, the same for every thread: it depends on the libraries loaded. -/
  errnoOff : BitVec 64
  /-- The distance from a thread's block pointer to its `rseq` area (glibc's `__rseq_offset`, `Rseq`). One value for
  the process. -/
  rseqOff : BitVec 64
  /-- The statics and GOT slots that the pool's threads read or write while idle or starting: `syscall`'s and
  `__errno_location`'s GOT slots (233800, 233801), `pthread_setspecific`'s (233890), `ThreadId::new::COUNTER`
  (233875), std's `DTORS` (233886): `TCB-runtime.md`'s `threadSyms` and `startStatics`. -/
  statics : BitVec 64 → Prop

omit [Host] in
/-- **Thread `i`'s block pointer**: the end of its block of the program's thread-local storage (`PoolLayout.tls`), the
thread pointer: what its `__tls_get_addr` returns (`Thr.tb`). -/
def PoolLayout.tb (L : PoolLayout) (i : Nat) : BitVec 64 := (L.tls i).1 + BitVec.ofNat 64 (L.tls i).2

omit [Host] in
/-- **Thread `i`'s regions** in `L`: its block of the program's thread-local storage, its `errno` word, its `rseq`
area (`Rseq`, 32 bytes), its stack and its thread record (`L.record i`, `threadBytes`; thread 0's, which no clause
reads, is any place apart from the others). -/
def PoolLayout.regions (L : PoolLayout) (i : Nat) : List (BitVec 64 × Nat) :=
  [L.tls i, (L.tb i + L.errnoOff, 4), (L.tb i + L.rseqOff, 32), L.stack i, (L.record i, threadBytes)]

omit [Host] in
/-- **The threads' regions are apart**: for threads `i, j < L.T`, each region (`PoolLayout.regions`) does not wrap,
and two different ones, of two threads or of two kinds, share no byte (they are compared by thread and by kind, so
two equal regions are refused). This refuses a block that covers memory. -/
def LayoutApart (L : PoolLayout) : Prop :=
  (∀ i < L.T, ∀ r ∈ L.regions i, NoWrap r.1 r.2) ∧
    ∀ i < L.T, ∀ j < L.T, ∀ a b : Nat, (i, a) ≠ (j, b) → ∀ r r' : BitVec 64 × Nat, (L.regions i)[a]? = some r →
      (L.regions j)[b]? = some r' →
      ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q

/-- **The bytes an idle pool still touches** after a dispatch's end: the generation and `Pool::entry` (a late worker
reads both, `movq (%r14)` and `movq 256(%r14)`, 233803 and 233952), the workers' entries of the array (handle,
`Once`, parked), and of each WORKER (`0 < i`; thread 0, the caller, is none): its thread record (`L.record`: its
`Arc`'s counts and its parker word, of a worker started or not), its own thread-locals, its `errno` word (a futex wait
that fails writes it; it lies `L.errnoOff` from the thread's block pointer, outside its block) and its stack. Not the counter,
`exited`, the job's words or the panic slots: only a worker that joined touches those.

The set is right only for the right `L`, fixed from the setup's real layout: `(L.tls i).2` reaches every
thread-local the idle code writes (the size of the program's `PT_TLS` segment suffices), and `L.statics` holds the
statics a late start writes (`startStatics`: `ThreadId`'s `COUNTER`, `key::enable::DTORS`, the guard pages'
`SPIN_LOCK` and `LOCK`). -/
def IdleBytes (L : PoolLayout) (q : BitVec 64) : Prop :=
  InRange L.p 8 q ∨ InRange (L.p + BitVec.ofNat 64 poolEntry) 8 q ∨ InRange L.wp (workerBytes * L.T) q ∨
    (∃ i, 0 < i ∧ i < L.T ∧ (InRange (L.record i) threadBytes q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
      InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (L.stack i).1 (L.stack i).2 q))

/-- **The next opening**: `Pool::entry` holds an open count again in memory (`movq $0`, 41518 at site 205, once it
has left thread 0's buffer). -/
def Opens (L : PoolLayout) (S : Sys MachineState DataMem Ent G) : Prop :=
  ∃ v < entryClosed, WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 v

omit [Host] in
/-- **Thread `i`'s `rseq` area**: the 32 bytes of glibc's `struct rseq` at `L.rseqOff` from its block pointer (glibc's
`__rseq_offset`; measured on the recorded runs: the kernel wrote 28 of them, at `fs_base - 352`). The
kernel writes them by itself at each reschedule of the thread, which the machine does not model
(`TCB-runtime.md`, the rseq paragraph); no instruction of the program reads them (`scripts/rseq-scan.sh`). So they
are no thread's own bytes here, even where thread 0's stack or thread-local range reaches them. -/
def Rseq (L : PoolLayout) (i : Nat) (q : BitVec 64) : Prop := InRange (L.tb i + L.rseqOff) 32 q

/-- **Thread 0's bytes**, holding the heap blocks `H`: its stack, its block of thread-local storage and its `errno`
word, the program's image (`HostImage`: its code and data, `.bss` included), and the blocks of `H`; less its `rseq`
area (`Rseq L 0`), the idle pool's bytes (`IdleBytes`: the workers' entries,
records, stacks and thread-locals, the generation and `Pool::entry`) and the statics the pool's threads write
(`L.statics`). The other threads' bytes and the library's are not in it. -/
def Mine (L : PoolLayout) (H : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  (InRange (L.stack 0).1 (L.stack 0).2 q ∨ InRange (L.tls 0).1 (L.tls 0).2 q ∨
      InRange ((L.tb 0) + L.errnoOff) 4 q ∨ HostImage q ∨ ∃ b ∈ H, InRange b.1 b.2 q) ∧
    ¬ Rseq L 0 q ∧ ¬ IdleBytes L q ∧ ¬ L.statics q

omit [Host] in
/-- **The held blocks after one call of the allocator `A`** at `pc`, from the caller's data `m` to the call's end `m'`
(its memory the call's own end, as its contract speaks of it), read off the call's own arguments and result:
`malloc`, `calloc`, a `realloc` that
returns a block and a `posix_memalign` that returns `0` add the block they return, of the size asked; `free`, and a
`realloc` that moves or frees, drop the block at RDI. Any other call keeps `H`; so does `pthread_create`, whose
start block the caller hands over: a list from before a spawn must leave it out already. -/
def heldStep [Host] (A : AllocEntries) (pc : Int64) (m m' : MachineData) (H : List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) :=
  let drop := H.filter fun b ↦ b.1 ≠ reg m .rdi
  if pc = Kraken.label! A.free then drop
  else if pc = Kraken.label! A.malloc then
    if reg m' .rax = 0 then H else (reg m' .rax, (reg m .rdi).toNat) :: H
  else if pc = Kraken.label! A.calloc then
    if reg m' .rax = 0 then H else (reg m' .rax, (reg m .rdi).toNat * (reg m .rsi).toNat) :: H
  else if pc = Kraken.label! A.realloc then
    if reg m' .rax = 0 then (if reg m .rsi = 0 then drop else H) else (reg m' .rax, (reg m .rsi).toNat) :: drop
  else if pc = Kraken.label! A.posixMemalign then
    if (reg m' .rax).setWidth 32 = 0 then
      (BitVec.ofNat 64 (wordOf m'.dmem (reg m .rdi) 8), (reg m .rdx).toNat) :: H else H
  else H

open Classical in
/-- **Thread 0's held blocks along a run**, `e` moves after the moment `n`: `H` at `n`, then `heldStep` of glibc's
allocator at each of thread 0's own library calls. The holder is thread 0 only, read off its own calls: no other
thread's call adds or drops one. -/
noncomputable def Held (r : Run (arch lib Call Spawn)) (H : List (BitVec 64 × Nat)) (n : Nat) :
    Nat → List (BitVec 64 × Nat)
  | 0 => H
  | e + 1 =>
    match (r.s (n + e)).thr 0, (r.s (n + e + 1)).thr 0 with
    | some t, some t' =>
      if r.who (n + e) = 0 ∧ Step (arch lib Call Spawn) 0 (r.s (n + e)) (r.s (n + e + 1)) ∧ lib t.st.pc then
        heldStep glibcAlloc t.st.pc t.st.data t'.st.data (Held r H n e)
      else Held r H n e
    | _, _ => Held r H n e

/-- **After the end, the other threads keep off thread 0's bytes**: at the moment `k` of the run `r`, whose dispatch
ended at `n` with thread 0 holding the blocks `H`, no other thread's buffer holds a byte of
`Mine L (Held r H n (k - n))`: thread 0's stack, thread-locals, image and the blocks it holds by then; and if
another thread steps at `k`, its step leaves every such byte that the library does not own after it as it was on
its own view, and adds no entry naming one to its buffer (a store of an equal value is one). It says what they may
NOT write: a byte left out is unprotected, not wrongly promised. It speaks of what the step DOES, not of its write
spans: the model also buffers the bytes a step changed outside them (`Changed`). Reads are not excluded: reading
changes nothing for thread 0. -/
def KeepMine (L : PoolLayout) (H : List (BitVec 64 × Nat)) (r : Run (arch lib Call Spawn)) (n k : Nat) : Prop :=
  let M := Mine L (Held lib Call Spawn r H n (k - n))
  (∀ j, j ≠ 0 → ∀ e ∈ ((r.s k).buf j).flatten, ∀ x ∈ e.bytes, ¬ M x.1) ∧
    (r.who k ≠ 0 → Step (arch lib Call Spawn) (r.who k) (r.s k) (r.s (k + 1)) →
      (∀ q, M q → ¬ Call.own (r.s (k + 1)).lib q →
        ((r.s (k + 1)).view (arch lib Call Spawn) (r.who k)).get? q =
          ((r.s k).view (arch lib Call Spawn) (r.who k)).get? q) ∧
      ∀ e ∈ ((r.s (k + 1)).buf (r.who k)).flatten, e ∈ ((r.s k).buf (r.who k)).flatten ∨ ∀ y ∈ e.bytes, ¬ M y.1)

/-- **The proof obligation `LibOff`** on a run: no instruction of the program reads or writes a byte that the library
owns when it steps. -/
def LibOff (r : Run (arch lib Call Spawn)) : Prop :=
  ∀ i k t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ lib t.st.pc → stepS Host.exe (view t.st ((r.s k).view (arch lib Call Spawn) i)) fun _ rs ws ↦
      ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own (r.s k).lib a

/-- **The library owns none of the threads' own bytes** (trusted of the library that the program is linked with):
`Th`, each thread's stack, its block of thread-local storage and its `errno`, is in no state of the library a byte
the library owns. A proof of `DrainEnds`, or of a thread's start, takes it of those bytes: with a `Call` whose `own`
held a stack, `frame` would let any call rewrite that stack, and `LibOff` would fail. -/
def OwnApart (Th : BitVec 64 → Prop) : Prop := ∀ g q, Th q → ¬ Call.own g q

omit [Host] in
/-- **The threads' own bytes** in the layout `L`: for each of its `T` threads, its stack, its block of thread-local
storage and its `errno` word, `L.errnoOff` from its block pointer. `DrainEnds` asks `OwnApart` of exactly these, and ties
each to the real threads (`ThreadsAt`, `LibModel`'s `ErrnoCalls`). -/
def ThreadsOwn (L : PoolLayout) (q : BitVec 64) : Prop :=
  ∃ i < L.T, InRange (L.stack i).1 (L.stack i).2 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
    InRange ((L.tb i) + L.errnoOff) 4 q

omit [Host] in
/-- **Thread `i`'s bytes that its spawn may write** in the layout `L`: every byte of its regions
(`PoolLayout.regions`): its block of the program's thread-local storage (the loader's image of `.tdata`, zeros after
it), its `errno` word (libc's `.tbss`, which `pthread_create` zeroes in the creator's call: a thread's own, never the
library's, `ThreadsOwn`), its `rseq` area (which `start_thread` initialises), its stack and its thread record. The
libraries' other thread-locals and the TCB are the library's own bytes (`Call.own`), which the spawn may write
anyway. -/
def NewThr (L : PoolLayout) (i : Nat) (q : BitVec 64) : Prop :=
  ∃ r ∈ L.regions i, InRange r.1 r.2 q

omit [Host] in
/-- **`pthread_create` in the thread model** (trusted, of the library that the program is linked with), the threads'
layout `L`: a spawn by the thread whose block is at `tb` changes only the creator's stack below its return address
(`pthread_create`'s frame, `rt.budget` bytes: `libWr`, as a library call), the handle's word (the 8 bytes at RDI),
the creator's `errno` word (`L.errnoOff` from its block: a failed `mmap` of the stack sets it), the library's own bytes
before or after it (the new thread's descriptor, glibc's `struct pthread`) and the new thread's bytes (`NewThr L i`:
its regions, its TLS block, `errno` word, `rseq` area, stack and record, for the `i < L.T` whose block is the new
thread's, `t.tb`; a failed spawn, `o = none`, has none), so no other thread's: a worker that runs keeps its stack while
the next one is spawned; and no
byte of data memory that the library does not own after it loses its mapping. It keeps the library in order
(`Call.ok`), as every library call does (`LibCalls.ok_keep`). It does NOT say that the blocks the program holds stay
live (as `FatalEnd`'s `LiveKept` does): what rests on them relies on NO SPAWN AFTER THE POOL'S SETUP (the pinned
program's one `pthread_create` call site, asm 239167, is in POOL's setup). The creator returns as from a library
call (`LibCallAt`'s `RetOf`: at its return address, RSP 8 higher, the callee-saved registers kept, the direction flag
clear), with EAX (RAX's low 32 bits) `0` exactly when a thread was made (`o = some t`). The new thread `t` is running
at the start routine (RDX) with its argument (RCX) in RDI, the direction flag clear and RSP `8` modulo `16` (the ABI
at a function's entry: glibc's `start_thread` calls the routine), RSP's word in its stack `L.stack i`, its block
`t.tb` at `L.tls i`. Its writes reach memory at once: `Step.spawn` asks the creator's buffer empty and gives the new
thread an empty one (`Design/Run.lean`), so what the creator stored before the call is memory when the new thread
starts. `Spawn` constrained nowhere else could change any byte (the 29th read's M3); the pinned program's only
`pthread_create` is in the pool's setup (asm 239167).

Not said here, and where it is: (1) the new thread's thread-locals, the loader's image of `.tdata` with zeros after
it in its block: the machine has no FS base, the program reaching its thread-locals only through `__tls_get_addr`,
which returns `t.tb` plus the offset (`TlsCalls`), and the
words a worker's start reads are `FreshTls` of `StartSafe`'s `StartMid` at the start's entry, a premise discharged
at the pool's setup, in the block by `TlsIn`; (2) that `NewThr L i` is no running thread's: `Step.spawn` gives the new
thread a free number `j` and `ThreadsAt` puts it at `L.tb j` in every reached state, so `i = j` and no running
thread is `j`'s, the threads' regions, records among them, being apart (`ThreadsAt`'s `LayoutApart`). -/
def SpawnOk (rt : Runtime) (L : PoolLayout) : Prop :=
  ∀ tb g st g' st' o, Spawn tb g st g' st' o →
    RetOf (fun m m' ↦ SameOutside m.dmem m'.dmem (fun q ↦
        libWr rt (fun m q ↦ InRange (reg m .rdi) 8 q ∨ InRange (tb + L.errnoOff) 4 q) m q ∨
        Call.own g q ∨ Call.own g' q ∨ ∃ t, o = some t ∧ ∃ i < L.T, t.tb = (L.tb i) ∧ NewThr L i q) ∧
      SavedOff (Call.own g') m m' ∧ m'.df = false ∧ ((reg m' .rax).setWidth 32 = 0#32 ↔ o.isSome)) st.data st' ∧
    (∀ t, o = some t → ∃ i < L.T, t.tb = L.tb i ∧ t.mode = .run ∧
      t.st.pc = Int64.ofBitVec (reg st.data .rdx) ∧ reg t.st.data .rdi = reg st.data .rcx ∧ t.st.data.df = false ∧
      (rspOf t.st.data).toNat % 16 = 8 ∧ InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data) ∧
      InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data + 7#64)) ∧
    (Call.ok g → Call.ok g')

omit [Host] in
/-- **Every thread-local of the program is in each thread's block**: for every label of the program whose name ends
in `@DTPOFF` (all of them: the program's own inventory of its thread-locals, at their offsets from the block
pointer), the bytes from its place up to the block pointer lie in `L.tls i`. So the block holds each thread-local
whole, whatever its width. -/
def TlsIn [Kraken.Labels] (L : PoolLayout) : Prop :=
  ∀ i < L.T, ∀ (l : Label) (a : Int64), l.endsWith "@DTPOFF" = true → Kraken.Labels.label? l = some a →
    ∀ q, InRange (L.tb i + a.toBitVec) (0#64 - a.toBitVec).toNat q → InRange (L.tls i).1 (L.tls i).2 q

/-- **The layout is the threads'**: in every state reachable from `S0`, thread `i` is one of `L`'s `T` threads and
its block pointer is `L`'s (`Thr.tb`, which its `__tls_get_addr` returns, the end of `L.tls i`); each thread of `S0`
stands in its stack (RSP and the return address inside `L.stack i`); the threads' regions are apart
(`LayoutApart`); and every thread-local of the program is in each thread's block (`TlsIn`). -/
def ThreadsAt (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) : Prop :=
  (∀ S, Reach (arch lib Call Spawn) S0 S → ∀ i t, S.thr i = some t → i < L.T ∧ t.tb = L.tb i) ∧
    (∀ i t, S0.thr i = some t → InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data) ∧
      InRange (L.stack i).1 (L.stack i).2 (rspOf t.st.data + 7#64)) ∧
    LayoutApart L ∧ TlsIn L

omit [Host] in
/-- **The ends of the process**: a named abort (`AbortStop`, C `abort` among them from any place), or the C library ending the process (`FatalStop lib`:
`abort` called from the library's places, as `__cxa_thread_atexit_impl` without memory for its record). `Ends` applies
it to a thread's stored state, whose return slot it reads: sound, because the library's own call of `abort` wrote that
slot, within the call's stack (`FatalEnd`). Std's `abort_internal` (asm 402869, the pin's only reference to `abort`:
`scripts/abort-scan.sh`) is no such end: its return address is the program's, no place of `lib` (`TextOk.off`), and
it is called only from `std::process::abort`, a stop entry (`FatalStop`). -/
def ProcAbort [Host] (st : MachineState) : Prop := AbortStop st ∨ FatalStop lib st

omit [Host] in
/-- **The stops at which a thread ends the process, the one stop set of `DrainEnds`**: an end of the process
(`ProcAbort lib`), or a thread's thread-local key refused (`Spawn.StartRefused`: the system refused a thread its key,
at `pthread_key_create` or `pthread_setspecific`, a failure of the environment as in `PoolInitEnd.start`; any thread's
first use of a thread-local with a destructor can reach it, a worker's start and thread 0's NTT scratch among them;
it reads the place and RSI only). `DrainEnds`, `PanicStop` and the pool line's `StopBefore` all use it. -/
def EndStop [Host] (st : MachineState) : Prop := ProcAbort lib st ∨ ProverAsm.Runtime.Spawn.StartRefused st

omit [Host] in
/-- **The panic stops**: the stop entries (`AtStop`) that are not an end of the process (`EndStop`). A thread at one
is not counted as an end: they are panics, which the pool catches while the other threads run on. C `abort` is not among
them: it is a named abort (`AbortStop`), whoever calls it, so a thread there is at an end of the process. -/
def PanicStop [Host] (st : MachineState) : Prop := AtStop st ∧ ¬ EndStop lib st

/-- **The theorem that replaces `DrainSpec`, its shape**: from `S0` (thread 0 at the site's opening, each worker not
started, in its loop or asleep), with the pool at `L`, every run meets `Atomic` and `LibOff`, and `Ends` holds with
the stop entries split into the ends of the process (`EndStop`: the named aborts, the C library's fatal end and a
thread's thread-local key refused) and the panic stops (`PanicStop`):
up to the first stop
entry of any thread, each running thread with an empty buffer can step or stands at a stop entry, and after it
nothing is said of any thread (an abort ends the process, a panic does not, and that no claim panics is each job's
own obligation); in each fair run thread 0 reaches `out` for the FIRST time, or a thread ends the process in a
named abort or at a thread-local key refused. A panic is no end: a job whose claims can panic does not meet this.
Thread 0 reaches `out`
in a state of the site's invariant `I` (its registers, its direction flag and its place, with its view as memory),
the wait over (`Waited`: `Pool::entry` closed after some `j` joins and `Pool::exited` at `j`, on its view), and
`Post` of ITS VIEW (its own stores may still be buffered), `Post` being the job's own. `I` is the site's `QuietWait`
invariant, the `I` of `QuietWait Host.exe (reg m .rdi) slot m J out I` in the site's sequential proof, in which
`DrainSpecMachine` ends too. A later form may take that `QuietWait` as a premise, once the statement gains `J`,
`slot` and `m`. `L.p` is the pool's address, `DrainSpecMachine`'s `reg m .rdi` at the site's call of `drain` (the
site passes `POOL` in RDI), so `Waited L.p j` is `DrainSpecMachine`'s `Waited (reg m .rdi) j`;
never at an address of `A` on the way (P.08's cuts); and from then on, up to the next opening (`Opens`) and up to the
first state in which a thread stands at a stop entry or an end of the process (the safety clause's set, that state
included: after it nothing is said of any thread), the other
threads keep off thread 0's bytes (`KeepMine`), thread 0 holding at the end the blocks `H`, the caller's list that
the job's `Post` gives (the runtime's live blocks of the sequential view: `TCB-runtime.md`, LibraryView, "a block is
live in the view exactly if the caller holds it"). That last clause is what "Outside a dispatch" trusted. It
holds of a library that owns none of the threads' own bytes of `L` (`OwnApart`, `ThreadsOwn L`), the shape fixing
them, so no use of it can choose fewer; and `L` is tied to the real threads: each thread's block is `L`'s
(`ThreadsAt`: `Thr.tb`, which its `__tls_get_addr` returns), its stack holds its RSP at the start, and its `errno`
word is where its `__errno_location` says, the library's calls meeting their contracts at that offset
(`LibModel rt Call lib L.errnoOff`, `ErrnoCalls` among them, `lib` the library's text; the runtime's stack budget
`rt`), and `pthread_create` changes no byte of the caller's (`SpawnOk`). -/
/- The use parameters, which the end theorem fixes (30th read; `Threads/HANDOFF.md`, "Use parameters"):
   - `S0`: the site's state, with `ThreadsAt` discharged from the setup, not assumed at the top;
   - `L.p`: the pool's address, `reg m .rdi` at the site's call of `drain` (`POOL`);
   - `L.stack`, `L.tls`: the real sizes (the program's `PT_TLS` segment; a worker's usable stack, below its static
     TLS and TCB, which glibc puts at the top of the worker's stack mapping);
   - `L.statics`: lane B's rows 11 to 13 (20th read); `L.errnoOff`, `L.rseqOff`, `L.record`: the real ones;
   - `out`: the site's `DrainOutAt`, from the call's return address;
   - `I`: the site's `QuietWait` invariant (26th read); `Post`: the job's own;
   - `H`: the caller's held list, from the job's `Post` (the runtime's live blocks, LibraryView);
   - `A`: P.08's cuts; `rt`: the runtime;
   - `StartSafe`'s `Lg`: `Call.ok` (kept along runs by `ok_keep`), not `False`; its `R`: framed by `StartHyp`, the
     pool line's rely; its `F`: the complement of `StartWr`. -/
def DrainEnds (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64)
    (I : MachineState → Prop) (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64) : Prop :=
  ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
  SpawnOk Call Spawn rt L →
  (∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → Atomic lib Call Spawn r ∧ LibOff lib Call Spawn r) ∧
    Ends (arch lib Call Spawn) (EndStop lib) (PanicStop lib) S0 (fun l ↦ l.pc = out)
      (fun S ↦ ∃ t, S.thr 0 = some t ∧ I (view t.st (S.view (arch lib Call Spawn) 0)) ∧
        (∃ j < entryClosed, Waited L.p j (S.view (arch lib Call Spawn) 0)) ∧ Post (S.view (arch lib Call Spawn) 0))
      (Opens L) (KeepMine lib Call Spawn L H) (fun l ↦ l.pc ∈ A)

/-- **Checked on `arch` itself**: a later plain store to other bytes may land before an older streaming store
(M1)... -/
theorem plain_passes_nt (b b' : List (BitVec 64 × Option UInt8)) (hd : ∀ x ∈ b, ∀ y ∈ b', x.1 ≠ y.1) :
    (arch lib Call Spawn).pass ⟨b, true, false⟩ ⟨b', false, false⟩ :=
  ⟨rfl, .inl rfl, .inl rfl, hd⟩

/-- ... but not one to a byte of it. -/
theorem same_byte_keeps (a e : Ent) {x y : BitVec 64 × Option UInt8} (hx : x ∈ a.bytes) (hy : y ∈ e.bytes)
    (h : x.1 = y.1) : ¬ (arch lib Call Spawn).pass a e :=
  fun hp ↦ hp.2.2.2 x hx y hy h

/-- ... but no entry passes an `sfence`'s marker, and the marker passes nothing (M2). -/
theorem fence_holds (e : Ent) : ¬ (arch lib Call Spawn).pass fenceEnt e ∧ ¬ (arch lib Call Spawn).pass e fenceEnt :=
  ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ by rcases h.2.1 with h | h <;> exact absurd h (by decide)⟩

/-- A fenced call's streaming store passes an older plain store to other bytes ... -/
theorem fenced_passes (b b' : List (BitVec 64 × Option UInt8)) (hd : ∀ x ∈ b, ∀ y ∈ b', x.1 ≠ y.1) :
    (arch lib Call Spawn).pass ⟨b, false, false⟩ ⟨b', true, true⟩ :=
  ⟨rfl, .inr rfl, .inr rfl, hd⟩

/-- ... but no later entry passes it. -/
theorem fenced_holds (b : List (BitVec 64 × Option UInt8)) (e : Ent) :
    ¬ (arch lib Call Spawn).pass ⟨b, true, true⟩ e :=
  fun h ↦ Bool.noConfusion h.1

/-- Two plain stores of two steps keep their order. -/
theorem plain_keeps (b b' : List (BitVec 64 × Option UInt8)) :
    ¬ (arch lib Call Spawn).pass ⟨b, false, false⟩ ⟨b', false, false⟩ :=
  fun h ↦ by rcases h.2.2.1 with h | h <;> cases h

omit [Host] in
/-- `Opens` is no trivial choice: with `Pool::entry` closed, a state is not at an opening, so `KeepMine` must hold
there. -/
theorem not_opens {L : PoolLayout} {S : Sys MachineState DataMem Ent G}
    (h : WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 entryClosed) : ¬ Opens L S := by
  rintro ⟨v, hv, hw⟩
  have := hw.2.symm.trans h.2
  omega

end

end ProverAsm.Threads.X64
