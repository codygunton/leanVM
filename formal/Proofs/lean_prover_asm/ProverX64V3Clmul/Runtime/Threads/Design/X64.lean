import Bridge.ProverAsm.Statement.Runtime.Machine
import ProverX64V3Clmul.Runtime.Threads.Design.Fence
import ProverX64V3Clmul.Runtime.Threads.Design.Run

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
- **Draining steps** (`direct`): a locked instruction, `xchg` with memory, `mfence`, and the `syscall` (the futex
  and `clone` reach memory by locked instructions or full barriers in the kernel) are taken only on an empty buffer
  and write memory at once.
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
  view: it may start with the thread's own writes still buffered. Its writes are buffered as one group, one entry per
  byte, by ANY list of bytes that turns the view into the call's end and touches only its footprint `wr` and the
  bytes it changed, each marked streaming or not (`LibEntries`: glibc's large `memcpy`, `memmove` and `memset` store
  by streaming stores, which may pass the caller's older stores to other bytes); a call that drains is the case
  where they reach memory at once, which flushes can give. A call that leaves no streaming store unfenced at its
  return (`LibCalls.fenced`; `MemCalls` and `OthersFenced` say which) marks its streaming entries `fence` too: they
  may still pass the caller's older entries on other bytes, but no later entry passes them, as glibc's `sfence` after
  its last `vmovntdq` orders them (SDM vol. 3A, 11.10).
- **The C library's own memory** (`LibCalls.mem d`: the bytes the library keeps in the memory `d`, malloc's arenas
  and the chunks it holds, headers and slack included, the `dtv`s, the thread descriptors; a function of the state,
  as the runtime's `σ.own`: a freed block becomes the library's, an allocated one stops being it): a call's entry on
  a byte that the library keeps in the caller's view when the call starts lands in memory in its step (`now`),
  never through a buffer, so the library's calls take effect on its memory one after another, in the run's order
  (glibc's locks and atomics).
  The caller's own bytes that a call writes go through its buffer as above. A call reads through the caller's VIEW,
  as the machine does by store forwarding. That no instruction of the program writes a byte the library keeps is
  the obligation `LibOff`, proved, not assumed.
- **An allocation** (`malloc`, `calloc`, `realloc`, `posix_memalign`) takes its region from the library only when
  no other thread's buffer still holds a plain (not streaming) entry on a byte the library keeps or on the block it
  returns (`gives`, `Gives`): C11 7.22.3p2, a deallocation synchronizes with the allocation that returns the same
  memory, with glibc trusted to meet it. Streaming entries are not held back: a pending one may land on the new
  owner's block, and a proof excludes it by the code's `sfence`.
- A futex wait is `syscall` with RDI `202`, RDX `FUTEX_WAIT_PRIVATE` (128) or `FUTEX_WAIT_BITSET_PRIVATE` (137) and
  no time limit (R8 `0`); a wake is RDX `FUTEX_WAKE_PRIVATE` (129) of at least one. Shared (non-private) futex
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

/-- **What the library keeps is told by its own bytes**: a memory that holds the bytes that the library keeps in `d`
as `d` does has the same bytes kept, as the runtime's invariant is kept by writes outside its memory (`inv_frame`). -/
def LibMemFrame (mem : DataMem → BitVec 64 → Prop) : Prop :=
  ∀ d d', (∀ p, mem d p → d'.get? p = d.get? p) → ∀ q, mem d' q ↔ mem d q

/-- **The C library, as the thread model takes it** (trusted): `call tb st P`, a call at `st` by the thread whose
block is at `tb` returns, as one step, only to states of `P`; `rd tb st` and `wr tb st`, the bytes it reads and
writes; `mem d`, the bytes the library keeps in the memory `d` (malloc's arenas and the chunks it holds, the
threads' `dtv`s and descriptors), told by those bytes themselves (`mem_frame`). A contract whose footprint is too
small is caught: its effect outside `wr` is none (`frame`), and from a memory that agrees on its footprint it does
the same (`agree`). `fenced tb st`: the call leaves no streaming store unfenced at its return (`NtFenced` of its
runs), so no later entry of the caller passes its streaming entries (`LibEntries`). -/
structure LibCalls where
  call : BitVec 64 → MachineState → (MachineState → Prop) → Prop
  rd : BitVec 64 → MachineState → BitVec 64 → Prop
  wr : BitVec 64 → MachineState → BitVec 64 → Prop
  mem : DataMem → BitVec 64 → Prop
  mem_frame : LibMemFrame mem
  frame : ∀ tb st P, call tb st P → call tb st fun st' ↦ P st' ∧ SameOutside st.data.dmem st'.data.dmem (wr tb st)
  agree : ∀ tb st P d, call tb st P → (∀ q, rd tb st q ∨ wr tb st q → st.data.dmem.get? q = d.get? q) →
    call tb ⟨{ st.data with dmem := d }, st.pc⟩ fun st' ↦ ∃ s₁, P s₁ ∧ st'.pc = s₁.pc ∧
      st'.data = { s₁.data with dmem := st'.data.dmem } ∧
      ∀ q, rd tb st q ∨ wr tb st q → s₁.data.dmem.get? q = st'.data.dmem.get? q
  fenced : BitVec 64 → MachineState → Bool

/-- The address `pc` is the entry of `memcpy`, `memmove`, `memset` or `bcmp`. -/
def MemPc [Kraken.Labels] (pc : Int64) : Prop :=
  pc = Kraken.label! "memcpy" ∨ pc = Kraken.label! "memmove" ∨ pc = Kraken.label! "memset" ∨
    pc = Kraken.label! "bcmp"

/-- The bytes a call of `memcpy`, `memmove`, `memset` or `bcmp` at `st` reads by its contract, with the runtime's
stack budget: its stack and return address, the source (`memcpy`, `memmove`, `bcmp`'s second string), and `bcmp`'s
first string. -/
def memRd [Kraken.Labels] (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  let m := st.data; let n := (reg m .rdx).toNat
  scratchRet m rt.budget q ∨
    ((st.pc = Kraken.label! "memcpy" ∨ st.pc = Kraken.label! "memmove" ∨ st.pc = Kraken.label! "bcmp") ∧
      InRange (reg m .rsi) n q) ∨
    (st.pc = Kraken.label! "bcmp" ∧ InRange (reg m .rdi) n q)

/-- The bytes it writes: its stack below the return address, and the destination (`memcpy`, `memmove`, `memset`). -/
def memWr [Kraken.Labels] (rt : Runtime) (st : MachineState) (q : BitVec 64) : Prop :=
  let m := st.data; let n := (reg m .rdx).toNat
  scratch m rt.budget q ∨
    ((st.pc = Kraken.label! "memcpy" ∨ st.pc = Kraken.label! "memmove" ∨ st.pc = Kraken.label! "memset") ∧
      InRange (reg m .rdi) n q)

/-- **`memcpy`, `memmove`, `memset` and `bcmp` in the thread model** (trusted). At the entry of one of them, a call by
any thread is the sequential contract that the sequential proofs use (`MemCallIn`), taken on the thread's VIEW: it
reads `memRd` and writes `memWr`, and returns, as one step, to exactly the states that contract allows; `arch`
buffers its writes as `LibEntries`, in any order. The iff fixes the call's stack at `rt.budget` bytes, the least that
`MemCallIn` allows: a use with more stack passes to it. glibc's vector `memcpy` and `bcmp` read whole vectors, past
the ends of their strings: those reads change nothing and are not in `memRd`. That no other thread writes `memRd`, or
reads `memWr`, while the call runs is `Atomic`'s obligation.

The call is `fenced`: at its return no streaming store of it is unfenced, so no later entry of the caller passes its
streaming entries. OBLIGATION, not yet proved: `NtFenced` of every run of glibc's `memmove` and `memset` from its
entry to its return (the `sfence` after the last `vmovntdq` on every path; `memcpy` is `memmove`, `bcmp` stores
nothing), which lane B's sequential theorems on glibc's code (`MemmoveAvx2`, `MemsetAvx2`) are to conclude; until
then the evidence is the scan `scripts/nt-fence.py --glibc`. -/
def MemCalls [Kraken.Labels] (rt : Runtime) (C : LibCalls) : Prop :=
  ∀ tb st, MemPc st.pc →
    C.rd tb st = memRd rt st ∧ C.wr tb st = memWr rt st ∧
      (∀ P, C.call tb st P ↔ MemCallIn rt (memRd rt st) (memWr rt st) st P) ∧ C.fenced tb st = true

/-- **The other functions of the C library leave no streaming store unfenced** (trusted, by the scan): every call
at a place of the library `lib` that is not `memcpy`, `memmove`, `memset` or `bcmp` is `fenced`. OBLIGATION, not
yet proved: `scripts/nt-fence.py --glibc` finds a non-temporal store in no other function the prover calls but
through `memmove` and `memset` (calloc's clearing is `memset`'s, which fences), so their runs meet `NtFenced`. -/
def OthersFenced [Kraken.Labels] (lib : Int64 → Prop) (C : LibCalls) : Prop :=
  ∀ tb st, lib st.pc → ¬ MemPc st.pc → C.fenced tb st = true

/-- The address `pc` is the entry of an allocation: `malloc`, `calloc`, `realloc` or `posix_memalign`. -/
def AllocPc [Kraken.Labels] (pc : Int64) : Prop :=
  pc = Kraken.label! "malloc" ∨ pc = Kraken.label! "calloc" ∨ pc = Kraken.label! "realloc" ∨
    pc = Kraken.label! "posix_memalign"

/-- **The block that an allocation hands out**: the call at `l`, of `malloc`, `calloc`, `realloc` or
`posix_memalign`, returned at `l'` with a block, and the byte `q` lies in it. -/
def Gives [Kraken.Labels] (l l' : MachineState) (q : BitVec 64) : Prop :=
  (l.pc = Kraken.label! "malloc" ∧ reg l'.data .rax ≠ 0 ∧ InRange (reg l'.data .rax) (reg l.data .rdi).toNat q) ∨
  (l.pc = Kraken.label! "calloc" ∧ reg l'.data .rax ≠ 0 ∧
    InRange (reg l'.data .rax) ((reg l.data .rdi).toNat * (reg l.data .rsi).toNat) q) ∨
  (l.pc = Kraken.label! "realloc" ∧ reg l'.data .rax ≠ 0 ∧ InRange (reg l'.data .rax) (reg l.data .rsi).toNat q) ∨
  (l.pc = Kraken.label! "posix_memalign" ∧ (reg l'.data .rax).setWidth 32 = 0 ∧
    InRange (BitVec.ofNat 64 (wordOf l'.data.dmem (reg l.data .rdi) 8)) (reg l.data .rdx).toNat q)

open Classical in
/-- **A thread of the prover's process on x86-64**, with the C library's places `lib`, its calls `Call` (at the
caller's thread pointer) and `pthread_create`'s contract `Spawn`. -/
noncomputable def arch [Host] (lib : Int64 → Prop) (Call : LibCalls)
    (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop) :
    Arch MachineState DataMem Ent where
  apply := Ent.apply
  pass := Ent.Pass
  step tb s P := (lib s.1.pc ∧ Call.call tb (view s.1 s.2) fun st ↦
      ∀ es, LibEntries s.2 st.data.dmem (Call.wr tb (view s.1 s.2)) (Call.fenced tb (view s.1 s.2)) es →
        P (st, es)) ∨
    (¬ lib s.1.pc ∧ stepS Host.exe (view s.1 s.2) fun st _ ws ↦
      ∀ cs, Changed (ntAt s.1.pc) s.2 st.data.dmem ws cs →
        P (st, (if sfAt s.1.pc then [fenceEnt] else []) ++ entriesOf (ntAt s.1.pc) ws st.data.dmem ++ cs))
  ready _ _ := True
  direct l := FlushAt Host.exe l ∨ l.pc = Kraken.label! "syscall"
  wait l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧
      (reg l.data .rdx = 128#64 ∨ reg l.data .rdx = 137#64) ∧ reg l.data .r8 = 0#64
    then some (reg l.data .rsi, low32 (reg l.data .rcx)) else none
  wake l := if l.pc = Kraken.label! "syscall" ∧ reg l.data .rdi = 202#64 ∧ reg l.data .rdx = 129#64 ∧
      1 ≤ low32 (reg l.data .rcx)
    then some (reg l.data .rsi) else none
  word m a := wordOf m a 4
  spawn tb s s' o := Spawn tb (view s.1 s.2) s'.1 o ∧ s'.2 = s'.1.data.dmem
  now l m e := decide (lib l.pc ∧ e.bytes ≠ [] ∧ ∀ x ∈ e.bytes, Call.mem m x.1)
  gives l l' m e := lib l.pc ∧ AllocPc l.pc ∧ e.nt = false ∧ ∃ x ∈ e.bytes, Call.mem m x.1 ∨ Gives l l' x.1

/-- `__tls_get_addr` as one step of a thread whose block is at `tb`: its contract (`TlsGetAddrSpec`), cut to the
result; memory as it was. -/
def TlsCall [Kraken.Labels] (tb : BitVec 64) (st : MachineState) (P : MachineState → Prop) : Prop :=
  st.pc = Kraken.label! "__tls_get_addr@PLT" ∧
    ∀ st', RetOf (fun m m' ↦ reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ m'.dmem = m.dmem)
      st.data st' →
      P st'

/-- `Call` is `TlsCall` at `__tls_get_addr`'s entry. -/
def TlsCalls [Kraken.Labels] (C : LibCalls) : Prop :=
  ∀ tb st P, st.pc = Kraken.label! "__tls_get_addr@PLT" → (C.call tb st P ↔ TlsCall tb st P)

/-- **A thread's `__tls_get_addr` returns its own block**: `tb` plus the offset in the `tls_index`. -/
theorem tls_own [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb : BitVec 64} {C : LibCalls} (hC : TlsCalls C) {s : MachineState × DataMem} {s' : MachineState × List Ent}
    (hl : lib s.1.pc) (hpc : s.1.pc = Kraken.label! "__tls_get_addr@PLT") (h : Moves (arch lib C Sp) tb s s') :
    reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8) :=
  h.2 (fun s' ↦ reg s'.1.data .rax = tb + BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8))
    (.inl ⟨hl, (hC tb (view s.1 s.2) _ hpc).2 ⟨hpc, fun _ hr _ _ ↦ hr.2.2.1⟩⟩)

/-- **Two threads with two blocks get two addresses** from the same call. -/
theorem tls_two [Host] {lib : Int64 → Prop} {Sp : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
    {tb tb' : BitVec 64} {s : MachineState × DataMem} {s' s'' : MachineState × List Ent} (hl : lib s.1.pc)
    (hpc : s.1.pc = Kraken.label! "__tls_get_addr@PLT")
    (ht : tb ≠ tb') {C : LibCalls} (hC : TlsCalls C) (h : Moves (arch lib C Sp) tb s s')
    (h' : Moves (arch lib C Sp) tb' s s'') :
    reg s'.1.data .rax ≠ reg s''.1.data .rax := by
  rw [tls_own hC hl hpc h, tls_own hC hl hpc h']
  intro e
  exact ht (by simpa using congrArg (· - BitVec.ofNat 64 (wordOf s.2 (reg s.1.data .rdi + 8#64) 8)) e)

section
variable [Host] (lib : Int64 → Prop) (Call : LibCalls)
  (Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop)

/-! ## Atomicity: what the model takes as one step -/

/-- **The step of a thread at `l`, seeing `m`, reads the byte `q`**: a byte of a read span of its instruction, or of
its library call's footprint outside the library's own memory (whose atomicity is the library's). -/
def Reads (tb : BitVec 64) (l : MachineState) (m : DataMem) (q : BitVec 64) : Prop :=
  (lib l.pc ∧ Call.rd tb (view l m) q ∧ ¬ Call.mem m q) ∨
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
      (∀ q, Reads lib Call t.tb t.st ((r.s k).view (arch lib Call Spawn) i) q →
        ((r.s j).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q) ∧
      (lib t.st.pc → ∀ q, Call.wr t.tb (view t.st ((r.s k).view (arch lib Call Spawn) i)) q →
        ¬ Call.mem ((r.s k).view (arch lib Call Spawn) i) q →
        ∀ j', j ≤ j' → j' < k → ∀ t', (r.s j').thr (r.who j') = some t' →
          Step (arch lib Call Spawn) (r.who j') (r.s j') (r.s (j' + 1)) →
          ¬ Reads lib Call t'.tb t'.st ((r.s j').view (arch lib Call Spawn) (r.who j')) q)

/-! ## The pool's end -/

/-- **Where the pool is**: the `Pool` at `p` (its words: generation 0, counter 128, entry 256, exited 384, the job
512 to 535), the workers' array at `wp` of `T` records, and each worker's thread-local block and stack. -/
structure PoolLayout where
  p : BitVec 64
  wp : BitVec 64
  T : Nat
  tls : Nat → BitVec 64 × Nat
  stack : Nat → BitVec 64 × Nat
  /-- The statics and GOT slots that the pool's threads read or write while idle or starting: `syscall`'s and
  `__errno_location`'s GOT slots (233800, 233801), `pthread_setspecific`'s (233890), `ThreadId::new::COUNTER`
  (233875), std's `DTORS` (233886): `TCB-runtime.md`'s `threadSyms` and `startStatics`. -/
  statics : BitVec 64 → Prop

/-- **The bytes an idle pool still touches** after a dispatch's end: the generation and `Pool::entry` (a late worker
reads both, `movq (%r14)` and `movq 256(%r14)`, 233803 and 233952), the workers' records (parked, handle, `Once`),
their parker words, and each worker's own thread-locals and stack. Not the counter, `exited`, the job's words or the
panic slots: only a worker that joined touches those. -/
def PoolIdle (L : PoolLayout) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange L.p 8 q ∨ InRange (L.p + BitVec.ofNat 64 poolEntry) 8 q ∨ InRange L.wp (workerBytes * L.T) q ∨
    (∃ i < L.T, InRange (parkerOf d L.wp i) 4 q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
      InRange (L.stack i).1 (L.stack i).2 q)

/-- **The next opening**: `Pool::entry` holds an open count again in memory (`movq $0`, 41518 at site 205, once it
has left thread 0's buffer). -/
def Opens (L : PoolLayout) (S : Sys MachineState DataMem Ent) : Prop :=
  ∃ v < entryClosed, WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 v

/-- **The step of a thread at `l`, seeing `m`, writes no byte of `F`**: its library call's footprint, or its
instruction's write spans. -/
def WritesOff (tb : BitVec 64) (l : MachineState) (m : DataMem) (F : BitVec 64 → Prop) : Prop :=
  (lib l.pc → ∀ q, Call.wr tb (view l m) q → ¬ F q) ∧
    (¬ lib l.pc → stepS Host.exe (view l m) fun _ _ ws ↦ ∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ F a)

/-- **After the end, the other threads keep off the job**: no other thread's next step writes, and no other
thread's buffer holds, a byte that an idle pool does not touch (`PoolIdle`, `L.statics`) and that is not the
library's (`Call.mem`): the job's memory, this dispatch's counter words, the caller's frame. Reads are not excluded:
a late worker may read what an idle pool reads, and reading changes nothing for thread 0. -/
def Keep (L : PoolLayout) (S : Sys MachineState DataMem Ent) : Prop :=
  let F := fun q ↦ ¬ PoolIdle L S.mem q ∧ ¬ L.statics q ∧ ¬ Call.mem S.mem q
  ∀ j t, j ≠ 0 → S.thr j = some t → WritesOff lib Call t.tb t.st (S.view (arch lib Call Spawn) j) F ∧
    ∀ e ∈ (S.buf j).flatten, ∀ x ∈ e.bytes, ¬ F x.1

/-- **The proof obligation `LibOff`** on a run: no instruction of the program writes a byte that the library keeps
in the thread's view when it steps. With it, the library's bytes are never in a buffer by the program's doing, and a
call that reads them through its view reads what the library wrote. -/
def LibOff (r : Run (arch lib Call Spawn)) : Prop :=
  ∀ i k t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ lib t.st.pc → WritesOff lib Call t.tb t.st ((r.s k).view (arch lib Call Spawn) i)
      (Call.mem ((r.s k).view (arch lib Call Spawn) i))

/-- **The theorem that replaces `DrainSpec`, its shape**: from `S0` (thread 0 at the site's opening, each worker not
started, in its loop or asleep), with the pool at `L`, every run meets `Atomic` and `LibOff`, and `Ends` holds: each running thread
with an empty buffer can step or has ended the process in a named abort (`AbortStop`): a panic's stop entry is NO
end, for any thread, so a job whose claims can panic does not meet it; in each fair run thread 0 reaches `out` for the
FIRST time with `Post` of ITS VIEW (its own stores may still be buffered), `Post` being the job's own; never at an
address of `A` on the way (P.08's cuts); and from then on, up to the next opening (`Opens`), the other threads keep
off the job (`Keep`). That last clause is what `TCB-runtime.md`'s "Outside a dispatch" trusted. -/
def DrainEnds (L : PoolLayout) (S0 : Sys MachineState DataMem Ent) (out : Int64) (Post : DataMem → Prop)
    (A : List Int64) : Prop :=
  (∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → Atomic lib Call Spawn r ∧ LibOff lib Call Spawn r) ∧
    Ends (arch lib Call Spawn) AbortStop AbortStop S0 (fun l ↦ l.pc = out)
      (fun S ↦ Post (S.view (arch lib Call Spawn) 0)) (Keep lib Call Spawn L) (Opens L) (fun l ↦ l.pc ∈ A)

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
/-- `Opens` is no trivial choice: with `Pool::entry` closed, a state is not at an opening, so `Keep` must hold there. -/
theorem not_opens {L : PoolLayout} {S : Sys MachineState DataMem Ent}
    (h : WordAt S.mem (L.p + BitVec.ofNat 64 poolEntry) 8 entryClosed) : ¬ Opens L S := by
  rintro ⟨v, hv, hw⟩
  have := hw.2.symm.trans h.2
  omega

end

end ProverAsm.Threads.X64
