import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.ReadyShared
import ProverAsm.Model.Segments.EventsFit
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverAsm.Runtime.X64.EnvLookup.Env
import ProverAsm.Runtime.X64.Hrk.EntropyAt
import ProverX64V3Clmul.Runtime.TraceOff
import ProverX64V3Clmul.Shim.P08.ExitHost
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_execute` as a closed text

**Draft of the text for `Bridge/ProverAsm/Statement/Prove.lean`.** Its definitions stand here until the maintainer decides on them. `ExecuteCorrect` takes no parameter.

**The state of the process is not spelled out for a later call.** The text says instead that there is an invariant `Ready` with three properties: the state in which the process starts has it; the caller's own steps keep it; and each call of Execute from a state that
has it returns as it should, or comes to an end with a name, and a return has it again. So the text speaks of the first call and of each later one, and no one can choose an empty `Ready`, as the start must have it.
`Ready` has a second argument, the bytes `K` that the prover keeps. A reader sees from the text which bytes these can be: at the start the prover's file and its variables; after a call, what was kept before, the C library's memory, or memory that was not there.

**An end counts only inside the call.** The place that the text names is the first one at which the execution leaves the call, or a place before it. Leaving is to be at the return address, at whatever RSP. So a wrong answer is not excused by memory that runs out later, in the caller's code or in its next call.

**What a wrong prover could hide behind each end.** The text was read once for this question alone.

- `memory`: a wrong size. If the prover asks for far too much and the C library rightly gives nothing, this is an end. The text has no bound on the sizes;
- `taskMemory`: the same, and more: inside a dispatch a jump to the handler with no request at all is an end, as the request of another thread is not shown;
- `processors`: a wrong size, or a wrongly formed request of the counting code to the system that gets no answer. A wait for another thread is no end: a `syscall` counts only with the numbers of `getrandom` and `statx`, so not a futex wait;
- `threads`: a wrong number of threads. If the prover asks for more threads than it should and the system refuses one, this is an end. What becomes of the threads made before is not said. The failed call stands on a possible run from the setup's entry to this very state, which need not be `r` (`Answered`); for a new thread that can not set its thread-local key (`start`) no cause is shown at all. That a thread is never joined is no fault here: the pool's threads live as long as the process;
- `refused`, `silent`: a needless request. The request is std's own, in `hashmap_random_keys`, and the failure is the one of that request;
- `again`: the same. Each answer to this request asks for the same request again, so a loop that had its bytes and asks once more is no end.

A wait for ever anywhere else, such as for a task of the pool, is no end.

`Closed.lean` has the proof (`executeCorrect_of`), from `EntryReturn`. `Example.lean`: the premises hold together at a first call, and at the same call once more after a return. `Wrong.lean`: an entry that returns a wrong status does not meet the text, nor does one
that returns properly and has written a byte outside, nor one that waits for ever, nor one that returns with a wrong RSP.
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Segments (eventsFit)
open Frozen.P08 (exitHost)
open ProverAsm.Runtime.Hrk (Asks EntropyAt HrkCallsWith LeafSite OwnRsp Seen hashmapRandomKeysLabel)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom CallOff LibDf LibraryAnswers RuntimeCode Trace runtimeCode_iff)
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)
open ProverX64V3Clmul.Hints (tableLabel)

/-! ## The process -/

/-- **A thread of a process that uses the prover**: the C library's model `rt`, the thread's block of thread-local storage at `tb`, the place `off` of the prover's `SCRATCH` in such a block, and the stack `Sw` that a worker thread gives a job.
All calls of the prover in the process are from this one thread, one after the other. -/
structure Thread where
  rt : Runtime
  tb : BitVec 64
  off : Nat
  Sw : Nat

/-- **The data of the pinned code**: its constants, its relocated words, the library functions and thread-locals that it names, and its variables. -/
def pinnedImage : Image := proveImageAll.add execOnly

section
variable [Host] (p : Thread)

/-- **The pinned code is in the program**, each function at its label. -/
def CodeLoaded : Prop := ∀ f ∈ X64.proverFunctions ++ X64.proverFunctionsMain, ∃ k, Placed f.2 k

/-- **The linker's placement**: the objects of the data do not overlap and are aligned (`ImageLink`), and the variables that the code tests for the null address are not at the address 0. -/
structure Placement : Prop where
  link : ImageLink pinnedImage p.tb
  positive : ∀ l ∈ [tableLabel, Build.X64.gPowTablesLabel], addrOf l ≠ 0
  aligned : (addrOf tableLabel).toNat % 8 = 0

/-- **The C library and the kernel do what their contracts say**, and so does the thread pool:

- `answers`: each answer of the C library to a call is the call's return, as the contract of the function says;
- `code`: the contracts of the pool's two setups, of `drain`, of `Once::call` and of one entry of the linkage table. They are code of the linked file;
- `profile`: the environment does not set `DBG_PROF`. -/
structure Library : Prop where
  answers : LibraryAnswers p.rt p.rt.budget p.tb
  code : RuntimeCode p.rt p.rt.budget p.Sw p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off
  profile : GetenvDbgProfSpec p.rt p.rt.budget

variable {p} in
/-- The contracts of the runtime follow. -/
theorem Library.contracts (h : Library p) : RuntimeContracts p.rt p.rt.budget p.Sw p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off := h.code.contracts h.answers

variable {p} in
/-- So does that `bcmp` and the setups return with the direction flag clear. -/
theorem Library.flag (h : Library p) : LibDf p.rt p.rt.budget p.tb p.off := h.code.libDf h.answers

/-- **`Library` is the contracts of the runtime, the flag and the environment, with `LibraryAnswers` beside them.** It asks for nothing else. -/
theorem library_iff : Library p ↔ (RuntimeContracts p.rt p.rt.budget p.Sw p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off ∧ LibDf p.rt p.rt.budget p.tb p.off ∧ GetenvDbgProfSpec p.rt p.rt.budget) ∧ LibraryAnswers p.rt p.rt.budget p.tb :=
  ⟨fun h ↦ ⟨⟨h.contracts, h.flag, h.profile⟩, h.answers⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h4, (runtimeCode_iff h4).2 ⟨h1, h2⟩, h3⟩⟩

/-- **The prover's own bytes in the process**: its data with the calling thread's variables, and the words through which it calls the C library. -/
def Thread.file (q : BitVec 64) : Prop := InRegions (imageRegions pinnedImage p.tb) q ∨ ¬ GotApart q 1

/-- **The process before its first call of the prover**, the C library at the state `σ`. `m` matters for its memory only.

- `file`, `loader`: the constants are as in the file, and the loader has filled in the addresses;
- `there`, `apart`: the prover's data is in memory, and is neither the C library's nor in a heap block;
- `fresh`, `thread`: the prover's variables have their first values, in the calling thread too;
- `hole`: nothing is at an address from `2 ^ 62` to `2 ^ 63`, true of each x86-64 process;
- `library`: the C library's memory is as its model says. -/
structure Started (σ : RtState) (m : MachineData) : Prop where
  file : FileAt pinnedImage m.dmem
  loader : LoaderAt pinnedImage p.off m
  there : ∀ r ∈ imageRegions pinnedImage p.tb, Mapped m.dmem r.1 r.2
  apart : ∀ q, InRegions (imageRegions pinnedImage p.tb) q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  fresh : FirstState pinnedImage p.tb m.dmem
  thread : ProcessStart σ p.tb p.off m.dmem
  hole : HoleUnmapped m.dmem
  library : RtAt p.rt σ m.dmem

/-- **What the caller does between two calls**, from `m` to `m'`: anything that leaves the kept bytes `K` and the heap blocks that hold them alone (`Quiet`), and the hole empty. It may allocate, write, and free its own blocks.
**Open, `LateWrites`**: a worker thread of the pool can write its own words after the return, when it starts late or goes to sleep. Such a write is not in `Between`. -/
structure Between (K : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (σ' : RtState) (m' : MachineData) : Prop where
  quiet : Quiet σ σ' m.dmem m'.dmem K
  hole : HoleUnmapped m'.dmem
  library : RtAt p.rt σ' m'.dmem

/-! ## The call -/

/-- **One call**: the input `x` in the memory `R`, the output's buffer `buf` of `cap` words, `n` bytes of stack. -/
structure Args where
  x : Input
  R : BitVec 64 → Prop
  buf : BitVec 64
  cap : Nat
  n : Nat

/-- **A proper call of `leanvm_prover_execute`** from the state `m`, where the prover keeps the bytes `K`:

- `valid`, `hints`, `input`: a valid input in memory; no instruction's hints look at more than `2 ^ 30 - 8` cells;
- `output`, `width`, `wrap`: the output's struct, which names a buffer of fewer than `2 ^ 32` words;
- `align`, `flag`: the x86-64 calling convention;
- `outside`: the return address is not in the prover's own code;
- `thread`: the calling thread's own thread pointer, the FS base, is the host's `Host.tp`. `ExecuteCorrect` is for every host, so for every base: this names the base, it does not fix one;
- `back`: the return address is not an entry of the C library. This leaves out a caller that jumps to the prover with a library function as the place to return to (a tail call set up to go on in the library). The rest of the library's
  section need not be named: only at an entry is the library's answer a step;
- `stack`, `room`: `n` bytes of stack: 32 KiB more than the C library's functions take. A worker's stack has 8224 bytes more;
- `apart`: the input, the struct, the buffer and the stack do not overlap;
- `own`, `heap`: none of them is the C library's or kept by the prover, and no heap block is on the stack. -/
structure Proper (K : BitVec 64 → Prop) (σ : RtState) (a : Args) (m : MachineData) : Prop where
  valid : ValidInput a.x
  hints : eventsFit a.x.adv = true
  input : InputAt a.R m.dmem (reg m .rdi) a.x
  output : OutputAt m.dmem (reg m .rsi) a.buf a.cap 8
  width : a.cap < 2 ^ 32
  wrap : NoWrap (reg m .rsi) 32
  align : (rspOf m).toNat % 16 = 8
  flag : m.df = false
  outside : ∀ f ∈ X64.proverFunctions ++ X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, retOf m ≠ Host.addrOf (k + i)
  thread : m.fsBase = Host.tp
  back : ¬ Host.library.entry (retOf m)
  stack : StackOk m a.n
  room : p.rt.budget + 32768 ≤ a.n ∧ p.rt.budget + 8224 ≤ p.Sw
  apart : (∀ q, a.R q → ¬ InRange (reg m .rsi) 32 q ∧ ¬ InRange a.buf (8 * a.cap) q ∧ ¬ scratchRet m a.n q) ∧
    (∀ q, InRange (reg m .rsi) 32 q → ¬ InRange a.buf (8 * a.cap) q ∧ ¬ scratchRet m a.n q) ∧ ∀ q, InRange a.buf (8 * a.cap) q → ¬ scratchRet m a.n q
  own : ∀ q, CallByte a.n 8 a.R a.buf a.cap m q → ¬ σ.own q ∧ ¬ K q
  heap : StackOffLive σ (rspOf m - BitVec.ofNat 64 a.n) (a.n + 8)

/-! ## The ends -/

/-- **A request for memory at `st`**, of more than zero bytes, to the C library. `posix_memalign` counts only with an alignment that it takes: for another one it refuses, however much memory there is. -/
def AsksMemory (st : MachineState) : Prop :=
  (st.pc = Kraken.label! ("malloc" : Label) ∧ 0 < (reg st.data .rdi).toNat) ∨
  (st.pc = Kraken.label! ("realloc" : Label) ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! ("calloc" : Label) ∧ 0 < (reg st.data .rdi).toNat ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! ("posix_memalign" : Label) ∧ (∃ k, 3 ≤ k ∧ (reg st.data .rsi).toNat = 2 ^ k) ∧ 0 < (reg st.data .rdx).toNat)

/-- **The request at `a` got no memory**, `b` its return: `posix_memalign` returns an error number in EAX, each other function the null pointer. -/
def GotNone (a b : MachineState) : Prop :=
  (a.pc ≠ Kraken.label! ("posix_memalign" : Label) ∧ reg b.data .rax = 0#64) ∨ (a.pc = Kraken.label! ("posix_memalign" : Label) ∧ (reg b.data .rax).setWidth 32 ≠ 0#32)

/-- **The place `b` is the first return of the call that `r` makes at `a`.** With a library that answers in one step it is `b = a + 1`. -/
def FirstBack (r : Nat → MachineState) (a b : Nat) : Prop := BackFrom (r a).data (r b) ∧ ∀ l, a < l → l < b → ¬ BackFrom (r a).data (r l)

/-- **Between its places `i` and `j` the execution `r` asked for memory and got none.** The answer is the first return of the request (`FirstBack`): a later state at the same place, such as the return of another call, does not count. -/
def NoMemory (r : Nat → MachineState) (i j : Nat) : Prop :=
  ∃ a b, i ≤ a ∧ a < b ∧ b ≤ j ∧ AsksMemory (r a) ∧ FirstBack r a b ∧ GotNone (r a) (r b)

/-- **The code is at the entry of one of Rust's handlers for a failed allocation**, which end the process. -/
def AtHandler (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st

/-- **At its place `b` the execution `r` has not left the call yet**, with which it starts: no place before `b` is at the call's return address, at whatever RSP. -/
def NotLeft (r : Nat → MachineState) (b : Nat) : Prop := ∀ l < b, (r l).pc ≠ retOf (r 0).data

/-- **At its place `j` the execution `r` is inside a call of the function `f`**, which it entered at `i`: after `i` and up to `j` it has not come to the return address of this call, at whatever RSP. -/
def Inside (r : Nat → MachineState) (f : Label) (i j : Nat) : Prop := i ≤ j ∧ (r i).pc = Kraken.label! f ∧ ∀ b, i < b → b ≤ j → (r b).pc ≠ retOf (r i).data

/-- **The call that `r` makes at `i` never comes to its return address**, as long as `r` has not left the call with which it starts. -/
def Stays (r : Nat → MachineState) (i : Nat) : Prop := ∀ b, i < b → NotLeft r b → (r b).pc ≠ retOf (r i).data

/-- **The request that `r` makes at `j` to a C library function has no return**, as long as `r` has not left the call with which it starts. -/
def Silent (r : Nat → MachineState) (j : Nat) : Prop := ∀ b, j < b → NotLeft r b → ¬ BackFrom (r j).data (r b)

/-- **The call of `l` that `r` makes at `j` is answered for ever with "ask again"**: each return to it from `j` on has such a result, and there is always one more. `e`: the address of `errno`. -/
def AskedAgain (e : BitVec 64) (r : Nat → MachineState) (j : Nat) (l : Label) : Prop :=
  (∀ b, j < b → BackFrom (r j).data (r b) → Asks e l (r b).data) ∧ ∀ N, ∃ b, N ≤ b ∧ BackFrom (r j).data (r b)

/-- **At `j` the execution `r` asks the system for random bytes**, by a call of `l` from the code of std's `hashmap_random_keys` or of its `File::open_c`, on the stack of the call of `hashmap_random_keys` that `r` made at `i`. -/
def RandomRequest (r : Nat → MachineState) (i j : Nat) (l : Label) : Prop :=
  ∃ kh ko, Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh ∧ Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧ i ≤ j ∧ (r i).pc = Kraken.label! hashmapRandomKeysLabel ∧
    (r j).pc = Kraken.label! l ∧ LeafSite kh ko l (retOf (r j).data) ∧ OwnRsp (r i).data (rspOf (r j).data)

/-- The text says nothing of the system's answers beyond the contracts. -/
def anyAnswer : Seen := ⟨fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True⟩

/-- **Where the code that counts the processors can end**, entered at the place `i` of `r`. The cases are those of its contract (`TopologyInitEnd`), but each is one of `r` itself:

- `memory`: a request for memory got none, and the code is at a handler for it;
- `request`: a request to the system has no answer, or is asked again for ever. For `syscall` it is `getrandom` (318) or `statx` (332);
- `mounts`: std reads `/proc/self/mountinfo` for ever: a file without an end;
- `mount`: a cgroup is mounted at a path with no name in it, such as `/`. There std can look for the parent for ever. -/
inductive CountEnd (e : BitVec 64) (r : Nat → MachineState) (i j : Nat) : Prop
  | memory (none : NoMemory r i j) (at_ : AtHandler (r j))
  | request {l : Label} (call : l ∈ topoRequests ∧ (r j).pc = Kraken.label! l) (kind : l = "syscall" → (reg (r j).data .rdi).toNat = 318 ∨ (reg (r j).data .rdi).toNat = 332) (no : Silent r j ∨ AskedAgain e r j l ∧ ∀ b, NotLeft r b)
  | mounts {k : Nat} (at_ : (r j).pc = Kraken.label! Topo.findMountLabel) (code : Host.prog[k]? = some (.label Topo.findMountLabel))
      (reads : ∀ N, ∃ b, N ≤ b ∧ j ≤ b ∧ (r b).pc = Kraken.label! "read" ∧ retOf (r b).data = Host.addrOf (k + 155) ∧ rspOf (r b).data + 656#64 = rspOf (r j).data) (never : ∀ b, NotLeft r b)
  | mount (at_ : (r j).pc = Kraken.label! Topo.PathFwd.startsWithLabel)
      (noName : ∀ n < (reg (r j).data .rcx).toNat, ∃ c, (r j).data.dmem.get? (reg (r j).data .rdx + BitVec.ofNat 64 n) = some c ∧ (c = 47 ∨ c = 46))

/-- **The ends of an execution `r` that are no return**, at its place `j`; `r` starts at the call. `e`: the address of `errno`. The head of this file says what a wrong prover could hide behind each.

- `memory`: the execution asked for memory, got none, and is at a handler for it;
- `taskMemory`: inside a dispatch to the thread pool (`drain`), the execution is at such a handler. **The request can be another thread's, and `r` is the states of one thread, so the text does not show it**. That a request of a claim got no memory comes with the theorem on the threads;
- `processors`: on the first use of the thread pool, in the code that counts the processors, which never returns (`CountEnd`);
- `threads`: on the first use of the thread pool, in the code that makes the threads, which never returns: a request for memory of this execution got none, the library answered with `abort` in a call that records a destructor (glibc does so when it gets no memory for the record), or the system refused a thread, its attributes or its thread-local key, or has too many processors or thread ids (`PoolInitEnd`);
- `refused`: std panicked in `hashmap_random_keys`, as a request for random bytes of this execution failed: `getrandom` with an error for which std has no other way, or there is no `getrandom` and `/dev/urandom` failed (`EntropyAt`);
- `silent`: a request for random bytes has no answer;
- `again`: a request for random bytes is answered for ever with "ask again", and the call never returns. -/
inductive End (e : BitVec 64) (r : Nat → MachineState) (j : Nat) : Prop
  | memory (none : NoMemory r 0 j) (at_ : AtHandler (r j))
  | taskMemory {i : Nat} (inside : Inside r drainLabel i j) (at_ : AtHandler (r j))
  | processors {i : Nat} (first : PoolUninit (r 0).data.dmem) (inside : Inside r topologyInitLabel i j) (never : Stays r i) (at_ : CountEnd e r i j)
  | threads {i : Nat} (first : PoolUninit (r 0).data.dmem) (inside : Inside r poolInitLabel i j) (never : Stays r i) (at_ : PoolInitEnd (r i) (r j)) (asked : AtAllocFailure (r j) → AtHandler (r j) ∧ NoMemory r i j)
  | refused {i : Nat} (order : i ≤ j) (at_ : EntropyAt r i anyAnswer e (r i).data j)
  | silent {i : Nat} {l : Label} (request : RandomRequest r i j l) (no : Silent r j)
  | again {i : Nat} {l : Label} (request : RandomRequest r i j l) (no : AskedAgain e r j l) (never : ∀ b, NotLeft r b)

/-! ## The return -/

/-- **A proper return of the call from `m`** at the place `j` of the execution `r`:

- `outcome`, `refused`: the status, and what is written into the output (`ExecuteOutcome`); status 4, "out of memory", only after a request for memory in this call that got none;
- `back`, `saved`, `flag`: the x86-64 calling convention;
- `memory`: only these bytes may have changed: the output's `length` and `fault_pc`, the buffer, the stack, the C library's memory, the bytes that the prover keeps, and memory that was not there;
- `mapped`: memory that was there still is, but for the C library's and the kept bytes;
- `kept`: the prover now keeps the bytes `K'`: what it kept before, or memory that was the C library's or was not there;
- `heap`: each heap block that had no kept byte is still there;
- `own`, `blocks`: the C library's memory and the new heap blocks are what was the library's, what was kept, or memory that was not there;
- `library`, `hole`, `apart`: the C library's memory is as its model says, the hole is empty, and no kept byte is the library's. So the caller can go on, and call again. -/
structure Returned (K : BitVec 64 → Prop) (σ : RtState) (a : Args) (m : MachineData) (K' : BitVec 64 → Prop) (σ' : RtState) (r : Nat → MachineState) (j : Nat) : Prop where
  back : BackFrom m (r j)
  outcome : ExecuteOutcome a.x (reg m .rsi) a.buf a.cap (r j).data.dmem (status (r j).data)
  refused : status (r j).data = 4 → NoMemory r 0 j
  saved : ∀ g, calleeSaved g = true → reg (r j).data g = reg m g
  flag : (r j).data.df = false
  memory : SameOutside m.dmem (r j).data.dmem fun q ↦ OutRegion (reg m .rsi) a.buf a.cap 8 q ∨ InRange (rspOf m - BitVec.ofNat 64 a.n) a.n q ∨ σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  mapped : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ K q → ((r j).data.dmem.get? q).isSome
  kept : ∀ q, K' q → K q ∨ σ.own q ∨ (m.dmem.get? q).isNone
  heap : ∀ b ∈ σ.live, (∃ q, InRange b.1 b.2 q ∧ K q) ∨ b ∈ σ'.live
  own : ∀ q, σ'.own q → σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  blocks : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ K q ∨ (m.dmem.get? q).isNone
  library : RtAt p.rt σ' (r j).data.dmem
  hole : HoleUnmapped (r j).data.dmem
  apart : ∀ q, K' q → ¬ σ'.own q

end

/-! ## The end statement -/

/-- **The C library keeps off the return address `R`** of a call, on the execution `r`:

- `library`: its contracts hold also in the program that has data in place of the code at `R` (`exitHost`). So no function of the library, of the kernel or of the pool runs the code at `R` on its way;
- `random`: the five functions for random bytes do what their contracts say when they return, and while one of them runs, `r` is not at `R`. `e`: the address of `errno`. -/
structure KeepsOff [Host] (p : Thread) (R : Int64) (r : Nat → MachineState) (e : BitVec 64) : Prop where
  library : @Library (exitHost [R]) p
  random : @HrkCallsWith (exitHost [R]) p.rt (CallOff (· ∈ [R]) r) (fun _ _ _ _ ↦ True) p.rt.budget e anyAnswer

/-- **Each proper call of the code at `entry` is right**, in the process of the thread `p`. There is an invariant `Ready` of the C library's state, the kept bytes and the memory:

- it holds when the process starts, where the prover keeps its own file's bytes;
- the caller's own steps between two calls keep it;
- **from a state that has it, each execution `r` of a proper call comes to a place `j`, and has not been at the return address before `j`, where it returns properly, in a state that has `Ready` again, or is at one of the ends of `End`.** So the first time that the execution comes to
  the return address, at whatever RSP, it has returned properly, or an end stands before. -/
def CallsCorrect [Host] (p : Thread) (entry : Int64) : Prop :=
  ∃ Ready : RtState → (BitVec 64 → Prop) → MachineData → Prop,
    (∀ σ m, Started p σ m → Ready σ p.file m) ∧
    (∀ σ K m σ' m', Ready σ K m → Between p K σ m σ' m' → Ready σ' K m') ∧
    ∀ σ K m a, Ready σ K m → Proper p K σ a m →
      ∀ (r : Nat → MachineState) (e : BitVec 64), Trace r → r 0 = ⟨m, entry⟩ → KeepsOff p (retOf m) r e →
        ∃ j, NotLeft r j ∧ (End e r j ∨ ∃ K' σ', Returned p K σ a m K' σ' r j ∧ Ready σ' K' (r j).data)

/-- **Functional correctness of `leanvm_prover_execute`**: on each host with the pinned code and its data, and for each thread with a C library that does what its contracts say, each proper call of it is right.

A memory leak is not excluded: the text says which blocks are still there after the return, not that the prover has freed its own.

Three things on what it assumes. `Library` includes that the allocator never hands out a block of `2 ^ 56` bytes or more, as each live block is shorter (`LiveMapped`, in each contract's `RtPre` and `RtPost`). `Library` is not only the C library: that `drain`, the dispatch to the thread pool, runs each task once and comes back, and that the two setups of the pool do what their contracts say, is assumed here until the theorem on the threads proves it.
And on today's model of the machine no real process meets `Library`, as the model has no instruction that calls the system; the contracts of the C library are to change for that.

Two premises of each call (`Proper`) come from the C library beside the program. `thread`: the call is made by a thread whose FS base is `Host.tp`; as the theorem is for each host, that is the real thread's own base, whatever it is.
`back`: the call does not return to an entry of the C library, as after a tail call set up to go on in a library function. -/
def ExecuteCorrect : Prop := ∀ [Host] (p : Thread), CodeLoaded → Placement p → Library p → CallsCorrect p (Kraken.label! executeLabel)

end ProverAsm.Statement.Closed
