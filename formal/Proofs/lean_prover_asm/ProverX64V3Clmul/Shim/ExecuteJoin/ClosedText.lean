import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Contract.Prove.LayoutPlaced
import ProverAsm.Contract.Prove.ReadyShared
import ProverAsm.Model.Segments.EventsFit
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverX64V3Clmul.Runtime.DispKit.LibDf
import ProverAsm.Runtime.X64.EnvLookup.Env
import ProverAsm.Runtime.X64.Hrk.EntropyAt
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_execute` as a closed text

**Draft of the text for `Bridge/ProverAsm/Statement/Prove.lean`.** Its definitions stand here until the maintainer decides on them. `ExecuteCorrect` takes no parameter.

**The state of the process is not spelled out for a later call.** The text says instead that there is an invariant `Ready` with three properties: the state in which the process starts has it; the caller's own steps keep it; and each call of Execute from a state that
has it returns as it should, or comes to an end with a name, and a return has it again. So the text speaks of the first call and of each later one, and no one can choose an empty `Ready`, as the start must have it.
`Ready` has a second argument, the bytes `K` that the prover keeps. A reader sees from the text which bytes these can be: at the start the prover's file and its variables; after a call, what was kept before, the C library's memory, or memory that was not there.

**An end counts only inside the call.** The place that the text names is the first return or a place before it. So a wrong answer is not excused by memory that runs out later, in the caller's code or in its next call.

`Closed.lean` has the proof (`executeCorrect_of`), from `EntryReturn`. `Example.lean`: the premises hold together at a first call, and at the same call once more after a return. `Wrong.lean`: an entry that returns a wrong status does not meet the text, nor does one
that returns properly and has written a byte outside.
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Runtime.Hrk (Asks HrkCallsOn Seen)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom LibDf Trace)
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

/-- **The C library and the kernel do what their contracts say** (`RuntimeContracts`), and two things that these do not state: `bcmp` and the setups of the thread pool return with the direction flag clear (`LibDf`), and the environment does not set `DBG_PROF`. -/
structure Library : Prop where
  contracts : RuntimeContracts p.rt p.rt.budget p.Sw p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off
  flag : LibDf p.rt p.rt.budget p.tb p.off
  profile : GetenvDbgProfSpec p.rt p.rt.budget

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
  stack : StackOk m a.n
  room : p.rt.budget + 32768 ≤ a.n ∧ p.rt.budget + 8224 ≤ p.Sw
  apart : (∀ q, a.R q → ¬ InRange (reg m .rsi) 32 q ∧ ¬ InRange a.buf (8 * a.cap) q ∧ ¬ scratchRet m a.n q) ∧
    (∀ q, InRange (reg m .rsi) 32 q → ¬ InRange a.buf (8 * a.cap) q ∧ ¬ scratchRet m a.n q) ∧ ∀ q, InRange a.buf (8 * a.cap) q → ¬ scratchRet m a.n q
  own : ∀ q, CallByte a.n 8 a.R a.buf a.cap m q → ¬ σ.own q ∧ ¬ K q
  heap : StackOffLive σ (rspOf m - BitVec.ofNat 64 a.n) (a.n + 8)

/-! ## The ends -/

/-- The functions through which `start` asks the system for random bytes. -/
def randomCalls : List Label := ["getrandom", "syscall", "read", "open64"]

/-- **A request for memory at `st`**, of more than zero bytes, to the C library. -/
def AsksMemory (st : MachineState) : Prop :=
  (st.pc = Kraken.label! ("malloc" : Label) ∧ 0 < (reg st.data .rdi).toNat) ∨
  (st.pc = Kraken.label! ("realloc" : Label) ∧ 0 < (reg st.data .rsi).toNat) ∨
  (st.pc = Kraken.label! ("calloc" : Label) ∧ 0 < (reg st.data .rdi).toNat ∧ 0 < (reg st.data .rsi).toNat)

/-- **Between its places `i` and `j` the execution `r` asked for memory and got none**: a request returned the null pointer. -/
def NoMemory (r : Nat → MachineState) (i j : Nat) : Prop :=
  ∃ a b, i ≤ a ∧ a < b ∧ b ≤ j ∧ AsksMemory (r a) ∧ BackFrom (r a).data (r b) ∧ reg (r b).data .rax = 0#64

/-- **The code is at the entry of one of Rust's handlers for a failed allocation**, which end the process. -/
def AtHandler (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st

/-- **The ends of an execution `r` that are no return**, at its place `j`; `r` starts at the call. `e`: the address of `errno`.

- `memory`: the execution asked for memory, got none, and is at a handler for it;
- `taskMemory`: inside a dispatch to the thread pool (`drain`), the execution is at such a handler. **The request can be another thread's, and `r` is the states of one thread, so the text does not show it**;
- `processors`: on the first use of the thread pool, in the code that counts the processors, which never returns: a request for memory got none, or the system did not answer (`TopologyInitEnd`);
- `threads`: on the first use of the thread pool, in the code that makes the threads, which never returns: memory ran out, or the system refused a thread, its attributes or its thread-local key, or has too many processors or thread ids (`PoolInitEnd`);
- `refused`: std panicked, as the system refused the random bytes for the seed of a hash map: `getrandom` failed, or there is no `getrandom` and `/dev/urandom` failed;
- `silent`: a request for these random bytes has no answer;
- `again`: the system answers such requests for ever with "ask again", and the call never returns. -/
inductive End (e : BitVec 64) (r : Nat → MachineState) (j : Nat) : Prop
  | memory (none : NoMemory r 0 j) (at_ : AtHandler (r j))
  | taskMemory {i : Nat} (call : i ≤ j ∧ (r i).pc = Kraken.label! drainLabel) (inside : ∀ b, i < b → b ≤ j → ¬ BackFrom (r i).data (r b)) (at_ : AtHandler (r j))
  | processors {i : Nat} (first : PoolUninit (r 0).data.dmem) (call : i ≤ j ∧ (r i).pc = Kraken.label! topologyInitLabel) (never : ∀ b, i < b → ¬ BackFrom (r i).data (r b))
      (at_ : TopologyInitEnd (fun st ↦ AtHandler st ∧ NoMemory r i j) (r j))
  | threads {i : Nat} (first : PoolUninit (r 0).data.dmem) (call : i ≤ j ∧ (r i).pc = Kraken.label! poolInitLabel) (never : ∀ b, i < b → ¬ BackFrom (r i).data (r b)) (at_ : PoolInitEnd (r i) (r j))
  | refused {k : Nat} (code : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
      (at_ : ((r j).pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt" ∧ retOf (r j).data = Host.addrOf (k + 182)) ∨
        ((r j).pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed" ∧ retOf (r j).data = Host.addrOf (k + 202)))
  | silent {l : Label} (call : l ∈ randomCalls ∧ (r j).pc = Kraken.label! l) (never : ∀ i, j < i → ¬ BackFrom (r j).data (r i))
  | again (often : ∀ N, ∃ i, N ≤ i ∧ ∃ k, i < k ∧ ∃ l ∈ randomCalls, (r i).pc = Kraken.label! l ∧ BackFrom (r i).data (r k) ∧ Asks e l (r k).data) (never : ∀ i, ¬ BackFrom (r 0).data (r i))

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

/-- The text says nothing of the system's answers beyond the contracts. -/
def anyAnswer : Seen := ⟨fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True⟩

end

/-! ## The end statement -/

/-- **Each proper call of the code at `entry` is right**, in the process of the thread `p`. There is an invariant `Ready` of the C library's state, the kept bytes and the memory:

- it holds when the process starts, where the prover keeps its own file's bytes;
- the caller's own steps between two calls keep it;
- **from a state that has it, each execution `r` of a proper call comes to a place `j`, with no return of the call before `j`, where it returns properly, in a state that has `Ready` again, or is at one of the ends of `End`.** `HrkCallsOn`: the five functions for random
  bytes do what their contracts say when they return. -/
def CallsCorrect [Host] (p : Thread) (entry : Int64) : Prop :=
  ∃ Ready : RtState → (BitVec 64 → Prop) → MachineData → Prop,
    (∀ σ m, Started p σ m → Ready σ p.file m) ∧
    (∀ σ K m σ' m', Ready σ K m → Between p K σ m σ' m' → Ready σ' K m') ∧
    ∀ σ K m a, Ready σ K m → Proper p K σ a m →
      ∀ (r : Nat → MachineState) (e : BitVec 64), Trace r → r 0 = ⟨m, entry⟩ → HrkCallsOn r p.rt p.rt.budget e anyAnswer →
        ∃ j, (∀ i < j, ¬ BackFrom m (r i)) ∧ (End e r j ∨ ∃ K' σ', Returned p K σ a m K' σ' r j ∧ Ready σ' K' (r j).data)

/-- **Functional correctness of `leanvm_prover_execute`**: on each host with the pinned code and its data, and for each thread with a C library that does what its contracts say, each proper call of it is right. -/
def ExecuteCorrect : Prop := ∀ [Host] (p : Thread), CodeLoaded → Placement p → Library p → CallsCorrect p (Kraken.label! executeLabel)

end ProverAsm.Statement.Closed
