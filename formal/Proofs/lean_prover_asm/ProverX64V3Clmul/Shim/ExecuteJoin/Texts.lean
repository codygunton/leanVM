import ProverX64V3Clmul.Shim.ExecuteJoin.ClosedText
import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Contract.Prove.FaultRun
import ProverAsm.Model.Shim.Output
import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import ProverX64V3Clmul.Execute.ExecOnce.SerialRunOf
import ProverX64V3Clmul.Execute.Frozen.P06.SeedFixed
import ProverAsm.Heavy

/-!
# `leanvm_prover_execute` from its entry to its return: the pieces (x86-64)

`leanvm_prover_execute` calls `start`, then `cpu::execute::execute`, which calls `execute_with`. Here are the states between the pieces, and one proposition for each piece.
`Return.lean` proves the return from them. `ExecuteWithEnds` is proved in `ExecuteWith.lean`. The other eight have no proof yet.

The states, in the order of the run:

| state | place |
|---|---|
| `Call.Legal` | the entry |
| `AtStart` | the call of `start` |
| `AtExecute` | the call of `cpu::execute::execute` |
| `AtExecuteWith` | its call of `execute_with` |
| `WithBack` | the return of `execute_with` |
| `ExecuteBack` | the return of `cpu::execute::execute` |
| `Returned` | the return of the entry |

The pieces: `EntryToStart`, `StartEndsFrom`, `StartedOk`, `StartedRefused`, `ToExecuteWith`, `ExecuteWithEnds`, `FromExecuteWith`, `SuccessReturns`, `FaultReturns`.

**Each execution by itself.** `start` can ask the system for random bytes for ever. This is no state of the machine, so the text speaks of one execution `r` (`Trace`), as `P06SeedFixed` does.

**Not said**: that a state is the first one at its place.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ResultAt HeapBlock fieldOf wBlocks WitnessShape)
open ProverAsm.Model.End.Repr (callRepr shimRepr)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Blocks Callees)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom LibDf NamedSetupStop SetupConditions SetupStopIn Trace)
open ProverX64V3Clmul.Execute.ExecOnce (ExecLink execImage ExecLoaded ExecOnlyAt KeptByte KeptState serialExec)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (StartPostK StartPreK startWrites)
open Frozen.P06 (RandomBytesEnd)
open ProverAsm.Runtime.Hrk (EntropyAt EntropyBlocked EntropyEndless)
open ProverAsm.Statement.Closed (End NoMemory)

/-! ## The call -/

/-- `cpu::execute::execute`. -/
def executeCoreLabel : Label := ProverX64V3Clmul.Execute.ExecuteExecute.entryLabel

/-- **The stack of the entry's own code at a call**, the return address of the callee with it: six registers, 920 bytes, 8 bytes. -/
def entryFrame : Nat := 976

/-- **The stack of `cpu::execute::execute` at its call**: one register, 32 bytes, 8 bytes. -/
def coreFrame : Nat := 48

/-- **One call of `leanvm_prover_execute`**: the state `m` at the entry, with the input `x` in `R` and the output's buffer `buf` of `cap` words, and what the process has there.

- `n`: the bytes of stack below the return address. `Sw`: the stack that a worker gives a job.
- `rt`, `σ`: the runtime and its state; `tb`, `off`: the thread's block of thread-local storage and the place of `SCRATCH` in it.
- `M`, `t`, `pool`: what an earlier call keeps, that is the kept memory, `bounded_dlog`'s `TABLE` and the pool. -/
structure Call where
  n : Nat
  Sw : Nat
  x : Input
  R : BitVec 64 → Prop
  buf : BitVec 64
  cap : Nat
  m : MachineData
  rt : Runtime
  σ : RtState
  tb : BitVec 64
  off : Nat
  M : BitVec 64 → Prop
  t : Option GPowHdr
  pool : PoolSt

namespace Call

/-- The entry's state. -/
def start [Kraken.Labels] (c : Call) : MachineState := ⟨c.m, Kraken.label! executeLabel⟩

/-- The pool's `WORKER_ID` of the thread. -/
def cell [Kraken.Labels] (c : Call) : BitVec 64 := c.tb + addrOf workerIdDtpoffLabel

/-- RSP in the entry's own code. -/
def base (c : Call) : BitVec 64 := rspOf c.m - 968#64

/-- The stack of the entry's callees. -/
def S (c : Call) : Nat := c.n - entryFrame

/-- The stack of `execute_with`. -/
def Te (c : Call) : Nat := c.S - coreFrame

/-- **The room on the two stacks**, over what the C library's functions take. -/
structure Room (c : Call) : Prop where
  start : c.rt.budget + 10608 + Start.fsz + entryFrame ≤ c.n
  execute : c.rt.budget + 6128 + Execute.SegRun.workerFrame + drainFrame + 232 + Execute.ExecOnce.segRunFrame + Execute.ExecOnce.frameSize + 672 + coreFrame + entryFrame ≤
    c.n + Execute.WalkMem.walkFrame
  worker : c.rt.budget + 8224 ≤ c.Sw

/-- **A legal call**, the first one of the process or a later one. Three groups.

- What a caller sees to: `input` to `inputHole`, `room`. They are the premises of the end statement, with more stack named, and with the call's objects off what the process keeps.
- What the process has: `run` to `pool`. An earlier call leaves these (`Kept`).
- What the host and the linked file give: `contracts` to `fits`.

`profile`: `DBG_PROF` is not set, an approved limit of the statement. `fits`: no instruction's hints look at more than `2 ^ 30 - 8` cells; `ValidInput` does not give it. `outside`: the return address is not in the prover's own code. -/
structure Legal [Host] (c : Call) : Prop where
  valid : ValidInput c.x
  input : InputAt c.R c.m.dmem (reg c.m .rdi) c.x
  output : OutputAt c.m.dmem (reg c.m .rsi) c.buf c.cap 8
  width : c.cap < 2 ^ 32
  align : (rspOf c.m).toNat % 16 = 8
  df : c.m.df = false
  areas : ∀ p, c.R p → ¬ InRange (reg c.m .rsi) 32 p ∧ ¬ InRange c.buf (8 * c.cap) p ∧ ¬ scratchRet c.m c.n p ∧ ¬ c.σ.own p
  out : ∀ p, InRange (reg c.m .rsi) 32 p → ¬ InRange c.buf (8 * c.cap) p ∧ ¬ scratchRet c.m c.n p ∧ ¬ c.σ.own p
  buffer : ∀ p, InRange c.buf (8 * c.cap) p → ¬ scratchRet c.m c.n p ∧ ¬ c.σ.own p
  outWrap : NoWrap (reg c.m .rsi) 32
  got : ∀ p, c.R p ∨ InRange (reg c.m .rsi) 32 p ∨ InRange c.buf (8 * c.cap) p → GotApart p 1
  live : StackOffLive c.σ (rspOf c.m - BitVec.ofNat 64 c.n) (c.n + 8)
  apart : ∀ q, CallByte c.n 8 c.R c.buf c.cap c.m q → ¬ KeptByte c.σ c.tb c.M c.t q
  inputMapped : ∀ p, c.R p → (c.m.dmem.get? p).isSome
  inputHole : ∀ p, c.R p → ¬ InHole p
  room : c.Room
  run : RtPre c.rt c.n c.σ c.m
  kept : KeptState c.σ c.tb c.off c.M c.t c.m
  pool : c.pool.At c.σ c.tb c.cell c.off c.m.dmem
  contracts : RuntimeContracts c.rt c.rt.budget c.Sw c.tb c.cell c.off
  library : LibDf c.rt c.rt.budget c.tb c.off
  profile : GetenvDbgProfSpec c.rt c.rt.budget
  image : CallImage proveImageAll c.σ c.tb c.off c.n 8 c.R c.buf c.cap c.m
  execOnly : ExecOnlyAt c.σ c.tb c.n 8 c.R c.buf c.cap c.m
  link : ImageLink execImage c.tb
  execLink : ExecLink
  tables : addrOf Build.X64.gPowTablesLabel ≠ 0
  mask : PathMaskAt c.m.dmem
  fits : eventsFit c.x.adv = true
  outside : ∀ f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, retOf c.m ≠ Host.addrOf (k + i)

end Call

section
variable [Host] (c : Call)

/-- **A stop inside a setup of the thread pool that the run from `s0` makes**, for a call that finds no pool: an end of `TopologyInitEnd` while std and the prover count the processors, or an end of `PoolInitEnd` while the threads are made. -/
def PoolEnd (s0 st : MachineState) : Prop := PoolUninit c.m.dmem ∧ SetupStopIn c.rt c.tb c.off s0 st

/-- **The same stop under the conditions on the system** (`SetupConditions`: few processors, thread ids left, a small memory): then it is at an end with a name of its own, and no size is too large. -/
def PoolEndNamed (s0 st : MachineState) : Prop := PoolUninit c.m.dmem ∧ ∃ kl, NamedSetupStop c.rt c.tb c.off kl StartRefused s0 st

/-! ## What the process keeps -/

/-- **The memory that the runtime can hand out in the call**: its own at the entry, what was not mapped there, and the kept memory with its blocks, as the pool can free a block of its own. -/
def Free (q : BitVec 64) : Prop := c.σ.own q ∨ (c.m.dmem.get? q).isNone ∨ HeldMem c.σ (fun p ↦ c.M p ∨ TableMem c.t p) q

/-- **What the process has at `d`** in the call `c` or after it, the runtime at `σ`, the kept memory `M` and `TABLE` at `t`:

- `run`, `state`: the runtime's state, and the state that a later call needs;
- `own`: the runtime owns what it owned at the entry, memory that was not mapped there, or memory that was kept, as a block that the pool gave back;
- `blocks`: each block that was live at the entry and had none of the kept memory is live, and has no kept byte. The caller's own blocks are such, so the caller may free them. The pool may free a block of its own;
- `fresh`: each other live block is of such memory;
- `grow`: each kept byte was kept before the call, or is of such memory. -/
structure Kept (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (d : MachineData) : Prop where
  run : RtAt c.rt σ d.dmem
  state : KeptState σ c.tb c.off M t d
  own : ∀ q, σ.own q → Free c q
  blocks : ∀ b ∈ c.σ.live, ¬ Meets (fun p ↦ c.M p ∨ TableMem c.t p) b → b ∈ σ.live ∧ ∀ q, InRange b.1 b.2 q → ¬ KeptByte σ c.tb M t q
  fresh : ∀ b ∈ σ.live, b ∈ c.σ.live ∨ ∀ q, InRange b.1 b.2 q → Free c q
  grow : ∀ q, KeptByte σ c.tb M t q → KeptByte c.σ c.tb c.M c.t q ∨ Free c q

/-- **The memory that the call may change**: the output's words 2 and 3, its buffer, the stack, the runtime's memory, the prover's statics, the calling thread's thread-locals, the pool, the memory that an earlier call keeps with its blocks, and memory that was not mapped. -/
def Frame (q : BitVec 64) : Prop := RetFrame c.n 8 c.σ.own (fun q ↦ ReturnW c.σ c.tb c.pool c.m.dmem q ∨ HeldMem c.σ (sharedMem c.tb c.M c.t) q) c.buf c.cap c.m q

/-- **The registers, the flag, the memory and the process at the return**, in the state `d`. `mapped`: the C library may give memory back to the system, its own, or a block of the memory that an earlier call keeps, such as the pool's. Each other byte is still data memory. -/
structure Returned (d : MachineData) : Prop where
  df : d.df = false
  saved : ∀ r, calleeSaved r = true → reg d r = reg c.m r
  frame : SameOutside c.m.dmem d.dmem (Frame c)
  mapped : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → ¬ c.pool.mem c.σ c.m.dmem q → ¬ HeldMem c.σ (sharedMem c.tb c.M c.t) q → (d.dmem.get? q).isSome
  kept : ∃ σ M t, Kept c σ M t d

/-! ## The entry's own frame -/

/-- **The caller's registers in the entry's frame**, each with its place below RSP of the entry. -/
def savedSlots : List (Reg64 × Nat) := [(.rbp, 8), (.r15, 16), (.r14, 24), (.r13, 32), (.r12, 40), (.rbx, 48)]

/-- **A callee of the entry's own code**, called at the directive before `k`: RSP, the return address, the caller's registers in the frame, and the return address of the entry. -/
structure InFrame (k : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = rspOf c.m - BitVec.ofNat 64 entryFrame
  ret : retOf d = Host.addrOf k
  saved : ∀ s ∈ savedSlots, ProverAsm.Runtime.WordAt d.dmem (rspOf c.m - BitVec.ofNat 64 s.2) 8 (reg c.m s.1).toNat
  back : ∀ q, InRange (rspOf c.m) 8 q → d.dmem.get? q = c.m.dmem.get? q

/-! ## The calls of the entry's code -/

/-- **The call of `start`**: its slot at `c.base + 64`, the input, the output. Only the stack is written. `k`: the place of the entry's code. -/
structure AtStart (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! startLabel
  frame : InFrame c (k + 12) st.data
  slot : reg st.data .rdi = c.base + 64#64
  input : reg st.data .rsi = reg c.m .rdi
  output : reg st.data .rdx = reg c.m .rsi
  same : ∀ q, ¬ InRange (rspOf c.m - BitVec.ofNat 64 c.n) c.n q → st.data.dmem.get? q = c.m.dmem.get? q
  pre : StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap st.data
  mask : PathMaskAt st.data.dmem

/-- The state at a place where the process keeps `M` and `TABLE` at `t`: the shared memory of the calls that follow. -/
abbrev shared (M : BitVec 64 → Prop) (t : Option GPowHdr) : BitVec 64 → Prop := sharedMem c.tb M t

/-- The memory that the run from the call of `cpu::execute::execute` at `m2` may write. -/
def coreWrites (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m2 : MachineData) (q : BitVec 64) : Prop :=
  callMine c.S m2 q ∨ HeldMem σ (shared c M t) q

/-- **The call of `cpu::execute::execute`** at `m2`: the result at `c.base + 64`, the program `p` that `start` made at `c.base + 704`, its witness, the public input at `c.base + 656`.

- `args`: the arguments' contents, in the words of `cpu::prove`'s call. R9 is no argument here, so its value is free.
- `memory`, `places`, `loaded`, `built`: what `execute_with` needs of the shared memory and of the image, as at `cpu::prove`'s call.
- `witness`, `blocks`: the witness's `Vec` at `c.base + 32`, with its capacity. The entry frees its blocks and the program's after the call.
- `copies`: the witness's length and pointer stand once more at `c.base + 8` and `c.base + 24`; after the call the loop that frees the witness reads only these two;
- `out`: R15 is the output, its `length` and `fault_pc` are `0`.
- `kept`, `same`: what the process keeps, and what the call has changed so far;
- `buffer`: the output's buffer is as at the entry;
- `mapped`: what was data memory at the entry still is, but for the C library's own. -/
structure AtExecute (k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m2 : MachineData) : Prop where
  frame : InFrame c (k + 61) m2
  result : reg m2 .rdi = c.base + 64#64
  program : reg m2 .rsi = c.base + 704#64
  input : reg m2 .r8 = c.base + 656#64
  made : StartProgram c.x p
  args : CpuProvePreGot callRepr c.rt c.S σ c.x p bl (reg m2 .r9).toNat m2
  memory : SharedCall callRepr c.tb c.cell c.off c.σ c.m (shared c M t) c.S σ p bl m2
  places : CallerPlaces c.S σ m2
  loaded : ExecLoaded (coreWrites c σ M t m2) σ m2 c.tb c.off
  built : TablesBuilt m2.dmem
  witness : fieldOf m2.dmem (c.base + 32#64) 1 = (reg m2 .rdx).toNat ∧ fieldOf m2.dmem (c.base + 32#64) 2 = (reg m2 .rcx).toNat ∧
    (reg m2 .rcx).toNat ≤ fieldOf m2.dmem (c.base + 32#64) 0 ∧ fieldOf m2.dmem (c.base + 32#64) 0 < 2 ^ 63 ∧ WitnessShape m2.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat
  copies : ProverAsm.Runtime.WordAt m2.dmem (c.base + 8#64) 8 (reg m2 .rcx).toNat ∧ ProverAsm.Runtime.WordAt m2.dmem (c.base + 24#64) 8 (reg m2 .rdx).toNat
  blocks : let all := bl ++ wBlocks m2.dmem (reg m2 .rdx).toNat (reg m2 .rcx).toNat (fieldOf m2.dmem (c.base + 32#64) 0)
    all.Nodup ∧ ∀ b ∈ all, b ∈ σ.live ∧ b ∉ c.σ.live ∧ ¬ Meets (shared c M t) b
  out : reg m2 .r15 = reg c.m .rsi ∧ OutputWritten m2.dmem (reg c.m .rsi) 0 0
  kept : Kept c σ M t m2
  same : SameOutside c.m.dmem m2.dmem (Frame c)
  buffer : ∀ q, InRange c.buf (8 * c.cap) q → m2.dmem.get? q = c.m.dmem.get? q
  mapped : ∀ q, (c.m.dmem.get? q).isSome → ¬ c.σ.own q → (m2.dmem.get? q).isSome

/-! ## `cpu::execute::execute` -/

/-- **The names of the shared memory** in the run from the call at `m2`. -/
abbrev vocab (σ : RtState) (m2 : MachineData) : ExecVocab := publishVocab c.tb c.off σ m2 m2.dmem

/-- **The call of `execute_with`** at `m`, from `cpu::execute::execute` at `m2` with its code at `ke`: the arguments of `m2`, and an empty `Vec` for the lanes at R9. -/
structure AtExecuteWith (ke : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m2 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! executeWithLabel
  ret : retOf st.data = Host.addrOf (ke + 8)
  rsp : rspOf st.data = rspOf m2 - BitVec.ofNat 64 coreFrame
  regs : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data r = reg m2 r
  lanes : reg st.data .r9 = rspOf m2 - 32#64 ∧ fieldOf st.data.dmem (rspOf m2 - 32#64) 0 = 0
  rbx : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2 - 8#64) 8 (reg m2 .rbx).toNat
  same : ∀ q, ¬ InRange (rspOf m2 - BitVec.ofNat 64 coreFrame) coreFrame q → st.data.dmem.get? q = m2.dmem.get? q
  pre : ExecuteWith.In (vocab c σ m2) (coreWrites c σ M t m2) σ m2 (callRepr.only (· = p)) c.rt c.Te σ (shared c M t) c.x p bl st.data

/-- The result of an execution: a run, or a fault with its PC. -/
abbrev Run : Type := Except ExecError (ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit))

/-- **`run` is the executor's result** on the program `p` and the input `x`: the serial run as the code publishes it, or the serial run's fault. -/
def Ran (x : Input) (p : ProverAsm.Model.Shim.Program) (run : Run) : Prop :=
  (∃ m1 y es, SerialRun x p m1 y es ∧ run = .ok (serialExec p y es)) ∨ ∃ e, RunFails x p e ∧ run = .error e

/-- **How the result is in memory.** A run has its own count of pages or one more. Where the run fails, no word is said on the lanes' states. -/
def reprOf : Run → ExecRepr RunTrace Unit
  | .ok _ => pagedReprOf Unit PagesOf
  | .error _ => faultRepr Unit

/-- **The return of `execute_with`** with `run`, in the state `d`. -/
def WithBack (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (m2 m : MachineData) (run : Run) (d : MachineData) : Prop :=
  ∃ (C : Callees (EntryTypes RunTrace Unit)) (ks : Blocks), C.executeWith p p.decoded.witness (c.x.input.word0, c.x.input.word1) = (run, ks) ∧
    ExecuteWithSharedPost (vocab c σ m2) C (reprOf run) c.rt c.Te σ (shared c M t) c.x p m d

/-- **The result `run` at the address `a`**, in the blocks `ebl`. -/
def ResultIn (d : DataMem) (a : BitVec 64) (run : Run) (ebl : List HeapBlock) : Prop :=
  match run with
  | .ok e => fieldOf d a 0 ≠ 2 ^ 64 - 1 ∧ (reprOf run).execAt d a e ebl
  | .error e => fieldOf d a 0 = 2 ^ 64 - 1 ∧ ResultAt (fun e : (EntryTypes RunTrace Unit).ExecError ↦ e.pc) (fun e : (EntryTypes RunTrace Unit).ExecError ↦ e.fault)
      (fun j ↦ fieldOf d a (j + 1)) d (.error (.execution e)) ebl

/-- **The return of `cpu::execute::execute`** with `run`, in the state `d`: the result in its slot, and what the call leaves of the runtime and of the shared memory. The lanes' buffer is freed. -/
def ExecuteBack (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m2 : MachineData) (run : Run) (d : MachineData) : Prop :=
  ∃ σ' H' ebl, SharedStep (vocab c σ m2) c.rt c.S σ σ' (shared c M t) H' (InRange (reg m2 .rdi) 296) ((vocab c σ m2).frees σ m2.dmem (shared c M t)) m2 d ∧
    HandedOut σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) σ' H' ebl ∧ ResultIn d.dmem (reg m2 .rdi) run ebl

/-! ## The cause of each status -/

/-- **The slot of `start` holds the status 4**, for the call at `m1`. -/
def SlotRefused (m1 d : MachineData) : Prop := fieldOf d.dmem (reg m1 .rdi) 0 = 2 ^ 64 - 1 ∧ fieldOf d.dmem (reg m1 .rdi) 1 % 2 ^ 32 = 4

/-- The words that the entry writes for the run `e`. -/
def resultWords (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) : List Nat :=
  [e.cycles, e.mem.len, e.unconstrainedReads.length] ++ (List.range e.mem.len).flatMap (fun i ↦ limbWords (e.mem.word i)) ++ e.unconstrainedReads

/-- **What the entry writes for the run `e`**: its words, and status 0; or, if the buffer is too small, their number, and status 3, and the buffer is as it was. -/
def RunWritten (e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)) (d : MachineData) : Prop :=
  OutputWritten d.dmem (reg c.m .rsi) (resultWords e).length 0 ∧
    if c.cap < (resultWords e).length then status d = 3 ∧ ∀ q, InRange c.buf (8 * c.cap) q → d.dmem.get? q = c.m.dmem.get? q
    else status d = 0 ∧ WordsAt (fun _ ↦ True) d.dmem c.buf (resultWords e)

/-- **How the execution came to the return** at the place `j`. Each way has its statuses, and the words that are written. No way has status 1 or 2. -/
inductive Way (r : Nat → MachineState) (j : Nat) : Prop
  /-- Status 4: inside `start`, a request for memory was refused. Not a capacity overflow, and not the executor's fault 38. -/
  | refused {i b : Nat} (order : i ≤ b ∧ b ≤ j) (call : (r i).pc = Kraken.label! startLabel) (back : BackFrom (r i).data (r b)) (slot : SlotRefused (r i).data (r b).data)
      (cause : NoMemory r i b) (status : status (r j).data = 4) (words : OutputWritten (r j).data.dmem (reg c.m .rsi) 0 0)
  /-- Status 0 or 3: `cpu::execute::execute` returned the run `e`, which is the executor's on this input. -/
  | ran {i b : Nat} {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Unit)} {p : ProverAsm.Model.Shim.Program} {ebl : List HeapBlock} (order : i ≤ b ∧ b ≤ j)
      (call : (r i).pc = Kraken.label! executeCoreLabel) (back : BackFrom (r i).data (r b)) (made : StartProgram c.x p) (run : Ran c.x p (.ok e))
      (result : ResultIn (r b).data.dmem (reg (r i).data .rdi) (.ok e) ebl) (words : RunWritten c e (r j).data)
  /-- Status 32 to 41: `cpu::execute::execute` returned the fault `e`, with its PC. -/
  | faulted {i b : Nat} {e : ExecError} {p : ProverAsm.Model.Shim.Program} {ebl : List HeapBlock} (order : i ≤ b ∧ b ≤ j)
      (call : (r i).pc = Kraken.label! executeCoreLabel) (back : BackFrom (r i).data (r b)) (made : StartProgram c.x p) (run : Ran c.x p (.error e))
      (result : ResultIn (r b).data.dmem (reg (r i).data .rdi) (.error e) ebl) (status : status (r j).data = ProverAsm.Model.Shim.faultStatusOf e.fault)
      (words : OutputWritten (r j).data.dmem (reg c.m .rsi) 0 e.pc)

end

/-! ## The pieces -/

section
variable [Host]

/-- **The pinned code is in the program**: both lists of its functions. -/
def AllPlaced : Prop := ListPlaced ∧ MorePlaced

/-- **The entry's code up to the call of `start`.** -/
def EntryToStart : Prop := ∀ (c : Call) (k : Nat), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal → Eventually (step1 Host.exe) (AtStart c k) c.start

/-- **`start` at that call**, in the execution `r` from the place `i`: it returns with its postcondition, and with a status in its slot only if a request for memory was refused inside the call; or a request for memory was refused and the code is at a handler for that, or the random bytes do not come. -/
def StartEndsFrom : Prop := ∀ (c : Call) (k : Nat), AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → HrkCallsOn r c.rt c.rt.budget e V →
  ∀ i, AtStart c k (r i) → ∃ j, i ≤ j ∧ ((BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧
    (fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 → NoMemory r i j)) ∨ (AllocAbort (r j) ∧ NoMemory r i j) ∨ RandomBytesEnd r V e i j)

/-- **The entry's code from `start`'s return with a program** up to the call of `cpu::execute::execute`. -/
def StartedOk : Prop := ∀ (c : Call) (k : Nat) (m1 : MachineData) (st : MachineState), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal →
  AtStart c k ⟨m1, Kraken.label! startLabel⟩ → BackFrom m1 st → StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x m1 st.data →
  fieldOf st.data.dmem (reg m1 .rdi) 0 ≠ 2 ^ 64 - 1 →
  Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! executeCoreLabel ∧ ∃ σ M t p bl, AtExecute c k σ M t p bl st'.data) st

/-- **The entry's code from `start`'s return with a status** to its own return, with status 4. -/
def StartedRefused : Prop := ∀ (c : Call) (k : Nat) (m1 : MachineData) (st : MachineState), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal →
  AtStart c k ⟨m1, Kraken.label! startLabel⟩ → BackFrom m1 st → StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x m1 st.data →
  fieldOf st.data.dmem (reg m1 .rdi) 0 = 2 ^ 64 - 1 →
  SlotRefused m1 st.data ∧ Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧ status out.data = 4 ∧ OutputWritten out.data.dmem (reg c.m .rsi) 0 0 ∧ Returned c out.data) st

/-- **The code of `cpu::execute::execute` up to its call of `execute_with`.** -/
def ToExecuteWith : Prop := ∀ (c : Call) (k ke : Nat) σ M t p bl (m2 : MachineData), AllPlaced → Placed Execute.ExecuteExecute.code ke → c.Legal → AtExecute c k σ M t p bl m2 →
  Eventually (step1 Host.exe) (AtExecuteWith c ke σ M t p bl m2) ⟨m2, Kraken.label! executeCoreLabel⟩

/-- **`execute_with` at that call**, for a call with `P` and the stops `E`: it returns the executor's result `run`; or an allocation fails; or, only where the pool is not set up, a setup that this call makes stops. -/
def ExecuteWithEnds (P : Call → Prop) (E : Call → MachineState → MachineState → Prop) : Prop := ∀ (c : Call) (k ke : Nat) σ M t p bl (m2 m : MachineData) (run : Run), AllPlaced → c.Legal → P c → AtExecute c k σ M t p bl m2 →
  AtExecuteWith c ke σ M t p bl m2 ⟨m, Kraken.label! executeWithLabel⟩ → Ran c.x p run → ProverX64V3Clmul.DispKit.Runs Host.exe c.start ⟨m, Kraken.label! executeWithLabel⟩ →
  Eventually (step1 Host.exe) (fun st ↦ (BackFrom m st ∧ WithBack c σ M t p m2 m run st.data) ∨ AllocAbort st ∨ E c c.start st) ⟨m, Kraken.label! executeWithLabel⟩

/-- **The code of `cpu::execute::execute` from `execute_with`'s return to its own**: it frees the lanes' buffer. -/
def FromExecuteWith : Prop := ∀ (c : Call) (k ke : Nat) σ M t p bl (m2 m : MachineData) (run : Run) (st : MachineState), AllPlaced → Placed Execute.ExecuteExecute.code ke → c.Legal →
  AtExecute c k σ M t p bl m2 → AtExecuteWith c ke σ M t p bl m2 ⟨m, Kraken.label! executeWithLabel⟩ → BackFrom m st → WithBack c σ M t p m2 m run st.data →
  Eventually (step1 Host.exe) (fun back ↦ BackFrom m2 back ∧ ExecuteBack c σ M t m2 run back.data) st

/-- **The entry's code from `cpu::execute::execute`'s return with a run** to its own return: it writes the run's words or only their number, and frees the run, the witness and the program. -/
def SuccessReturns : Prop := ∀ (c : Call) (k : Nat) σ M t p bl (m2 : MachineData) e (st : MachineState), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal →
  AtExecute c k σ M t p bl m2 → Ran c.x p (.ok e) → BackFrom m2 st → ExecuteBack c σ M t m2 (.ok e) st.data →
  Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧ RunWritten c e out.data ∧ Returned c out.data) st

/-- **The entry's code from `cpu::execute::execute`'s return with a fault** to its own return: it writes the PC, and frees the fault's name, the witness and the program. -/
def FaultReturns : Prop := ∀ (c : Call) (k : Nat) σ M t p bl (m2 : MachineData) (e : ExecError) (st : MachineState), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal →
  AtExecute c k σ M t p bl m2 → Ran c.x p (.error e) → BackFrom m2 st → ExecuteBack c σ M t m2 (.error e) st.data →
  Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧ status out.data = ProverAsm.Model.Shim.faultStatusOf e.fault ∧ OutputWritten out.data.dmem (reg c.m .rsi) 0 e.pc ∧ Returned c out.data) st

/-! ## On one execution, before the call returns -/

/-- **From the place `i` up to `j`, without `j`, the execution `r` is at no return of the call `c`.** -/
def Stays (c : Call) (r : Nat → MachineState) (i j : Nat) : Prop := ∀ b, i ≤ b → b < j → ¬ BackFrom c.m (r b)

/-- **`execute_with` at that call, in the execution `r` from the place `i`**: before the call of Execute returns, it returns the executor's result `run`, or `r` is at one of the ends that the end statement names.
`executeWith_ends` proves less: that each run comes to such a return, or to a state of a failed allocation or of a setup's contract. It does not say that `r` itself asked for the memory, that `r` is inside the setup, or that `r` has not returned before. -/
def ExecuteWithOn : Prop := ∀ (c : Call) (k ke : Nat) σ M t p bl (m2 m : MachineData) (run : Run), AllPlaced → c.Legal → AtExecute c k σ M t p bl m2 →
  AtExecuteWith c ke σ M t p bl m2 ⟨m, Kraken.label! executeWithLabel⟩ → Ran c.x p run → ∀ (r : Nat → MachineState) (e : BitVec 64), Trace r → r 0 = c.start → ∀ i, r i = ⟨m, Kraken.label! executeWithLabel⟩ →
  ∃ j, i ≤ j ∧ Stays c r i j ∧ ((BackFrom m (r j) ∧ WithBack c σ M t p m2 m run (r j).data) ∨ End e r j)

/-- **The end of `start`**, from its call at the place `i`, at `j`: as in `StartEndsFrom`, but for requests that are asked again for ever. -/
def StartDone (c : Call) (r : Nat → MachineState) (V : Seen) (e : BitVec 64) (i j : Nat) : Prop :=
  (BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧
    (fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 → NoMemory r i j)) ∨ (AllocAbort (r j) ∧ NoMemory r i j) ∨
  ∃ h m, i ≤ h ∧ h ≤ j ∧ (EntropyAt r h V e m j ∨ EntropyBlocked r h m j)

/-- **A part of the way of the execution `r` from the place `i`**, with what holds at its end `j`: each is the text of a piece. -/
inductive Part (c : Call) (k ke : Nat) (r : Nat → MachineState) : Nat → (Nat → Prop) → Prop
  | toStart : Part c k ke r 0 fun j ↦ AtStart c k (r j)
  | start {V : Seen} {e : BitVec 64} {i : Nat} (at_ : AtStart c k (r i)) : Part c k ke r i (StartDone c r V e i)
  | started {m1 : MachineData} {i : Nat} (at_ : AtStart c k ⟨m1, Kraken.label! startLabel⟩) (back : BackFrom m1 (r i)) (ok : fieldOf (r i).data.dmem (reg m1 .rdi) 0 ≠ 2 ^ 64 - 1) :
      Part c k ke r i fun j ↦ (r j).pc = Kraken.label! executeCoreLabel ∧ ∃ σ M t p bl, AtExecute c k σ M t p bl (r j).data
  | refused {m1 : MachineData} {i : Nat} (at_ : AtStart c k ⟨m1, Kraken.label! startLabel⟩) (back : BackFrom m1 (r i)) (status4 : fieldOf (r i).data.dmem (reg m1 .rdi) 0 = 2 ^ 64 - 1) :
      Part c k ke r i fun j ↦ BackFrom c.m (r j) ∧ status (r j).data = 4 ∧ OutputWritten (r j).data.dmem (reg c.m .rsi) 0 0 ∧ Returned c (r j).data
  | toWith {σ M t p bl} {i : Nat} (pc : (r i).pc = Kraken.label! executeCoreLabel) (at_ : AtExecute c k σ M t p bl (r i).data) : Part c k ke r i fun j ↦ AtExecuteWith c ke σ M t p bl (r i).data (r j)
  | fromWith {σ M t p bl} {m2 m : MachineData} {run : Run} {i : Nat} (at_ : AtExecute c k σ M t p bl m2) (with_ : AtExecuteWith c ke σ M t p bl m2 ⟨m, Kraken.label! executeWithLabel⟩) (back : BackFrom m (r i)) (result : WithBack c σ M t p m2 m run (r i).data) :
      Part c k ke r i fun j ↦ BackFrom m2 (r j) ∧ ExecuteBack c σ M t m2 run (r j).data
  | success {σ M t p bl} {m2 : MachineData} {e} {i : Nat} (at_ : AtExecute c k σ M t p bl m2) (back : BackFrom m2 (r i)) (result : ExecuteBack c σ M t m2 (.ok e) (r i).data) :
      Part c k ke r i fun j ↦ BackFrom c.m (r j) ∧ RunWritten c e (r j).data ∧ Returned c (r j).data
  | fault {σ M t p bl} {m2 : MachineData} {e : ExecError} {i : Nat} (at_ : AtExecute c k σ M t p bl m2) (back : BackFrom m2 (r i)) (result : ExecuteBack c σ M t m2 (.error e) (r i).data) :
      Part c k ke r i fun j ↦ BackFrom c.m (r j) ∧ status (r j).data = ProverAsm.Model.Shim.faultStatusOf e.fault ∧ OutputWritten (r j).data.dmem (reg c.m .rsi) 0 e.pc ∧ Returned c (r j).data

/-- **First arrival**: no library function passes the return address of Execute on its way, at the height of Execute's stack. Two sentences:

- `part`: a part of the way that comes to its end comes to it before the call returns;
- `again`: where the same request for random bytes is asked for ever, `start` still comes to another end before the call returns, or the call never returns.

The contracts of the library say how a call ends, and not through which addresses it runs, so they do not give this. With a library call as one step, and with the return address outside the prover's code (`Call.Legal.outside`), they should. -/
structure FirstArrival : Prop where
  part : ∀ (c : Call) (k ke : Nat), AllPlaced → Placed Prove.LeanvmProverExecute.code k → Placed Execute.ExecuteExecute.code ke → c.Legal → ∀ r : Nat → MachineState, Trace r → r 0 = c.start →
    ∀ i X, Part c k ke r i X → (∃ j, i ≤ j ∧ X j) → ∃ j, i ≤ j ∧ Stays c r i j ∧ X j
  again : ∀ (c : Call) (k : Nat), AllPlaced → Placed Prove.LeanvmProverExecute.code k → c.Legal → ∀ r : Nat → MachineState, Trace r → r 0 = c.start →
    ∀ (V : Seen) (e : BitVec 64) (i h : Nat) (m : MachineData), AtStart c k (r i) → i ≤ h → EntropyEndless r h e m → (∃ j, i ≤ j ∧ Stays c r i j ∧ StartDone c r V e i j) ∨ ∀ b, ¬ BackFrom c.m (r b)

/-! ## The return of the entry -/

/-- **Each execution from a legal entry of `leanvm_prover_execute` comes to one of the ends that the end statement names, or returns; before this place it is at no return of the call.** At the return all of this holds: the outcome of the end statement, with a request for memory
that got none if the status is 4; the way that the execution came there (`Way`: the cause of the status, the words written); and `Returned` (the registers, the flag, the memory that is not changed, and the state that a later call needs). -/
def EntryReturn : Prop := ∀ c : Call, AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → HrkCallsOn r c.rt c.rt.budget e V →
  r 0 = c.start → ∃ j, (∀ i < j, ¬ BackFrom c.m (r i)) ∧ (End e r j ∨ (BackFrom c.m (r j) ∧ ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap (r j).data.dmem (status (r j).data) ∧ (status (r j).data = 4 → NoMemory r 0 j) ∧ Way c r j ∧ Returned c (r j).data))

/-- The conditions on the system for the setups that the call makes, if it finds no pool. -/
def SetupsSmall (c : Call) : Prop := PoolUninit c.m.dmem → ∃ kl, SetupConditions c.rt c.tb c.off kl StartRefused c.start

end

end ProverX64V3Clmul.Shim.ExecuteJoin
