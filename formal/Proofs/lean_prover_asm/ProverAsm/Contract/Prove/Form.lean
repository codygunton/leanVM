module

public import ProverAsm.Contract.Prove.ExecuteOnce

/-!
# One form of the contracts of `cpu::prove`, `execute_with` and `prove_execution`

The contracts that `cpu::prove`'s composition takes and gives, in the one form its callees' proofs and the entry's walk
agree on. It replaces `ExecuteWithSpec`, `ProveExecutionSpec` (`Contract/Prove/Execution.lean`) and `CpuProveSpec`
(`Shim`), whose boundaries do not fit.

* `EnvVocab`: the words for the thread pool that a dispatch uses: its state, the bytes it reads and writes, the
  scratches' lines. The contracts name only these, so one text serves both lines of the tree, whose trusted pool
  definitions differ; each line gives an instance.
* `Leaves`: **what every call that dispatches leaves**, one statement for the three functions: its writes, what the
  runtime may own and hand out, the blocks it keeps, the hole, `bounded_dlog`'s `TABLE`, and the pool for the next call.
  A call may free the blocks it is given (`Gv`) and the scratches' lines (a dispatch that needs a longer one).
* `RunOf`: the run is one that the model allows (`ExecRel`), not a function's value.
* `Reads`: the read-only data and the places that `execute_once` asks for, from the entry down.
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew)
open ProverX64V3Clmul.Execute.ExecOnce (ExecOnceStatics)

@[expose] public section

/-! ## The thread pool -/

/-- **The words for the thread pool a call dispatches to.**
- `threads`: `num_threads()`; `lines`: the heap blocks of the workers' scratches' lines;
- `On E cell tb off`: the dispatcher's `WORKER_ID` at `cell`, its block of thread-local storage at `tb`, `SCRATCH` at
  `@DTPOFF` `off`;
- `State E σ d`: the pool in the memory `d`, the runtime at `σ`: ready, or not yet set up;
- `Reads E d p`, `Writes E d p`: a dispatch in `d` reads, or writes, the byte `p`, besides its stack, the runtime's
  memory and what was unmapped;
- `Same E E'`: the workers of `E` are workers of `E'`, with their blocks of thread-local storage;
- `Image E S m`: what the link and the loader fix and `ProveFrame` lacks, for a call at `m` with `S` bytes of stack:
  `SCRATCH`'s `tls_index` and `@DTPOFF`, `__cxa_thread_atexit_impl` linked, the jump tables of `Layout::build`, `commit`
  and the gathered pass, the tables, vtables and `tls_index`es apart as `commit` asks (`RegionsRo`). `State` has
  `IN_TASK` clear and `ProveFrame` its `tls_index`. No code writes any of it. -/
structure EnvVocab where
  Env : Type
  threads : Env → Nat
  lines : Env → List HeapBlock
  On : Env → BitVec 64 → BitVec 64 → Nat → Prop
  State : Env → RtState → DataMem → Prop
  Reads : Env → DataMem → BitVec 64 → Prop
  Writes : Env → DataMem → BitVec 64 → Prop
  Same : Env → Env → Prop
  Image : Env → Nat → MachineData → Prop

namespace EnvVocab

variable [Kraken.Labels] (V : EnvVocab)

/-- A byte a dispatch reads or writes. -/
def Bytes (E : V.Env) (d : DataMem) (p : BitVec 64) : Prop := V.Reads E d p ∨ V.Writes E d p

/-- **The dispatch's bytes off a call's memory**: none of the runtime's, off the `S` bytes of stack below `m`'s RSP and
the return address, off the objects `rs`; those it writes off the GOT slots. -/
def Off (E : V.Env) (S : Nat) (rs : List (BitVec 64 × Nat)) (σ : RtState) (m : MachineData) : Prop :=
  (∀ p, V.Bytes E m.dmem p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions rs p) ∧
    ∀ p, V.Writes E m.dmem p → GotApart p 1

end EnvVocab

/-! ## What a call leaves -/

/-- **A byte the runtime may come to own or hand out in a call** from `m`, the runtime at `σ`: its own, not data
memory, or in a block the call may free (`Fd`). -/
def Source (σ : RtState) (m : MachineData) (Fd : HeapBlock → Prop) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b, Fd b ∧ InRange b.1 b.2 p

/-- **The blocks a call may free**: those it is given, `Gv`, and the scratches' lines. -/
def Freed (V : EnvVocab) (E : V.Env) (Gv : List HeapBlock) (b : HeapBlock) : Prop := b ∈ Gv ∨ b ∈ V.lines E

/-- **What a call that dispatches leaves**, from `m` (the runtime at `σ`, the pool `E`, `TABLE` in the state `dt`) to
`m'` (at `σ'`, `E'`, `dt'`), with `S` bytes of stack: it writes the bytes `W` of its caller, is given the blocks `Gv`
and hands out `bl`.
- `post`: the runtime's frame; besides its stack and the runtime's memory the call writes `W`, the dispatches' bytes,
  `TABLE` with its blocks, and the given blocks; every mapped byte but the runtime's and those of the blocks it may free
  (`Freed`) stays mapped;
- `workers`: the runtime's threads are the same, unless the call set the pool up (`ThreadsStep`);
- `own`, `live`, `out`: the runtime's memory, the live blocks and the blocks handed out come from what the runtime
owned, unmapped memory, the given blocks and the scratches' lines; a block handed out may be a given one;
- `keeps`: every other live block stays live;
- `table` to `tableOff`: `TABLE` as it was, or built, its new blocks from the same memory as `bl`; none of its bytes a
  dispatch's or a block's of `bl`;
- `state` to `same`: the pool for the next dispatch, on the same dispatcher and threads, reading and writing only what
it did, the runtime's, unmapped or given memory, and no byte of `bl`; a line of its scratches is one of `E`'s or comes
from the same memory as `bl` (`lineSrc`). -/
structure Leaves [Kraken.Labels] (V : EnvVocab) (rt : Runtime) (S : Nat) (σ σ' : RtState) (E E' : V.Env)
    (dt dt' : Option GPowHdr) (W : BitVec 64 → Prop) (Gv bl : List HeapBlock) (m m' : MachineData) : Prop where
  post : CallPost rt S σ σ' (fun p ↦ W p ∨ V.Writes E m.dmem p ∨ TableMem dt' p ∨ InRegions Gv p)
    (fun p ↦ ∃ b, Freed V E Gv b ∧ InRange b.1 b.2 p) m m'
  workers : ThreadsStep σ σ' m m'
  own : ∀ p, σ'.own p → Source σ m (Freed V E Gv) p
  live : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i)
  keeps : ∀ b ∈ σ.live, ¬ Freed V E Gv b → b ∈ σ'.live
  out : bl.Nodup ∧ ∀ b ∈ bl, 0 < b.2 ∧ b ∈ σ'.live ∧ ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i)
  df : m'.df = false
  hole : HoleKept m m'
  table : DlogTableAt σ' m'.dmem dt'
  step : TableStep dt dt'
  tableSrc : ∀ b ∈ tableNew dt dt', ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i)
  tableOff : ∀ p, TableMem dt' p → ¬ V.Bytes E' m'.dmem p ∧ ¬ InRegions bl p
  state : V.State E' σ' m'.dmem
  on : ∀ cell tb off, V.On E cell tb off → V.On E' cell tb off
  threads : ∀ T, TopologyAt T m.dmem → V.threads E' = T
  bytes : ∀ p, V.Bytes E' m'.dmem p → ¬ σ'.own p ∧ ¬ InRegions bl p ∧
    (V.Bytes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions Gv p)
  writes : ∀ p, V.Writes E' m'.dmem p → V.Writes E m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions Gv p
  lines : ∀ b ∈ bl, b ∉ V.lines E'
  lineSrc : ∀ b ∈ V.lines E', b ∈ V.lines E ∨ ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i)
  same : V.Same E E'

/-! ## The run -/

variable {Trace Block : Type}

/-- **`C'` is `C` with a run that the model allows** on the program `program` in memory (`ExecRel`, with `T` threads):
`execute_with` with segments is a relation, so a contract names a run, not the run. -/
def RunOf (C : Callees (EntryTypes Trace Block)) (T : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (C' : Callees (EntryTypes Trace Block)) : Prop :=
  ∃ run, ExecRel T (planOf program) program.decoded.witness (x.input.word0, x.input.word1) run ∧ C' = withRun C run

/-- What `build` reads of a run: its trace's `bytecode_count` one count for each instruction, its memory's length a
power of two (`execute.rs:923`). -/
def RunShape (XR : ExecRepr Trace Block) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) : Prop :=
  (XR.traceData e.trace).2.1.size = program.decoded.prog.length ∧ e.mem.len = 2 ^ Nat.log2 e.mem.len

/-! ## What the calls read -/

/-- **The read-only data and the places a call needs down to `execute_once`**, with `S` bytes of stack and its objects
`rs`: the environment's read-only part (`ProveFrame`: RSP `8` modulo `16`, the tables; `Image`); the plan well formed
(`PW`); `execute_once`'s own data (`ExecOnceStatics`) off the stack and `rs`; neither written by a dispatch or part of
`TABLE`; no live block on the stack; `TABLE` in the state `dt`, its bytes and blocks off the stack, `rs` and the
dispatches'. -/
structure Reads [Host] (V : EnvVocab) (S : Nat) (σ : RtState) (E : V.Env) (dt : Option GPowHdr)
    (PW : ProverAsm.Model.Execute.Plan → Prop) (program : ProverAsm.Model.Shim.Program) (rs : List (BitVec 64 × Nat))
    (m : MachineData) : Prop where
  frame : ProveFrame S m
  image : V.Image E S m
  frameOff : ∀ p, InRegions proveRo p → ¬ V.Writes E m.dmem p ∧ ¬ TableMem dt p
  plan : PW (planOf program)
  statics : ExecOnceStatics σ m.dmem (TranscriptTier.stackRegion m S) rs
  staticsOff : ∀ p, InRegions ProverX64V3Clmul.Execute.ExecOnce.staticRegions p → ¬ V.Writes E m.dmem p ∧
    ¬ TableMem dt p
  stack : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)
  table : DlogTableAt σ m.dmem dt
  tableOff : ∀ p, TableMem dt p → ¬ scratchRet m S p ∧ ¬ InRegions rs p ∧ ¬ V.Bytes E m.dmem p

/-- **The program and its witness in memory**: the program at `pa` with its blocks `bl`, each once, live, off the
call's stack, the objects `rs` and `TABLE`; the witness slice at RDX of RCX elements, in live blocks off the stack,
`rs`, the dispatches' writes and `TABLE`'s; the public input at R8. -/
def ProgramIn [Kraken.Labels] (V : EnvVocab) (PR : ProgramRepr) (S : Nat) (σ : RtState) (E : V.Env)
    (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  PR.programAt m.dmem (reg m .rsi) program bl ∧ bl.Nodup ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧ ¬ TableMem dt (b.1 + BitVec.ofNat 64 i)) ∧
    RegionsApart bl rs ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧ (∀ b ∈ wbl, b ∈ σ.live) ∧
      RegionsApart wbl rs ∧ ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧
        ¬ V.Writes E m.dmem (b.1 + BitVec.ofNat 64 i) ∧ ¬ TableMem dt (b.1 + BitVec.ofNat 64 i)) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    ∀ j < 6, fieldOf m.dmem (reg m .r8) j = (publicInputWords x.input).getD j 0

/-! ## `execute_with` -/

/-- `execute_with(slot, &program, witness, len, &public, &mut lanes)`'s precondition (RDI, RSI, RDX, RCX, R8, R9): the
runtime's; the program and its witness (`ProgramIn`); an empty `Vec` at R9; the slot, the program, the public input and
the `Vec` the caller's (`CallerObjs`) and apart, the slot and the `Vec` off the GOT slots; what it reads (`Reads`); the
pool `E` ready or not yet set up, its bytes off those objects and the program's blocks. -/
def ExecuteWithPre [Host] (V : EnvVocab) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (E : V.Env)
    (dt : Option GPowHdr) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)]
  RtPre rt S σ m ∧ m.df = false ∧ ProgramIn V PR S σ E dt x program bl [(reg m .rdi, 296), (reg m .r9, 24)] m ∧
    fieldOf m.dmem (reg m .r9) 0 = 0 ∧ fieldOf m.dmem (reg m .r9) 2 = 0 ∧ CallerObjs σ m S rs ∧
    TranscriptTier.Disjoint rs ∧ GotApart (reg m .rdi) 296 ∧ GotApart (reg m .r9) 24 ∧
      Reads V S σ E dt PW program rs m ∧
    V.State E σ m.dmem ∧ V.Off E S (rs ++ bl) σ m

/-- `execute_with`'s postcondition: `Leaves` with the slot and the `Vec` written, nothing given, the run's blocks `ebl`
and the lanes' `kbl` handed out; `TOPOLOGY` initialized; for a run the model allows on the pool's threads, the `Vec`
holds its lanes and the slot the run (its first word not the error's niche `-1`) or its error, as `ResultAt` has
`ProveError::Execution` one word further. -/
def ExecuteWithPost [Kraken.Labels] (V : EnvVocab) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState)
    (E : V.Env) (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program)
      (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  ∃ σ' E' dt' ebl kbl, Leaves V rt S σ σ' E E' dt dt' (fun p ↦ InRange res 296 p ∨ InRange v 24 p) []
    (ebl ++ kbl) m m' ∧
    SlotsKept σ' [(res, 296), (v, 24)] ∧ TopologyAt (V.threads E') m'.dmem ∧
    ∃ run : Except (EntryTypes Trace Block).ExecError (Execution (EntryTypes Trace Block)) × Blocks,
      ExecRel (V.threads E') (planOf program) program.decoded.witness (x.input.word0, x.input.word1) run ∧
      XR.vecAt m'.dmem v run.2 kbl ∧
      match run.1 with
      | .ok e => fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt m'.dmem res e ebl ∧ RunShape XR program e
      | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧
        ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
          (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
          (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **`execute_with`'s contract** on the input `x`, for plans that meet `PW`. -/
def ExecuteWithSpec [Host] (V : EnvVocab) (PR : ProgramRepr) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop) : Prop :=
  ∀ σ E dt program bl, V.On E cell tb off →
    SpecOrAlloc (Kraken.label! executeWithLabel) (ExecuteWithPre V PR rt S σ E dt x PW program bl)
      (ExecuteWithPost V XR rt S σ E dt x program)

/-! ## `prove_execution` -/

/-- `prove_execution(res, &program, exec, blocks, &public, rate)`'s precondition (RDI, RSI, RDX, RCX, R8, R9): the
runtime's; the program at RSI, its blocks `bl`; the run `e` at RDX and its lanes `ks` in the `Vec` at RCX, both moved
in, their blocks `ebl` and `kbl`; the blocks each once, live, off the stack and the written objects, the given ones none
of the scratches' lines and off the program and the public input; the public input; the rate `ρ`, in `1..=4`; the
objects the caller's and apart, the written ones and the program off the GOT slots; the read-only data (`ProveFrame`);
`TABLE`; `TOPOLOGY` initialized, the pool ready or not yet set up, its bytes off the objects and the blocks. -/
def ProveExecutionPre [Host] (V : EnvVocab) (PR : ProgramRepr) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (σ : RtState) (E : V.Env) (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let ws := [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)]
  let rs := ws ++ [(reg m .rsi, 216), (reg m .r8, 48)]
  RtPre rt S σ m ∧ m.df = false ∧ ProveFrame S m ∧ V.Image E S m ∧
    (∀ p, InRegions proveRo p → ¬ V.Writes E m.dmem p ∧ ¬ TableMem dt p) ∧
    PR.programAt m.dmem (reg m .rsi) program bl ∧
    XR.execAt m.dmem (reg m .rdx) e ebl ∧ RunShape XR program e ∧ XR.vecAt m.dmem (reg m .rcx) ks kbl ∧
    (bl ++ ebl ++ kbl).Nodup ∧ (∀ b ∈ bl ++ ebl ++ kbl, b ∈ σ.live) ∧
    (∀ b ∈ bl ++ ebl ++ kbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    RegionsApart (bl ++ ebl ++ kbl) ws ∧ RegionsApart (ebl ++ kbl) [(reg m .rsi, 216), (reg m .r8, 48)] ∧
    (∀ b ∈ ebl ++ kbl, b ∉ V.lines E) ∧
    (∀ j < 6, fieldOf m.dmem (reg m .r8) j = (publicInputWords x.input).getD j 0) ∧
    (reg m .r9).toNat = ρ ∧ 1 ≤ ρ ∧ ρ ≤ 4 ∧ CallerObjs σ m S rs ∧ TranscriptTier.Disjoint rs ∧
    (∀ q ∈ ws, GotApart q.1 q.2) ∧ GotApart (reg m .rsi) 216 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ DlogTableAt σ m.dmem dt ∧
    (∀ p, TableMem dt p → ¬ scratchRet m S p ∧ ¬ InRegions (rs ++ (bl ++ ebl ++ kbl)) p ∧ ¬ V.Bytes E m.dmem p) ∧
    TopologyAt (V.threads E) m.dmem ∧ V.State E σ m.dmem ∧ V.Off E S (rs ++ (bl ++ ebl ++ kbl)) σ m

/-- `prove_execution`'s postcondition: `Leaves` with the slot, the run's place and the `Vec` written, the run's and the
lanes' blocks given (`UnconstrainedReads` hands one of them out again), the result's blocks `rbl` handed out; the slot
holds `proveExecBytes` (`ResultAt`). -/
def ProveExecutionPost [Kraken.Labels] (V : EnvVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat)
    (σ : RtState) (E : V.Env) (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) :
    Prop :=
  let ws := [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)]
  ∃ σ' E' dt' rbl, Leaves V rt S σ σ' E E' dt dt' (InRegions ws) (ebl ++ kbl) rbl m m' ∧ SlotsKept σ' ws ∧
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc) (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
      (fieldOf m'.dmem (reg m .rdi)) m'.dmem (proveExecBytes C x.prog x.input program e ks ρ) rbl

/-- **`prove_execution`'s contract** on the input `x`, for a run `e` with the lanes `ks` that the model allows
`execute_with` on `program` with the pool's threads: the model leaves out the Rust's assertions, which only such a run
is known to pass. -/
def ProveExecutionSpec [Host] (V : EnvVocab) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block))
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (x : Input) : Prop :=
  ∀ σ E dt program bl e ks ebl kbl ρ, V.On E cell tb off →
    ExecRel (V.threads E) (planOf program) program.decoded.witness (x.input.word0, x.input.word1) (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ)
      (ProveExecutionPost V C rt S σ E dt x program e ks ebl kbl ρ)

/-! ## `cpu::prove` -/

/-- `cpu::prove(res, &program, witness, len, &public, rate)`'s precondition (RDI, RSI, RDX, RCX, R8, R9): the runtime's;
the program and its witness (`ProgramIn`); the rate `ρ`; the slot, the program and the public input the caller's and
apart, the slot and the program off the GOT slots; what it reads (`Reads`); the pool ready or not yet set up, its
bytes off those objects and the program's blocks. -/
def CpuProvePre [Host] (V : EnvVocab) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (E : V.Env)
    (dt : Option GPowHdr) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (m : MachineData) : Prop :=
  let rs := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]
  RtPre rt S σ m ∧ m.df = false ∧ ProgramIn V PR S σ E dt x program bl [(reg m .rdi, 296)] m ∧
    (reg m .r9).toNat = ρ ∧ CallerObjs σ m S rs ∧ TranscriptTier.Disjoint rs ∧ GotApart (reg m .rdi) 296 ∧
    GotApart (reg m .rsi) 216 ∧ Reads V S σ E dt PW program rs m ∧ V.State E σ m.dmem ∧ V.Off E S (rs ++ bl) σ m

/-- `cpu::prove`'s postcondition: `Leaves` with the slot written, nothing given, the result's blocks `rbl` handed out;
the slot holds the bytes of the model with a run that it allows (`RunOf`, at a rate in `1..=4`; at another no run is
made). A bad rate returns before any dispatch, so `TOPOLOGY` may still be uninitialized. -/
def CpuProvePost [Kraken.Labels] (V : EnvVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat)
    (σ : RtState) (E : V.Env) (dt : Option GPowHdr) (x : Input) (program : ProverAsm.Model.Shim.Program) (ρ : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ' E' dt' rbl C', Leaves V rt S σ σ' E E' dt dt' (InRange (reg m .rdi) 296) [] rbl m m' ∧
    SlotsKept σ' [(reg m .rdi, 296)] ∧ (1 ≤ ρ ∧ ρ ≤ 4 → RunOf C (V.threads E') x program C') ∧
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc) (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
      (fieldOf m'.dmem (reg m .rdi)) m'.dmem (proveBytes C' x.prog x.input program program.decoded.witness ρ) rbl

/-- **`cpu::prove`'s contract** on the input `x`, for a program `start` returns on `x` whose plan meets `PW`. -/
def CpuProveSpec [Host] (V : EnvVocab) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (rt : Runtime)
    (S : Nat) (cell tb : BitVec 64) (off : Nat) (x : Input) (PW : ProverAsm.Model.Execute.Plan → Prop) : Prop :=
  ∀ σ E dt program bl ρ, V.On E cell tb off → StartProgram x program →
    SpecOrAlloc (Kraken.label! cpuProveLabel) (CpuProvePre V PR rt S σ E dt x PW program bl ρ)
      (CpuProvePost V C rt S σ E dt x program ρ)

/-! ## Two checks of the form -/

section
variable [Kraken.Labels] {V : EnvVocab} {rt : Runtime} {S : Nat} {σ σ1 : RtState} {E E1 : V.Env}
  {dt dt1 : Option GPowHdr} {W : BitVec 64 → Prop} {Gv bl : List HeapBlock} {m m1 : MachineData}

/-- **A live block that is neither given nor a scratch's line keeps its bytes from the runtime.** -/
theorem Leaves.block (h : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m m1) {b : HeapBlock} (hb : b ∈ σ.live)
    (hn : ¬ Freed V E Gv b) : ∀ i < b.2, ¬ σ1.own (b.1 + BitVec.ofNat 64 i) :=
  h.post.2.2.1.1 b (h.keeps b hb hn)

/-- **What a second call may take or hand out, the first could**: `Gv1` is given to the second from what the first
handed out (`bl`) or from the caller's `Gv`. So `own`, `live`, `out`, `tableSrc` and `lineSrc` compose. -/
theorem Leaves.source_trans {Gv1 : List HeapBlock} (h : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m m1)
    (hk : ∀ p, (m.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ Source σ m (Freed V E Gv) p)
    (hg : ∀ b ∈ Gv1, b ∈ bl ∨ b ∈ Gv) {p : BitVec 64} (hp : Source σ1 m1 (Freed V E1 Gv1) p) :
    Source σ m (Freed V E Gv) p := by
  have hoff : ∀ {b : HeapBlock}, InRange b.1 b.2 p → b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := fun _ ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases hp with h2 | h2 | ⟨b, hb | hb, hbp⟩
  · exact h.own p h2
  · rcases hm : m.dmem.get? p with _ | v
    · exact .inr (.inl (by rw [hm]; rfl))
    · rcases hk p (by rw [hm]; rfl) with h3 | h3
      · rw [Option.isNone_iff_eq_none] at h2
        rw [h2] at h3
        cases h3
      · exact h3
  · rcases hg b hb with hb | hb
    · have := (h.out.2 b hb).2.2 _ hbp
      rwa [hoff hbp] at this
    · exact .inr (.inr ⟨b, .inl hb, hbp⟩)
  · rcases h.lineSrc b hb with h3 | h3
    · exact .inr (.inr ⟨b, .inr h3, hbp⟩)
    · have := h3 _ hbp
      rwa [hoff hbp] at this

end

#guard_axioms Leaves.block
#guard_axioms Leaves.source_trans

end

end ProverAsm.Contract.Prove.Form
