module

public import ProverAsm.Contract.Commit.RowsMessage
public import ProverAsm.Contract.Commit.MerkleBuilderRep
public import ProverAsm.Whir.Rec.Commit.New
public import ProverAsm.Commit.X64.Finish.Flag
public import ProverAsm.Whir.Rec.Commit.Walks2
import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverAsm.Heavy

/-!
# The Merkle sink's job at the encode of a level's next commitment (x86-64)

The encode hands each block of finished rows to a sink, the closure that `commit_keeping` has too: it loads the builder's address and calls `MerkleBuilder::absorb`. Its job is the builder's state. `commit_keeping`'s
proof (`Commit/X64/Keep`) gives the job for its own frame and its own builder only. Here the job is a premise, `RecSink`, in the form that both callees of the encode ask.

- `SinkAt`: the sink can take each block of the encode `a` once, and its bytes are off what the call uses. `SinkWinAt`: what `transform` asks beside it, for its window.
- `SinkRan`: what both callees give of the sink at their return (`SinkRan.of_message`, `SinkRan.of_rows`).
- `MessagePlain`, `RowsPlain`: the clauses of the two preconditions that are not of the sink. `withMessagePre_of`, `rowsPre_of`: the preconditions from the two halves.
- `RecSink`: at each call of the encode with the new builder in place there is such a job, and after the sink ran the builder is full: `finish` gives the tree of the committed word.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (ligeroCommitExt wordAt)
open ProverAsm.Commit.X64.Finish (FlagsSet)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- **The sink's half of a call of the encode `a`**, at the callee's entry `m` with `S` bytes of stack: the job `j`, its bytes `J`, its heap `H`. `rs`: what the call reads or writes beside the job.

- `ready`, `fits`: the job can take each block. `stack`, `dispatch`, `heapRo`, `inputs`, `cells`, `got`, `jobGot`, `inTask`: its bytes and the memory that it may take are off all that the code uses.
- `fresh`, `same`: what the runtime may take is the job's to take, and `Same` fixes the rest. `heap`: the job's blocks are live.
- `admissible`: the sink's code is realized, each block claimed once, for the stacks off the hole. -/
structure SinkAt (StpS : MachineState → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (rs : List (BitVec 64 × Nat)) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  ready : j.Ready a.firstRow a.windowRows (a.blockLog T) (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane) m.dmem
  fits : ∀ i < a.windowRows / 2 ^ a.blockLog T, j.Fits (a.blockLog T) (a.firstRow + i * 2 ^ a.blockLog T) (2 ^ a.blockLog T * a.numNtts) m.dmem
  stack : ∀ q, scratchRet m S q → ¬ JobByte J H m.dmem q ∧ ¬ InHole q ∧ ¬ j.Fresh q
  dispatch : ∀ q, JobByte J H m.dmem q ∨ j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  heapRo : ∀ q, HeapAt H m.dmem q ∨ j.Fresh q → ¬ dispatchRo T q
  inputs : ∀ q, InRegions rs q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  cells : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  got : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → ¬ j.Fresh q
  jobGot : ∀ q, J q → GotApart q 1 ∧ ¬ σ.own q
  inTask : ¬ JobByte J H m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧ ¬ j.Fresh (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  fresh : ∀ q, RtMem σ T sc.lines m.dmem q → j.Fresh q
  same : ∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q → ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q
  heap : HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m
  admissible : SinkAdmissibleOnceTo StpS InHole (dispatchRo T) exe rt Ss T a j J H

/-- **What `transform` asks of the job beside `SinkAt`**, with the table's buffers `ev`, `tb`: the job's claims as the older form of the contract has them. -/
def SinkWinAt (exe : Executable) (rt : Runtime) (σ : RtState) (T : Nat) (cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (ev tb : BitVec 64) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∃ Ss', SinkAdmissible exe rt Ss' a.sink j a.firstRow (a.blockLog T) (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane) σ T sc cell (a.blockEff j (a.blockLog T)) j.Same
    (j.Ready a.firstRow a.windowRows (a.blockLog T) (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane)) j.Inv J H (a.claimReady j (a.blockLog T))
    (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p) (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T) (a.windowRows / 2 ^ a.blockLog T)

/-- **The sink ran**: between the states `m` and `m'` of a call that wrote `W` beside, the sink was called once on each block, in some order, and the runtime went from `σ` to `σ'`. -/
def SinkRan (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lines' : Nat → BitVec 64 × Nat) (W : BitVec 64 → Prop) (a : TransformArgs) (j : SinkJob)
    (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  ∃ bs d, Blocks a.firstRow a.windowRows (a.blockLog T) bs ∧ j.Same d (sinkRun j.eff a.N a.start a.numNtts (a.blockLog T) a.lane bs m.dmem) ∧ DispatchPostAt rt S σ σ' pool wp cell T sc W d lines' m m' ∧
    JobHeap σ' T sc.tbs sc.off lines' H m'.dmem

/-- The arguments' regions of `with_message`, its tables and what it only reads. -/
def messageInputs (a : WithMessageArgs) (ntt ev tb : BitVec 64) : List (BitVec 64 × Nat) := a.regions ntt ev tb ++ tableRegions runLayersTables ++ withMessageRo a

/-- The arguments' regions of `transform` with result `res`, its tables, the `tls_index` of `SCRATCH`, and the `call` slot of the sink's vtable. -/
def rowsInputs (a : TransformArgs) (res ntt ev tb : BitVec 64) : List (BitVec 64 × Nat) := a.regions res ntt ev tb ++ tableRegions transformTables ++ [(addrOf scratchTlsIndexLabel, 16), (a.sink.vtable + BitVec.ofNat 64 vtableCall, 8)]

/-- **The clauses of `WithMessagePre` that are not of the sink's job.** -/
structure MessagePlain (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : WithMessageArgs) (ev tb : BitVec 64) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  runtime : RtPre rt S σ m
  poolReady : PoolReady σ T pool wp cell sc m.dmem
  self : reg m .rdi = a.self
  record : a.SelfAt (a.enc.blockLog T) m.dmem
  ntt : NttAt m.dmem (reg m .rsi) ev tb a.N
  noOut : reg m .rdx = 0
  msgPtr : reg m .rcx = a.msgPtr
  msgLen : (reg m .r8).toNat = a.rows.length
  msg : KsAt m.dmem a.msgPtr a.rows
  msgNe : a.msgPtr ≠ 0
  len : a.rows.length = 2 ^ (a.N - a.start) * a.numNtts
  lanes : 0 < a.numNtts ∧ a.numNtts ≤ 4096
  rate : 1 ≤ a.start ∧ a.start < a.N ∧ a.N ≤ 48
  plan : planDeepStart T a.N a.numNtts a.start = a.start
  tables : TablesAt m S runLayersTables
  vtable : VtableSlotAt m.dmem (addrOf withMessageVtableLabel) vtableCall (Kraken.label! ((transformVtables.lookup withMessageVtableLabel).getD ""))
  sinkSlot : VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry
  sinkNe : a.sink.data ≠ 0
  inTaskIndex : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  scratchIndex : TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel)
  dtpoff : ScratchDtpoff sc.off
  cxa : CxaThreadAtexitLinked
  regions : RegionsRo σ m S (a.regions (reg m .rsi) ev tb) (tableRegions runLayersTables ++ withMessageRo a)
  scratch : ScratchPre T sc (a.regions (reg m .rsi) ev tb ++ tableRegions runLayersTables ++ withMessageRo a)
  scrStack : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m S q
  panic : PanicFree S (a.regions (reg m .rsi) ev tb ++ tableRegions runLayersTables ++ withMessageRo a ++ sc.regions T) m
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions runLayersTables ++ withMessageRo a ++ [(TranscriptTier.panicCountAddr, 8)])
  shared : SharedApart σ S pool wp T cell sc (a.regions (reg m .rsi) ev tb ++ tableRegions runLayersTables ++ withMessageRo a) m (tableRegions runLayersTables ++ withMessageRo a)
  inTask : m.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
  inTaskOff : ¬ σ.own (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧ GotApart (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 ∧ ¬ scratchRet m S (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
    ¬ InRegions (sc.regions T ++ a.regions (reg m .rsi) ev tb ++ tableRegions runLayersTables ++ withMessageRo a) (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskPool : ¬ (DispatchReads pool wp T cell m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∨ WorkerMem σ wp T sc.tbs m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel)) ∧
    (2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel))

/-- **The clauses of `TransformRowsPreOnceTo` that are not of the sink's job**, with the table's buffers `ev`, `tb`. -/
structure RowsPlain (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (rows : List K) (ev tb : BitVec 64) (m : MachineData) : Prop where
  message : RowsMessage a rows
  whole : a.windowRows = 2 ^ a.N ∧ a.firstRow = 0
  plan : a.start < planDeepStart T a.N a.numNtts a.start ∧ planDeepStart T a.N a.numNtts a.start < a.N
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  runtime : RtPre rt S σ m
  poolReady : PoolReady σ T pool wp cell sc m.dmem
  tables : TablesAt m S transformTables
  vtables : VtablesAt m.dmem transformVtables
  ntt : NttAt m.dmem (reg m .rsi) ev tb a.N
  win : reg m .rdx = a.win
  window : WindowAt m.dmem a.win a.w (a.windowRows * a.numNtts) a.numNtts a.firstRow
  start : (reg m .rcx).toNat = a.start
  rate : 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63
  src : reg m .r8 = a.src
  source : RowsSource a rows m.dmem
  sink : reg m .r9 = a.sink.data
  sinkNe : a.sink.data ≠ 0
  arg : Mapped m.dmem (off (rspOf m) 8) 8
  sinkVt : stackArg m 1 = a.sink.vtable.toNat
  sinkSlot : VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry
  result : Mapped m.dmem (reg m .rdi) 48
  regions : RegionsRo σ m S (a.regions (reg m .rdi) (reg m .rsi) ev tb) (tableRegions transformTables)
  scratch : ScratchPre T sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables)
  panic : PanicFree S (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T) m
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions transformTables ++ [(TranscriptTier.panicCountAddr, 8)])
  shared : SharedApart σ S pool wp T cell sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables) m (tableRegions transformTables)
  dispatchOff : DispatchOff S σ T pool wp sc m
  slotOff : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
    ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  slotArgs : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q ∧ ¬ InRange (reg m .r8) 32 q ∧ q ≠ sc.tbs 0 + addrOf inTaskDtpoffLabel
  vtWindow : ∀ v ∈ transformVtables, ∀ q, InRange (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 q → ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q
  inTask : m.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
  caller : CallerMem S σ T pool wp cell sc a (sc.tbs 0 + addrOf inTaskDtpoffLabel) m

/-- **The sink of the recursive prover's encode**: the word at 136 of its frame holds the builder's address. -/
def recSink (m0 : MachineData) : Sink := ⟨fr m0 136, addrOf sinkL, Kraken.label! "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_"⟩

/-- The words of a polynomial, in the order of its rows. -/
def polyWords (p : Array E) : List K := (List.range (3 * p.size)).map (wordAt p)

end

/-- **The job of the encode's sink**, for a level's next commitment of the polynomial `p` of `2^(L + 4)` scalars at the rate `2^-rate`, with callees that use `Sr` bytes of stack.

Premises on the state `m` at the entry of `transform` or `with_message`: what the prover keeps (`CallKept`), the new builder at 1168 with its blocks held and its counters aligned, its address at 136, and the sizes. `a` is the encode, `rs` what the call reads or
writes beside the sink: ranges of the frame off the builder and its address, held blocks that are not the builder's, and the callees' read-only data.

Result: a job with `SinkAt`, its contract for one call, and its two algebraic facts; for `transform`, whose arguments are all in `rs`, also `SinkWinAt`. After the sink ran, the builder holds its flags, all set, in a new block that is no thread's scratch, and `finish` gives the cut tree of the
committed word. Besides what code that dispatches may write and `W`, only the builder's bytes changed. -/
def RecSink [Host] (StpS : MachineState → Prop) (rt : Runtime) (S Sr Ss lanes : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) : Prop :=
  ∀ (m : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (L rate : Nat) (p : Array E) (a : TransformArgs) (np up : BitVec 64) (ups : List (BitVec 64)) (rs : List (BitVec 64 × Nat)),
    let B := Builder.new (2 ^ (L + rate)) 48 48 48 lanes
    let sc' : Scratches := { sc with lines := lines' }
    CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m → 1 ≤ L → L ≤ 26 → 1 ≤ rate → rate ≤ 24 → p.size = 2 ^ (L + 4) →
    BuilderAt m.dmem (fr m0 1168) lanes B np up ups none → (builderRegions (fr m0 1168) np up ups none B).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) → (∀ u ∈ ups, u.toNat % 8 = 0) → (∀ b ∈ builderBlocks (fr m0 1168) np up ups B, b ∈ own) →
    FrWord m0 136 (fr m0 1168).toNat m → a.N = L + rate → a.start = rate → a.numNtts = 48 → a.nLanes = 48 → a.firstRow = 0 → a.windowRows = 2 ^ (L + rate) → a.msg = rowsAsLanes (polyWords p) 48 (2 ^ L) → a.sink = recSink m0 →
    (∀ r ∈ rs, (∃ o, r.1 = fr m0 o ∧ o + r.2 + 48 ≤ recFrame ∧ (o + r.2 ≤ 136 ∨ 144 ≤ o) ∧ (o + r.2 ≤ 1168 ∨ 1496 ≤ o)) ∨ (∃ b ∈ own, b ∉ builderBlocks (fr m0 1168) np up ups B ∧ r.1 = b.1 ∧ r.2 ≤ b.2) ∨
      r ∈ tableRegions transformTables ++ tableRegions runLayersTables ++ [(addrOf inTaskTlsIndexLabel, 16), (addrOf scratchTlsIndexLabel, 16), (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall, 8),
        (addrOf sinkL + BitVec.ofNat 64 vtableCall, 8)]) →
    ∃ j J H, SinkAt StpS Host.exe rt Sr Ss σ' T pool wp cell sc' a rs j J H m ∧ ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS rt Ss a.sink j J H ∧ j.Steps ∧ j.Composes J H ∧
      (∀ ev tb', NttAt m.dmem (reg m .rsi) ev tb' a.N → (∀ r ∈ rowsInputs a (reg m .rdi) (reg m .rsi) ev tb', r ∈ rs) → SinkWinAt Host.exe rt σ' T cell sc' a ev tb' j J H m) ∧
      ∀ (m' : MachineData) (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (W : BitVec 64 → Prop), (∀ q, W q → InRegions rs q) → SinkRan rt Sr σ' σ'' T pool wp cell sc' lines'' W a j H m m' →
        ∃ (B' : Builder) (f : BitVec 64) (n : Nat) (done : Nat → Bool) (t : CutTree), BuilderAt m'.dmem (fr m0 1168) lanes B' np up ups (some (f, n)) ∧ FlagsAt m'.dmem B' (some (f, n)) done ∧ FlagsSet m'.dmem (some (f, n)) ∧
          0 < n ∧ (f, n) ∈ σ''.live ∧ (f, n) ∉ σ'.live ∧ (f, n) ∉ ({ sc with lines := lines'' } : Scratches).blocks T ∧
          SameOutside m.dmem m'.dmem (fun q ↦ DispatchMem Sr σ' pool wp T sc' m q ∨ W q ∨ InRegions (builderRegions (fr m0 1168) np up ups none B) q) ∧ builderBlocks (fr m0 1168) np up ups B' = builderBlocks (fr m0 1168) np up ups B ∧ B'.finish = some t ∧ t.numLeaves = 2 ^ (L + rate) ∧ t.cut = cutOf (L + rate) ∧
          ∀ j i, t.cut ≤ j → j ≤ L + rate → i < 2 ^ (L + rate - j) → t.node j i = treeNode (L + rate) (ligeroCommitExt p L 4 rate) j i

end

public section

section
variable [Kraken.Labels] {StpS : MachineState → Prop} {exe : Executable} {rt : Runtime} {S Ss : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {m m' : MachineData}

/-- **The precondition of `with_message`** from its two halves. -/
theorem withMessagePre_of {a : WithMessageArgs} {ev tb : BitVec 64} (h : MessagePlain rt S σ T pool wp cell sc a ev tb m)
    (hj : SinkAt StpS exe rt S Ss σ T pool wp cell sc a.enc (messageInputs a (reg m .rsi) ev tb) j J H m) : WithMessagePre StpS InHole exe rt S Ss σ T pool wp cell sc a ev tb j J H m where
  df := h.df
  align := h.align
  runtime := h.runtime
  poolReady := h.poolReady
  self := h.self
  record := h.record
  ntt := h.ntt
  noOut := h.noOut
  msgPtr := h.msgPtr
  msgLen := h.msgLen
  msg := h.msg
  msgNe := h.msgNe
  len := h.len
  lanes := h.lanes
  rate := h.rate
  plan := h.plan
  tables := h.tables
  vtable := h.vtable
  sinkSlot := h.sinkSlot
  sinkNe := h.sinkNe
  inTaskIndex := h.inTaskIndex
  scratchIndex := h.scratchIndex
  dtpoff := h.dtpoff
  cxa := h.cxa
  regions := h.regions
  scratch := h.scratch
  scrStack := h.scrStack
  panic := h.panic
  rodata := h.rodata
  shared := h.shared
  inTask := h.inTask
  inTaskOff := h.inTaskOff
  inTaskPool := h.inTaskPool
  inTaskJob := hj.inTask
  ready := hj.ready
  fits := fun i hi ↦ by have := hj.fits i hi; rwa [show a.enc.firstRow = 0 from rfl, Nat.zero_add] at this
  stack := hj.stack
  job := hj.dispatch
  heapRo := hj.heapRo
  inputs := hj.inputs
  cells := hj.cells
  got := hj.got
  jobGot := hj.jobGot
  fresh := hj.fresh
  same := hj.same
  heap := hj.heap
  admissible := hj.admissible

/-- **The precondition of `transform` with the source `Rows`** from its two halves. -/
theorem rowsPre_of {a : TransformArgs} {rows : List K} {ev tb : BitVec 64} (h : RowsPlain rt S σ T pool wp cell sc a rows ev tb m)
    (hj : SinkAt StpS exe rt S Ss σ T pool wp cell sc a (rowsInputs a (reg m .rdi) (reg m .rsi) ev tb) j J H m) (hw : SinkWinAt exe rt σ T cell sc a ev tb j J H m) :
    TransformRowsPreOnceTo StpS InHole exe rt S Ss σ T pool wp cell sc a rows j J H m := by
  have arg : ∀ r ∈ a.regions (reg m .rdi) (reg m .rsi) ev tb, ∀ q, InRange r.1 r.2 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q := fun r hr q hq ↦
    hj.inputs q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩
  have win : ∀ i < 8 * (a.windowRows * a.numNtts), ¬ JobByte J H m.dmem (off a.w i) := fun i hi ↦ (arg (a.w, 8 * (a.windowRows * a.numNtts)) (by simp [TransformArgs.regions]) _ (inRange_lt' hi)).1
  have slot : ∀ q, InRange (a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q := fun q hq ↦
    hj.inputs q ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  obtain ⟨Ss', hw⟩ := hw
  refine ⟨h.message, h.whole.1, h.whole.2, h.plan, fun q hq ↦ (hj.stack q hq).2, fun q hq ↦ (hj.dispatch q (.inl hq)).2, fun q hq ↦ ⟨(hj.dispatch q (.inl (.inr hq))).1, hj.heapRo q (.inl hq)⟩,
    fun q hq ↦ ⟨(hj.dispatch q (.inr hq)).1, hj.heapRo q (.inr hq), (hj.dispatch q (.inr hq)).2⟩, hj.same, h.dispatchOff, ?_, ?_, ⟨Ss', ?_⟩, hj.admissible, h.caller⟩
  · exact {
      cells := fun i hi q hq ↦ (hj.cells i hi q hq).2
      slot := fun q hq ↦ let ⟨h1, h2, h3, h4, h5⟩ := h.slotOff q hq; ⟨h1, h2, h3, h4, h5, fun hx ↦ (slot q hq).1 (.inr hx), (slot q hq).2⟩
      slotArgs := fun q hq ↦ ⟨(h.slotArgs q hq).1, (h.slotArgs q hq).2.1⟩
      window := h.vtWindow
      result := arg (reg m .rdi, 48) (by simp [TransformArgs.regions])
      source := by rw [h.src]; exact arg (a.src, 32) (by simp [TransformArgs.regions])
      inputs := fun ev' tb' hN q ⟨r, hr, hq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN h.ntt
        refine hj.inputs q ⟨r, ?_, hq⟩
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
          · exact List.mem_append_left _ (List.mem_append_right _ hr)
        · exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)))
      got := hj.got }
  · exact ⟨fun q hq hx ↦ (slot q hq).1 (.inl hx), fun q hq ↦ (h.slotArgs q hq).2.2, hj.inTask, h.inTask⟩
  · exact ⟨h.df, h.align, h.runtime, h.poolReady, hj.ready, fun q hq hx ↦ (hj.stack q hq).1 (.inl hx), fun i hi hx ↦ win i hi (.inl hx), hj.fits, h.tables, h.vtables, ev, tb, h.ntt, h.win, h.window, h.start, h.rate.1,
      h.rate.2.1, h.rate.2.2, .inl h.whole.1, by rw [h.whole.2, Nat.zero_mod], by rw [h.whole.1, h.whole.2, Nat.zero_add], h.src, h.source, h.sink, h.sinkNe, h.arg, h.sinkVt, h.sinkSlot, h.result, h.regions, h.scratch,
      h.panic, h.rodata, h.shared, fun q hq hx ↦ (hj.dispatch q (.inl (.inl hx))).1 hq, hw, hj.heap.1, hj.heap.2, fun i hi b hb hx ↦ win i hi (.inr ⟨b, hb, hx⟩), hj.fresh⟩

/-- **The sink ran in `with_message`.** -/
theorem SinkRan.of_message {a : WithMessageArgs} (h : WithMessagePost rt S σ T pool wp cell sc a j H m m') : ∃ σ' lines', SinkRan rt S σ σ' T pool wp cell sc lines' (fun _ ↦ False) a.enc j H m m' :=
  let ⟨σ', lines', bs, d, h1, h2, h3, h4⟩ := h
  ⟨σ', lines', bs, d, h1, h2, h3, h4⟩

/-- **The sink ran in `transform`**, which wrote its result, its window and the source's record. -/
theorem SinkRan.of_rows {a : TransformArgs} (h : TransformPost rt S σ T pool wp cell sc a j H m m') :
    ∃ σ' lines', SinkRan rt S σ σ' T pool wp cell sc lines' (fun q ↦ InRange (reg m .rdi) 48 q ∨ InRange a.w (8 * (a.windowRows * a.numNtts)) q ∨ InRange a.src 32 q) a j H m m' :=
  let ⟨σ', lines', _, _, _, bs, d, h1, h2, h3, h4, _⟩ := h
  ⟨σ', lines', bs, d, h1, h2, h3, h4⟩

end

end

#guard_axioms withMessagePre_of
#guard_axioms rowsPre_of
#guard_axioms SinkRan.of_message
#guard_axioms SinkRan.of_rows

end ProverAsm.Whir.Rec.Commit
