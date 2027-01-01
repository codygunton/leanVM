module

public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Contract.Commit.Room
public import ProverAsm.Commit.X64.Keep.SinkSteps
import ProverAsm.Heavy

/-!
# The encode of a row-major message (`AdditiveNttF64::encode_interleaved_with`): its two callees

The recursive prover encodes each folded polynomial from its words in row order, with a rate of at least one (`start = log_inv_rate`), `defer_deep = true`, and a sink. Each message has a row, so the plan has deep
layers, and the code takes one of two ways:

- `deep_start = start`: every layer is deep. The code calls `DeepPass::with_message` with no output buffer: `WithMessageSpecTo`. The codeword is not written.
- `start < deep_start`: the code calls `transform` with the source `Rows`: `TransformRowsSpecOnceTo`. The first gathered pass reads the message; the others, and the deep pass, read the window. So the code neither
  transposes nor replicates, and the deep pass hands over the rows.

`rowsAsLanes`: the message as the lanes of the commitment's specification. So both contracts state the rows by the functions of `TransformSpecOnce` (`blockRows`, `codewordAt`, `beforeDeepAt`), and the sink's premises are the same.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **A row-major message of `len` rows of `n` words, as a lane-major one**: lane block `i` is the column `n - 1 - i`, the order of `laneMsg`. -/
def rowsAsLanes (rows : List K) (n len : Nat) : List K :=
  List.ofFn (n := n * len) fun i => rows.getD ((i.val % len) * n + (n - 1 - i.val / len)) 0

/-- The arguments `a` have the message `rows`, in row order: `2^(N - start)` rows of all the lanes. -/
structure RowsMessage (a : TransformArgs) (rows : List K) : Prop where
  len : rows.length = 2 ^ (a.N - a.start) * a.numNtts
  msg : a.msg = rowsAsLanes rows a.numNtts (2 ^ (a.N - a.start))
  lanes : a.nLanes = a.numNtts
  pos : 0 < a.numNtts

section
variable [Kraken.Labels]

/-! ## `transform` with the source `Rows` -/

/-- **The source `Rows`** (tag 2) at `a.src`, of the message `rows` at `a.msgPtr`. Its last word is data memory. -/
structure RowsSource (a : TransformArgs) (rows : List K) (d : DataMem) : Prop where
  tag : UsizeAt d a.src 2
  ptr : UsizeAt d (off a.src 8) a.msgPtr.toNat
  len : UsizeAt d (off a.src 16) rows.length
  pad : Mapped d (off a.src 24) 8
  msg : KsAt d a.msgPtr rows

/-- **`transform`'s entry with the source `Src`**: the clauses of `TransformPre`, in its order, with `Src` in place of the lane-major source. -/
def TransformPreSrc (Src : TransformArgs → DataMem → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ j.Ready a.firstRow a.windowRows k blk m.dmem ∧
  (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ i < 8 * (a.windowRows * a.numNtts), ¬ J (off a.w i)) ∧
  (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) m.dmem) ∧
  TablesAt m S transformTables ∧ VtablesAt m.dmem transformVtables ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    reg m .rdx = a.win ∧ WindowAt m.dmem a.win a.w (a.windowRows * a.numNtts) a.numNtts a.firstRow ∧
    (reg m .rcx).toNat = a.start ∧ 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63 ∧
    (a.windowRows = 2 ^ a.N ∨ a.windowRows = 2 ^ (a.N - 1) ∧ RebuildsFromLanes T a.N a.numNtts a.start) ∧
    a.firstRow % a.windowRows = 0 ∧
    a.firstRow + a.windowRows ≤ 2 ^ a.N ∧
    reg m .r8 = a.src ∧ Src a m.dmem ∧
    reg m .r9 = a.sink.data ∧ a.sink.data ≠ 0 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧
    stackArg m 1 = a.sink.vtable.toNat ∧
    VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry ∧
    Mapped m.dmem (reg m .rdi) 48 ∧
    RegionsRo σ m S (a.regions (reg m .rdi) (reg m .rsi) ev tb) (tableRegions transformTables) ∧
    ScratchPre T sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables) ∧
    PanicFree S (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions transformTables ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    SharedApart σ S pool wp T cell sc (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables) m
      (tableRegions transformTables) ∧
    (∀ p, DispatchReads pool wp T cell m.dmem p → ¬ J p) ∧
    SinkAdmissible exe rt Ss a.sink j a.firstRow k blk σ T sc cell (a.blockEff j k) j.Same
      (j.Ready a.firstRow a.windowRows k blk) j.Inv J H (a.claimReady j k)
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
      (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T)
      (a.windowRows / 2 ^ k) ∧
    HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    ∀ p, RtMem σ T sc.lines m.dmem p → j.Fresh p

/-- The lane-major source (tag 3). -/
def LanesSource (a : TransformArgs) (d : DataMem) : Prop :=
  UsizeAt d a.src 3 ∧ UsizeAt d (off a.src 8) a.msgPtr.toNat ∧ UsizeAt d (off a.src 16) a.msg.length ∧ UsizeAt d (off a.src 24) a.nLanes ∧ KsAt d a.msgPtr a.msg ∧
    a.msg.length = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧ a.nLanes ≤ a.numNtts

/-- **The premise of `transform` for the source `Rows`**: `TransformPreOnceTo` with that source, over the whole domain, and a plan with a gathered pass and a deep pass (`plan`). -/
def TransformRowsPreOnceTo (StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (rows : List K) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  RowsMessage a rows ∧ a.windowRows = 2 ^ a.N ∧ a.firstRow = 0 ∧
    (a.start < planDeepStart T a.N a.numNtts a.start ∧ planDeepStart T a.N a.numNtts a.start < a.N) ∧
    (∀ q, scratchRet m S q → ¬ Bad q ∧ ¬ j.Fresh q) ∧
    (∀ q, JobByte J H m.dmem q → ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) ∧
    (∀ q, HeapAt H m.dmem q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q) ∧
    (∀ q, j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ dispatchRo T q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) ∧
    (∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q → ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q) ∧
    DispatchOff S σ T pool wp sc m ∧ JobOff S σ T pool wp cell sc a j J H m ∧ InTaskOff (sc.tbs 0 + addrOf inTaskDtpoffLabel) a j J H m ∧
    (∃ Ss', TransformPreSrc (fun a d => RowsSource a rows d) exe rt S Ss' σ T pool wp cell sc a j J H m) ∧
    SinkAdmissibleOnceTo StpS Bad (dispatchRo T) exe rt Ss T a j J H ∧
    CallerMem S σ T pool wp cell sc a (sc.tbs 0 + addrOf inTaskDtpoffLabel) m

end

/-- **`transform`'s contract for the source `Rows`**, with the stops `Stp`, for a sink with the stops `StpS`. Its end is that of the lane-major source, and the defer flag is set: each block is handed to the sink once, and the
window holds the rows before the deep layers. -/
def TransformRowsSpecOnceTo [Host] (Stp StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off' : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a (rows : List K) (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off' → ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS rt Ss a.sink j J H → j.Steps → j.Composes J H →
    (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    ProverAsm.Contract.Commit.Room.SpecVia Stp (Kraken.label! transformLabel) (TransformRowsPreOnceTo StpS Bad Host.exe rt S Ss σ T pool wp cell sc a rows j J H) fun m m' =>
      TransformPost rt S σ T pool wp cell sc a j H m m' ∧ BytesAt m'.dmem (off (reg m .rdi) 40) [1] ∧ HoleKept m m'

/-! ## `DeepPass::with_message` with no output buffer -/

/-- `DeepPass::with_message`. -/
def withMessageLabel : Label := "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2_8DeepPass12with_message"

/-- **The call**: the domain `2^N` rows of `numNtts` words, the first layer `start`, the record of the pass at `self`, the message `rows` at `msgPtr`, the sink. -/
structure WithMessageArgs where
  N : Nat
  numNtts : Nat
  start : Nat
  self : BitVec 64
  msgPtr : BitVec 64
  rows : List K
  sink : Sink

namespace WithMessageArgs
variable (a : WithMessageArgs)

/-- **The same encode as `transform`'s**, over the whole domain. The window, its words and the source's record are not in this call, so their addresses are 0 and no clause names them. -/
def enc : TransformArgs where
  N := a.N
  win := 0
  w := 0
  numNtts := a.numNtts
  firstRow := 0
  windowRows := 2 ^ a.N
  start := a.start
  src := 0
  msgPtr := a.msgPtr
  msg := rowsAsLanes a.rows a.numNtts (2 ^ (a.N - a.start))
  nLanes := a.numNtts
  sink := a.sink

/-- The regions of the arguments: the record, the message and the table. -/
def regions (ntt ev tb : BitVec 64) : List (BitVec 64 × Nat) := [(a.self, 80), (a.msgPtr, 8 * a.rows.length)] ++ nttRegions ntt ev tb a.N

/-- The record of the pass: the plan, whose first deep layer is `start`, the geometry of a task of `2^k` rows, and the sink. -/
def SelfAt (k : Nat) (d : DataMem) : Prop :=
  ∀ w ∈ [(0, a.N), (8, a.numNtts), (16, a.start), (24, a.start), (40, k), (48, a.numNtts * 2 ^ k), (56, a.N - k), (64, a.sink.data.toNat), (72, a.sink.vtable.toNat)], UsizeAt d (off a.self w.1) w.2

end WithMessageArgs

/-- The read-only data that the call reads: the `tls_index`es of `IN_TASK` and `SCRATCH`, and the `call` slots of the job's vtable and of the sink's. -/
def withMessageRo [Kraken.Labels] (a : WithMessageArgs) : List (BitVec 64 × Nat) :=
  [(addrOf inTaskTlsIndexLabel, 16), (addrOf scratchTlsIndexLabel, 16), (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall, 8), (a.sink.vtable + BitVec.ofNat 64 vtableCall, 8)]

/-- **The entry of `with_message`**, `S` its bytes of stack.

- `df` to `poolReady`: the calling rule, the runtime, the pool.
- `self` to `rate`: the registers, the record (the word at 32, which the code does not read, is data memory), the message, and no output buffer (`RDX = 0`). `plan`: every layer of the encode is deep.
- `tables` to `cxa`: the constants with their bytes and alignment, the vtables, the `tls_index`es, the linked offset of `SCRATCH`, `__cxa_thread_atexit_impl`.
- `regions` to `shared`: what the call reads is off all that the call, the pool's threads and the runtime write.
- `inTask` and the three after it: the dispatcher's `IN_TASK` byte is 0, is data memory, and is off all of that and off the job.
- `ready` to `admissible`: the sink can take each block once, its bytes and its heap are off all that the code uses, and its code is realized for the stacks off `Bad`. -/
structure WithMessagePre [Kraken.Labels] (StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : WithMessageArgs) (ev tb : BitVec 64) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  runtime : RtPre rt S σ m
  poolReady : PoolReady σ T pool wp cell sc m.dmem
  self : reg m .rdi = a.self
  record : a.SelfAt (a.enc.blockLog T) m.dmem
  recordPad : Mapped m.dmem (off a.self 32) 8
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
  inTaskJob : ¬ JobByte J H m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧ ¬ j.Fresh (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  ready : j.Ready 0 (2 ^ a.N) (a.enc.blockLog T) (blockRows a.N a.start a.numNtts (a.enc.blockLog T) a.enc.lane) m.dmem
  fits : ∀ i < 2 ^ a.N / 2 ^ a.enc.blockLog T, j.Fits (a.enc.blockLog T) (i * 2 ^ a.enc.blockLog T) (2 ^ a.enc.blockLog T * a.numNtts) m.dmem
  stack : ∀ q, scratchRet m S q → ¬ JobByte J H m.dmem q ∧ ¬ Bad q ∧ ¬ j.Fresh q
  job : ∀ q, JobByte J H m.dmem q ∨ j.Fresh q → ¬ DispatchReads pool wp T cell m.dmem q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)
  heapRo : ∀ q, HeapAt H m.dmem q ∨ j.Fresh q → ¬ dispatchRo T q
  inputs : ∀ q, InRegions (a.regions (reg m .rsi) ev tb ++ tableRegions runLayersTables ++ withMessageRo a) q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  cells : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ JobByte J H m.dmem q ∧ ¬ j.Fresh q
  got : ∀ l ∈ runtimeSyms, ∀ q, InRange (gotAddr l) 8 q → ¬ j.Fresh q
  jobGot : ∀ q, J q → GotApart q 1 ∧ ¬ σ.own q ∧ ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q
  fresh : ∀ q, RtMem σ T sc.lines m.dmem q → j.Fresh q
  same : ∀ d d', j.Same d d' → ∀ q, ¬ J q → ¬ j.Fresh q → ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q
  trans : ∀ d d' d'', j.Same d d' → j.Same d' d'' → j.Same d d''
  heap : HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m
  admissible : SinkAdmissibleOnceTo StpS Bad (dispatchRo T) exe rt Ss T a.enc j J H

/-- **The return of `with_message`**: the sink was called once on each block of `2^k` finished rows of the codeword (`k` the plan's), in some order `bs`. Memory has those calls' effects up to `Same`; else only what code that
dispatches may write has changed, so neither the message nor the record. The pool is ready for the next dispatch. -/
def WithMessagePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : WithMessageArgs) (j : SinkJob) (H : DataMem → List (BitVec 64 × Nat))
    (m m' : MachineData) : Prop :=
  ∃ σ' lines' bs d, Blocks 0 (2 ^ a.N) (a.enc.blockLog T) bs ∧ j.Same d (sinkRun j.eff a.N a.start a.numNtts (a.enc.blockLog T) a.enc.lane bs m.dmem) ∧
    DispatchPostAt rt S σ σ' pool wp cell T sc (fun _ => False) d lines' m m' ∧ JobHeap σ' T sc.tbs sc.off lines' H m'.dmem

/-- **The contract of `DeepPass::with_message` with no output buffer**, with the stops `Stp`, for a sink with the stops `StpS`. To be proved with `Stp` the refused `posix_memalign` of the scratches' growth (`growCalls`) and the
sink's own stops. -/
def WithMessageSpecTo [Host] (Stp StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (rt : Runtime) (S Ss : Nat) (cell tb0 : BitVec 64) (off' : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a ev tb (j : SinkJob) J H, sc.tbs 0 = tb0 → sc.off = off' → ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS rt Ss a.sink j J H → j.Steps → j.Composes J H →
    ProverAsm.Contract.Commit.Room.SpecVia Stp (Kraken.label! withMessageLabel) (WithMessagePre StpS Bad Host.exe rt S Ss σ T pool wp cell sc a ev tb j J H) fun m m' =>
      WithMessagePost rt S σ T pool wp cell sc a j H m m' ∧ HoleKept m m'

end

public section

/-- **Lane `t` of the message is its column `t`.** -/
theorem rowsAsLanes_lane {rows : List K} {n len : Nat} {t r : Nat} (ht : t < n) (hr : r < len) : (laneMsg (rowsAsLanes rows n len) n n len t).getD r 0 = rows.getD (r * n + t) 0 := by
  have hl : 0 < len := by omega
  have hlt : (n - 1 - t) * len + r < n * len := by
    have h : (n - 1 - t + 1) * len ≤ n * len := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h
    omega
  have e2 : ((n - 1 - t) * len + r) / len = n - 1 - t := by rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hr, Nat.add_zero]
  have e3 : n - 1 - (n - 1 - t) = t := by omega
  simp [laneMsg, rowsAsLanes, hr, hlt, Nat.mod_eq_of_lt hr, e2, e3]

/-- The lane-major source gives back `transform`'s own precondition. -/
theorem transformPre_iff [Kraken.Labels] {exe : Executable} {rt : Runtime} {S Ss : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData} : TransformPreSrc LanesSource exe rt S Ss σ T pool wp cell sc a j J H m ↔ TransformPre exe rt S Ss σ T pool wp cell sc a j J H m := by
  unfold TransformPreSrc TransformPre LanesSource
  simp only [and_assoc]

end

#guard_axioms rowsAsLanes_lane
#guard_axioms transformPre_iff

end ProverAsm.Contract.Commit
