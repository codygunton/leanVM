module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.SegRun.ErrIs
public import Bridge.ProverAsm.Statement.Tables
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.SegMachine
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0.Names

/-!
# `segments::run`'s contract (x86-64), as `execute_once` calls it

`cpu::segments::run(plan, m, run, steps)` (`segments.rs:192`) runs the serial run from `run`'s
registers to the end, dispatching each marked loop that qualifies as parallel segments
(`segments::dispatch`). `execute_once` (`execute.rs:860`) calls it in place of `walk::<Mem>` with
`Stop::Never` when it runs with segments, without a profile and without print hints. Its arguments
are `walk::<Mem>`'s but the stop: RDI the result (`Result<bool, ExecError>`, `walkResBytes`: `-1`
then the `bool` for `Ok`), RSI the plan, RDX the `Mem`, RCX the `Run`, R8 the Keccak steps'
`Vec<Lanes>`.

Its model is the segment executor's `Loops` (`ProverAsm.Model.Segments.Model`) over `walk::<Mem>`'s
interpreter (`execDriver`) and the segments' machine (`segMachine`), on `threads` threads
(`parallel::num_threads()`): `ok (some y)` ran to the end in `y` (`Ok(true)`), `ok none` a segment's
check failed (`Ok(false)`, the caller reruns serially), `error e` the serial run's error from a part
it ran serially. The Keccak steps are the model's (`WalkState`'s third part); on `Ok(true)` the rows
the run leaves are `rows`, those of the run with segments after `finish` (`LoopsRows`: each serial
piece's, each merged dispatch's segments' made serial, with their counts), whose emits the objects
append and which `loopsRows_eq` shows are the serial run's. On `Ok(false)` the caller drops them and
reruns serially.

The precondition is `walk::<Mem>`'s (`WalkMemPre`) without the stop, with `segRunFrame` bytes of
stack for the function and its callees, `NoPrint` (no print hint: `execute_once` takes this path
only then), and the pool ready for a dispatch with `threads` threads, the caller not a pool task
(`DispatchEnv.Ok`, which `cpu::prove`'s environment `ProveEnv` instantiates), and every stream a pc
marks long enough for a loop (`may_be_loop`: the code's unchecked `n - 1 - FIRST` and `n - 3`; the
caller has it from `planNew`'s `mark`). The postcondition is `walk::<Mem>`'s (`WalkMemPost`) with
`Loops` in place of the model's `walk`, the pool's memory among the writes, the environment kept
and the hole left alone (`HoleKept`); on an error, `ErrIs` pins the error's `pc` and fault.

The precondition states each read-only object the function reads itself (the rodata closure's
direct reads, `rodata-contracts.json`): its constant pools (`runRoData`), and the segment worker's
job vtable, hashbrown's empty `RawTable`, the constants `Prediction::args`, `Prediction::own` and
the worker read, and the jump tables of the worker's `walk::<Segment>` (`SegRunRoAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes ErrAt ErrIs)

@[expose] public section

/-- `segments::run`'s label. -/
def segRunLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run"

/-- The stack `segments::run` needs below the caller's `S`: its own frame (six pushes and `2392`
bytes, the return address) and `walk::<Mem>`'s. The proof of `SegmentsRunSpec` may raise it (a
statement change, told to its callers). -/
abbrev segRunFrame : Nat := 2448 + walkFrame

/-- **The pool's environment for a dispatch** (instantiated by `cpu::prove`'s `ProveEnv`): `Ok σ m T`,
the pool is ready for a dispatch on `T` threads in `m` (`TopologyAt T`, `PoolPre`, `PoolLive`), the
calling thread is not a pool task (`IN_TASK` `0`) and no thread panics; `writes m` the bytes a
dispatch writes (the pool's memory, its statics); `reads m` the bytes `Ok` reads, `needs m b` a live
block `Ok` needs kept (one holding bytes it reads, a worker's scratch line), `fresh_ok b` what `Ok`
asks of a block that becomes live (apart from the read-only data it reads). `keep`: memory that
keeps the mapped bytes mapped and the bytes `Ok` reads, the blocks it needs live, new blocks
`fresh_ok`, the runtime owning none of what it reads that it did not own or was unmapped, the hole
left alone, keeps `Ok`; `reads_frame`, `writes_frame`: what `Ok` reads and what a dispatch writes are fixed by
those bytes. -/
structure DispatchEnv [Kraken.Labels] where
  Ok : RtState → MachineData → Nat → Prop
  writes : MachineData → BitVec 64 → Prop
  reads : MachineData → BitVec 64 → Prop
  needs : MachineData → BitVec 64 × Nat → Prop
  fresh_ok : BitVec 64 × Nat → Prop
  one_le : ∀ σ m T, Ok σ m T → 1 ≤ T
  keep : ∀ σ σ' m m' T, Ok σ m T → Kept m.dmem m'.dmem →
    (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    (∀ b ∈ σ.live, needs m b → b ∈ σ'.live) →
    (∀ b ∈ σ'.live, b ∉ σ.live → fresh_ok b) →
    (∀ q, reads m q → σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) →
    HoleKept m m' → Ok σ' m' T
  reads_frame : ∀ m m', (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    ∀ q, reads m' q ↔ reads m q
  /-- What a dispatch writes is fixed by the bytes `Ok` reads. -/
  writes_frame : ∀ m m', (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) →
    ∀ q, writes m' q → writes m q
  /-- A block the allocator hands out (each byte the runtime's or not data memory), not empty and
  not wrapping, is `fresh_ok`. -/
  fresh_ok_of : ∀ σ m T b, Ok σ m T → 0 < b.2 → NoWrap b.1 b.2 →
    (∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
    fresh_ok b
  /-- What `Ok` needs is fixed by the bytes it reads. -/
  needs_frame : ∀ m m' b, (∀ q, reads m q → m'.dmem.get? q = m.dmem.get? q) → needs m' b → needs m b
  /-- A block whose bytes the runtime owns or are not data memory, not empty, is not needed (the
  live blocks apart, `LiveApart`, as the runtime keeps them). -/
  not_needs : ∀ σ m T b, Ok σ m T → LiveApart σ m.dmem → 0 < b.2 →
    (∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) →
    ¬ needs m b
  /-- What `Ok` reads is data memory and never the runtime's. -/
  reads_own : ∀ σ m T q, Ok σ m T → reads m q → ¬ σ.own q ∧ (m.dmem.get? q).isSome
  /-- `parallel::num_threads()`, which `segments::run` reads inline: `TOPOLOGY` holds `T`, its
  bytes among what `Ok` reads. -/
  topo : ∀ σ m T, Ok σ m T → TopologyAt T m.dmem
  topoReads : ∀ σ m T, Ok σ m T → ∀ i < topoBytes, reads m (addrOf topologyLabel + BitVec.ofNat 64 i)

/-- `segments::run`'s constant pools (`.rodata.cst16`): the GF(2^64) reduction table, the
`Stop::At` template, a mask; each 16 bytes, 16-aligned (`tableAlign`). -/
def runRoData : List (Label × List UInt8) :=
  [(".LCPI485_0", [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]),
    (".LCPI485_1", [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (".LCPI485_2", [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255])]

/-- **The segment worker's job vtable** (`SegRun.segWorkerVt`, `.size …, 48` in the pinned
assembly, line 449305), the `dyn Fn(usize, usize)` vtable of `map_collect`'s closure in `dispatch`,
in `d`: no drop (`0`), size `8`, align `8`, then `call_once` the shim `ExecuteRunShim` (at `24`),
`call_mut` and `call` the closure `ExecuteRunClosure0` (at `32` and at `vtableCall`, the word the
pool's `drain` calls). -/
def SegWorkerVtAt [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d (addrOf SegRun.segWorkerVt) 8 0 ∧ WordAt d (addrOf SegRun.segWorkerVt + 8#64) 8 8 ∧
    WordAt d (addrOf SegRun.segWorkerVt + 16#64) 8 8 ∧
    WordAt d (addrOf SegRun.segWorkerVt + 24#64) 8 (addrOf ExecuteRunShim.entryLabel).toNat ∧
    WordAt d (addrOf SegRun.segWorkerVt + 32#64) 8 (addrOf ExecuteRunClosure0.entryLabel).toNat ∧
    WordAt d (addrOf SegRun.segWorkerVt + BitVec.ofNat 64 vtableCall) 8
      (addrOf ExecuteRunClosure0.entryLabel).toNat

/-- **hashbrown's empty `RawTable`** (`RawTable::NEW`, `SegRun.Args.emptyTableLabel`, 32 bytes) in `d`:
the static empty group's address (`SegRun.Args.emptyGroupLabel`), then three zero words (mask, growth,
items). `merge` loads it (`mem::take` of a segment's links); `Prediction::args` and the worker
start their tables from it. -/
def EmptyRawTableAt [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d (addrOf SegRun.Args.emptyTableLabel) 8 (addrOf SegRun.Args.emptyGroupLabel).toNat ∧
    ∀ i < 3, WordAt d (addrOf SegRun.Args.emptyTableLabel + BitVec.ofNat 64 (8 * (i + 1))) 8 0

/-- **`finish`'s read-only objects** in `d`: the `call` words of the jobs' vtables of the fixups'
pass (`fixVt`, its trampoline `finishFixupsTrampoline`) and of the counts' pass (`cntVt`,
`finishCountsTrampoline`), which the pool's `drain` calls, each vtable not wrapping; the fixups'
jump table (`fixupsJT`, six entries, `JTEntryAt`), not wrapping. -/
def FinishRoAt [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! finishFixupsTrampoline).toBitVec.toNat ∧
    NoWrap (Kraken.label! fixVt).toBitVec (vtableCall + 8) ∧
    WordAt d ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! finishCountsTrampoline).toBitVec.toNat ∧
    NoWrap (Kraken.label! cntVt).toBitVec (vtableCall + 8) ∧
    (∀ i < 6, JTEntryAt d i) ∧ NoWrap (addrOf fixupsJT) 24

/-- **`RowSet::append`'s read-only objects, which `finish` calls it on**, in `d`: the `call` word of
each of its six dispatches' vtables (`appendVts`) holding its table's trampoline
(`RowKind.trampoline`), each vtable not wrapping; `IN_TASK`'s TLS descriptor (`inTaskTlsld`, 16
bytes, which `XOR`'s publication hands `__tls_get_addr`) not wrapping, its offset word `0`. -/
def AppendRoAt [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ v ∈ appendVts, WordAt d ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall) 8
      (Kraken.label! v.2.trampoline).toBitVec.toNat ∧
    NoWrap (Kraken.label! v.1).toBitVec (vtableCall + 8)) ∧
    NoWrap (addrOf inTaskTlsld) 16 ∧ WordAt d (addrOf inTaskTlsld + 8#64) 8 0

/-- **`segments::run`'s own read-only objects besides its pools** in `d`: the segment worker's job
vtable (`SegWorkerVtAt`), hashbrown's empty `RawTable` (`EmptyRawTableAt`), the 16-aligned
constants of `Prediction::args` and the worker (`SegRun.Args.argsConsts`: the static empty group, the
lookups, `.LCPI502_2`, the seeds' pool), `Prediction::own`'s `LOW` (`SegRun.ownLowLabel`),
`finish`'s (`FinishRoAt`), `RowSet::append`'s at `finish`'s call (`AppendRoAt`) and the jump tables
of the segment worker's `walk::<Segment>` (`SegRun.SegJtAt`, for `SegRun.WorkerPre.jt`). -/
def SegRunRoAt [Kraken.Labels] (d : DataMem) : Prop :=
  SegWorkerVtAt d ∧ EmptyRawTableAt d ∧
    (∀ q ∈ SegRun.Args.argsConsts, BytesAt d (addrOf q.1) q.2 ∧ (addrOf q.1).toNat % 16 = 0) ∧
    BytesAt d (addrOf SegRun.ownLowLabel) [0, 0, 1, 0] ∧ FinishRoAt d ∧ AppendRoAt d ∧
    SegRun.SegJtAt d

/-- The regions of `AppendRoAt`'s objects: each vtable's `call` word, the TLS descriptor. -/
def appendRoRegions [Kraken.Labels] : List Region :=
  appendVts.map (fun v ↦ ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8)) ++
    [(addrOf inTaskTlsld, 16)]

/-- The regions of `SegRunRoAt`'s objects (of `finish`'s and `RowSet::append`'s vtables, the `call`
word). -/
def segRunRoRegions [Kraken.Labels] : List Region :=
  [(addrOf SegRun.segWorkerVt, vtableCall + 8), (addrOf SegRun.Args.emptyTableLabel, 32),
    (addrOf SegRun.ownLowLabel, 4),
    ((Kraken.label! fixVt).toBitVec + BitVec.ofNat 64 vtableCall, 8),
    ((Kraken.label! cntVt).toBitVec + BitVec.ofNat 64 vtableCall, 8), (addrOf fixupsJT, 24),
    (addrOf (SegRun.segJtLabel 0), 4 * (SegRun.segJtTargets 0).length),
    (addrOf (SegRun.segJtLabel 1), 4 * (SegRun.segJtTargets 1).length)] ++
    (appendRoRegions ++ SegRun.Args.argsConsts.map fun q ↦ (addrOf q.1, 16))

theorem mem_appendRoRegions_vt [Kraken.Labels] {v : Label × RowKind} (hv : v ∈ appendVts) :
    ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ appendRoRegions := by
  unfold appendRoRegions
  exact List.mem_append_left _
    (List.mem_map_of_mem (f := fun v : Label × RowKind ↦
      ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8)) hv)

theorem mem_appendRoRegions_tls [Kraken.Labels] : (addrOf inTaskTlsld, 16) ∈ appendRoRegions := by
  unfold appendRoRegions
  exact List.mem_append_right _ List.mem_cons_self

theorem segRunRoRegions_of_append [Kraken.Labels] {r : Region} (hr : r ∈ appendRoRegions) :
    r ∈ segRunRoRegions := by
  unfold segRunRoRegions
  exact List.mem_append_right _ (List.mem_append_left _ hr)

/-- `walk::<Segment>`'s jump tables are among `segments::run`'s read-only objects. -/
theorem segRunRoRegions_of_segJt [Kraken.Labels] {r : Region} (hr : r ∈ SegRun.segJtRegions) :
    r ∈ segRunRoRegions := by
  unfold SegRun.segJtRegions at hr
  unfold segRunRoRegions
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    · cases hr

/-- The regions of `SegRunImage`'s data, and the segment workers' pools
(`SegWalk.segPoolRegions`, read-only data their kit's `walkConsts` holds), which `SegRunPre.wOk`
keeps off what the run writes. -/
def segRunImageRegions [Kraken.Labels] : List Region :=
  roData ++ constRegs ++ errConstRegions ++ ProverAsm.Statement.tableRegions runRoData ++
    (segRunRoRegions ++ SegWalk.segPoolRegions)

/-- **The read-only regions `rs` at `segments::run`'s call**, as `SegRunPre.segRo` places its own:
each data memory, not wrapping, apart from the GOT slots, off the stack, none of its bytes the
runtime's, written by the run (`WalkW`) or a dispatch (`E.writes`), read by the pool's environment
(`E.reads`), `TABLE`'s or in a live block. -/
def RoPlaced [Host] (E : DispatchEnv) (S : Nat) (σ : RtState) (bl : List Region)
    (tb : Option GPowHdr) (m : MachineData) (rs : List Region) : Prop :=
  ∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m (S + segRunFrame) (r.1 + BitVec.ofNat 64 i) ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ WalkW m bl (r.1 + BitVec.ofNat 64 i) ∧
      ¬ TableMem tb (r.1 + BitVec.ofNat 64 i) ∧ ¬ E.writes m (r.1 + BitVec.ofNat 64 i) ∧
      ¬ E.reads m (r.1 + BitVec.ofNat 64 i) ∧
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i)

/-- A byte of such regions. -/
theorem RoPlaced.byte [Host] {E : DispatchEnv} {S : Nat} {σ : RtState} {bl : List Region}
    {tb : Option GPowHdr} {m : MachineData} {rs : List Region} (h : RoPlaced E S σ bl tb m rs)
    {q : BitVec 64} (hq : InRegions rs q) :
    (m.dmem.get? q).isSome ∧ ¬ scratchRet m (S + segRunFrame) q ∧ ¬ σ.own q ∧ ¬ WalkW m bl q ∧
      ¬ TableMem tb q ∧ ¬ E.writes m q ∧ ¬ E.reads m q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hm, -, -, hx⟩ := h r hr
  have hi : (q - r.1).toNat < r.2 := hin
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact ⟨hm _ hi, hx _ hi⟩

/-- **`segments::run`'s precondition**, the runtime at `σ` with `S` bytes of stack for its callees
below `segRunFrame`: `walk::<Mem>`'s (`WalkMemPre`) field for field but the stop's two (R9, which `run`
builds itself), its stack `segRunFrame`; no print hint; every marked stream longer than
`FIRST + 2 MIN_ITERATIONS` (`mayBeLoop`); its constant pools (`runRoData`) and its other read-only
objects (`SegRunRoAt`); no live block on its stack (`StackOffLive`); the pool ready on `threads` threads (`E.Ok`), none of
what it reads written by the run, off the stack. -/
structure SegRunPre [Host] (K : MemWalkKit) (E : DispatchEnv) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (tb : Option GPowHdr)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + segRunFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  shared : ∃ ph, K.Shared m.dmem (reg m .rsi) plan prog ph ∧
    WordAt m.dmem (reg m .rdx + 728#64) 8 ph.program.toNat
  planWF : PlanWF plan
  ins : InsMatch plan prog
  readsOk : ∀ p, K.reads p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧
    ¬ scratchRet m (S + segRunFrame) p ∧ ¬ TableMem tb p
  /-- The shared reads none of a GOT slot's bytes, which the segment workers' precondition asks
  (`SegRun.WorkerPre.readsOk`, for `SegWalkPre.readsOk`). Producer: `SegRunCaller.readsGot`. -/
  readsGot : ∀ p, K.reads p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i
  counts : CountsOk x.1 x.2.1
  /-- The cells' access counts and the pcs' execution counts are the steps `es`' (`esCnt`,
  `esBc`), as `walk::<Mem>`'s precondition takes them (`WalkMemPre.cnts`). -/
  cnts : x.1.cnt = ProverAsm.Model.Trace.esCnt es ∧
    x.2.1.bytecodeCount = ProverAsm.Model.Trace.esBc es
  empty : EmptyGroupOk σ m.dmem (reg m .rdx) ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes),
    (reg m .rcx, runBytes), (reg m .r8, 24), (rspOf m - BitVec.ofNat 64 (S + segRunFrame),
      S + segRunFrame + 8)] ++ bl) ∧ ∀ ctrl : BitVec 64, WordAt m.dmem (reg m .rdx + 696#64) 8 ctrl.toNat →
    WordAt m.dmem (reg m .rdx + 704#64) 8 0 → OffTable tb [(ctrl, 16)]
  /-- The links' static empty group is in no live block, the caller's and the function's others included
  (`empty` has the objects' `bl` only): `mem::take` leaves the workers' `Mem`s pointing at it while blocks
  are freed and handed out. Producer: `emptyGroupOk_of_statics`. -/
  emptyLive : EmptyGroupOk σ m.dmem (reg m .rdx) σ.live
  objs : ObjsAt K m.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) x es bl
  live : BlocksLive σ m.dmem bl
  disj : Disjoint ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl)
  res : Mapped m.dmem (reg m .rdi) walkResBytes
  jt : ∀ k, Placed ExecuteMem.code k → JtAt m.dmem k
  wconsts : WalkConsts m.dmem
  roTable : OffTable tb roData
  constsTable : OffTable tb constRegs
  ro : ∀ r ∈ roData, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)
  objsMapped : Mapped m.dmem (reg m .rdx) memBytes ∧ Mapped m.dmem (reg m .rcx) runBytes ∧
    Mapped m.dmem (reg m .r8) 24
  countsLen : WordAt m.dmem (reg m .rcx + 40#64) 8 plan.prog.size
  /-- The run has the plan's streams, so that the plan's marks and hints' stream numbers
  (`PlanWF.streams`) are in range. -/
  streamsLen : plan.streams.size ≤ x.2.1.streams.size
  /-- `fp` below `MAX_CELLS`: with `K.shared_size`, `walk::<Mem>`'s `g_grow(max(pc + 2, fp))` is below `MAX_INDEX`. -/
  fpLt : x.2.1.fp < ProverAsm.Model.Execute.maxCells
  pos : ∀ b ∈ bl, 0 < b.2
  consts : HintsConsts σ m (S + segRunFrame) ∧ VtableAt m.dmem ∧ VtableOffStack σ m (S + segRunFrame) ∧
    ConstsOffTable
  table : DlogTableAt σ m.dmem tb ∧ TableOffStack m (S + segRunFrame) ∧
    TableBlocksOffStack tb m (S + segRunFrame)
  /-- What the run writes (`WalkW`): none of the runtime's, off the stack, none of the shared
  reads, of a live block not its own, of `TABLE`'s memory, of the walk's read-only data
  (`roData`), the lookups, `FROBENIUS`, the vtable's word, or the segment workers' pools
  (`SegWalk.segPoolRegions`, which their kit's read-only data `walkConsts` holds; the `Run`'s
  bytes off them for `Layout.runOff`). Producer: `SegRunCaller.wOk` and, for the pools,
  `SegRunPlaced.pools` (`ExecOnceStatics`' placement of `segRunImageRegions`). -/
  wOk : ∀ p, WalkW m bl p → ¬ σ.own p ∧ ¬ scratchRet m (S + segRunFrame) p ∧ ¬ K.reads p ∧
    (∀ b ∈ σ.live, b ∉ bl → ¬ InRange b.1 b.2 p) ∧ ¬ TableMem tb p ∧
    (∀ r ∈ roData, ¬ InRange r.1 r.2 p) ∧ (∀ l ∈ lookupLabels, ¬ InRange (addrOf l) 16 p) ∧
    ¬ InRange (addrOf Field.Inv.frobLabel) 6144 p ∧ ¬ InRange (addrOf vtableLabel + 32#64) 8 p ∧
    ∀ r ∈ SegWalk.segPoolRegions, ¬ InRange r.1 r.2 p
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW m bl (gotAddr l + BitVec.ofNat 64 i)
  errConsts : ErrConstsAt σ m (S + segRunFrame) ∧ OffTable tb errConstRegions ∧
    ∀ p, InRegions errConstRegions p → ¬ WalkW m bl p ∧ ¬ K.reads p
  /-- The shared reads are none of the read-only data (`segRunImageRegions`): what
  `SegRun.WorkerPre.jt` and `roApart` ask of the workers' data. Producer: `SegRunPlaced.roReads`. -/
  roReads : ∀ p, InRegions segRunImageRegions p → ¬ K.reads p
  noPrint : plan.NoPrint
  marks : ∀ pc l st, plan.lists pc = some l → l.mark = some st →
    ProverAsm.Model.Segments.mayBeLoop (ProverAsm.Model.Segments.streamLen x st) = true
  pool : E.Ok σ m threads
  poolReads : ∀ p, E.reads m p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + segRunFrame) p
  poolNeeds : ∀ b ∈ bl, ¬ E.needs m b
  stackLive : StackOffLive σ (rspOf m - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8)
  /-- The plan's first word (its header's bytes `0` to `7`, beside the shared reads' `8` to `80`):
  data memory, neither the runtime's nor the objects' blocks', off the call's stack. Producer:
  `segments::run`'s caller (`execute_once`, through `SegRunCaller.planHead`). -/
  planHead : ∀ p, InRange (reg m .rsi) 8 p → ¬ σ.own p ∧ ¬ InRegions bl p ∧ (m.dmem.get? p).isSome ∧
    ¬ scratchRet m (S + segRunFrame) p
  runRo : ProverAsm.Statement.TablesAt m (S + segRunFrame) runRoData ∧
    NotOwned σ (ProverAsm.Statement.tableRegions runRoData) ∧
    ∀ p, InRegions (ProverAsm.Statement.tableRegions runRoData) p → ¬ WalkW m bl p ∧
      ¬ TableMem tb p ∧ ¬ E.writes m p
  /-- Its other read-only objects (`SegRunRoAt`): each region (`segRunRoRegions`) data memory,
  not wrapping, apart from the GOT slots, off the stack, none of its bytes the runtime's, written by
  the run (`WalkW`) or a dispatch (`E.writes`), read by the pool's environment (`E.reads`),
  `TABLE`'s or in a live block; the static empty group apart from the seeds' pool
  (`Prediction::args`' `groupPool`). -/
  segRo : SegRunRoAt m.dmem ∧
    (∀ r ∈ segRunRoRegions, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m (S + segRunFrame) (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ WalkW m bl (r.1 + BitVec.ofNat 64 i) ∧
        ¬ TableMem tb (r.1 + BitVec.ofNat 64 i) ∧ ¬ E.writes m (r.1 + BitVec.ofNat 64 i) ∧
        ¬ E.reads m (r.1 + BitVec.ofNat 64 i) ∧
        ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i)) ∧
    Apart (addrOf SegRun.Args.emptyGroupLabel) 16 (addrOf SegRun.Args.seedsPoolLabel) 16
  /-- The segment workers' constant pools: their bytes and where they lie, for
  `SegRun.WorkerPre.pools` and `segConsts`. Producer: `SegRunImage.segPools`, `SegRunPlaced.pools`. -/
  segPools : SegWalk.SegPoolsAt m.dmem ∧ RoPlaced E S σ bl tb m SegWalk.segPoolRegions

/-- **A region of `SegRunPre`'s other read-only objects** (`segRunRoRegions`): data memory, not
wrapping, off the stack and none of it the runtime's (the callees' `Area` form). -/
theorem SegRunPre.segRoArea [Host] {K E rt S σ plan prog threads x es bl tb m}
    (h : SegRunPre K E rt S σ plan prog threads x es bl tb m) {r : Region}
    (hr : r ∈ segRunRoRegions) :
    Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      (∀ i < r.2, ¬ scratchRet m (S + segRunFrame) (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) :=
  let ⟨hm, hn, _, hi⟩ := h.segRo.2.1 r hr
  ⟨hm, hn, fun i hi' ↦ (hi i hi').1, fun i hi' ↦ (hi i hi').2.1⟩

/-- **`segments::run`'s postcondition**: as `walk::<Mem>`'s (`WalkMemRet`), the pool's writes
besides, the pool's environment kept, the hole left alone (`HoleKept`); the returned blocks pairwise
apart (producer: `SegRun.Top.Ret.disjoint`); the model `Loops` from `x`
ends in `r`: `Ok(true)` with the objects holding `y`, the rows of the run with segments
(`LoopsRows`) and as many bytecode counts as the program has ops, `Ok(false)` with the objects
holding some state for the caller's drop, an error `e` with `ErrIs` (`SegRun.ErrIs`, beside `ErrAt`). -/
def SegRunPost [Kraken.Labels] (K : MemWalkKit) (E : DispatchEnv) (rt : Runtime) (S : Nat)
    (σ : RtState) (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (bl' eb tn : List Region) (tb' : Option GPowHdr),
    RtPost rt (S + segRunFrame) σ σ' (fun p ↦ WalkW m bl p ∨ TableMem tb' p ∨ E.writes m p) m m' ∧
    m'.df = false ∧ HoleKept m m' ∧ E.Ok σ' m' threads ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p) ∧
    LiveSwap σ σ' bl (bl' ++ eb ++ tn) ∧ Disjoint (bl' ++ eb ++ tn) ∧
    (∀ b ∈ bl' ++ eb ++ tn, b ∈ bl ∨ Handed (S + segRunFrame) σ σ' (InRegions bl) m m' b.1 b.2) ∧
    (∀ tb, DlogTableAt σ m.dmem tb → DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
      tn = tableNew tb tb' ∧ ∀ hb, tb' = some hb →
        ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    ∃ r, ProverAsm.Model.Segments.Loops (ProverAsm.Model.Segments.execDriver plan)
        (ProverAsm.Model.Segments.segMachine plan) threads x r ∧
      match r with
      | .ok (some y) => eb = [] ∧
          (∃ rows, ProverAsm.Model.Segments.LoopsRows plan prog threads x y rows ∧
            ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y (es ++ rows.map (·.emit)) bl') ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 1 ∧
          WordAt m'.dmem (reg m .rcx + 40#64) 8 plan.prog.size
      | .ok none => eb = [] ∧ (∃ y es', ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y
          (es ++ es') bl') ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 0
      | .error e => ErrAt m'.dmem (reg m .rdi) eb ∧ ErrIs m'.dmem (reg m .rdi) e ∧
          RunTaken m'.dmem (reg m .rcx) ∧
          ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
            MemFullAt m'.dmem (reg m .rdx) hm y ∧ VecHdrAt m'.dmem (reg m .r8) hk n ∧
            bl' = hm.blocks y ++ hk.block lanesBytes

/-- **The contract of `segments::run`**, at its entry: it returns as `SegRunPost` says, or stops
(a panic, an allocation failure). -/
def SegmentsRunSpec [Host] (K : MemWalkKit) (E : DispatchEnv) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog threads x es bl tb,
    SpecOrStop (Kraken.label! segRunLabel)
      (SegRunPre K E rt S σ plan prog threads x es bl tb)
      (SegRunPost K E rt S σ plan prog threads x es bl)

end

end ProverX64V3Clmul.Execute.ExecOnce
