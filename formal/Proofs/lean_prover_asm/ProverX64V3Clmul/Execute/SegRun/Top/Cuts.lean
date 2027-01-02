module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMove
public import ProverAsm.Model.Segments.Exec
public import ProverX64V3Clmul.Execute.ExecOnce.CallPlaced
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# `segments::run` by its cuts (x86-64): the interfaces between the lane's parts

`segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) is proved part by part. Each part
proves, from the machine at one of the cuts below, that it inevitably reaches one of its exit cuts
or a stop entry (`AtStop`: an allocation failure). The cuts are what the parts share. They are
stated on the machine (pc, RSP, memory), not as a part's symbolic template: each part builds its
own templates and ghosts from them. Directives are the ingested code's (`.LBB485_567` is `3625`).

| cut | directive | from | to |
|---|---|---|---|
| `Head` | 44 (`.LBB485_1`, the `'loops` head) | entry, `Again` | `Ready`, `Again`, `Ret` (a) |
| `Again` | 1589, 4753 (`continue 'loops`) | (a), `Tail` | `Head` (a) |
| `Ready` | 1873 (`.LBB485_256`) | (a) | `Launch` (b) |
| (`Checks k`, internal to (a)) | 1123 (`.LBB485_134`) | (a1), (a2) | (a2) |
| `Launch` | 2006 | (b) | `Ran` (c) |
| `Ran` | 2131 | (c) | `MergeHead 0`, `Fail` (d) |
| `MergeHead c` | 2241 (`.LBB485_319`) | (d), (e) | `MergeHead (c+1)`, `AtCut`, `MergeFail` (e) |
| `MergeFail` | 4345 (`.LBB485_694`) | (e) | `Fail` (`Merge.FailDrop`) |
| `Fail` | 4355 (`.LBB485_696`) | (d), (e) | `Tail` (tails) |
| `AtCut` | 3625 (`.LBB485_567`, `SegRun.AtCut`) | (e) | `Tail` (finish) |
| `Tail` | 4693 (`.LBB485_756`) | finish, `Fail` | `Again`, `Ret` (tails) |
| `Ret` | 4843 (`.LBB485_786`, the epilogue) | (a), tails | the return (assembly) |

Every cut of a call of `segments::run` from the machine `m0` (`Ctx`) holds:

- `RSP = R`, `R = rspOf m0 - 2440`: the six pushed registers at `R + 2392 ...`, the return address
  at `R + 2440` (`Saved`);
- `Sofar`: memory and the runtime went from `m0` and `σ0` as the postcondition allows so far (its
  frame part: the writes, the runtime's memory, the live blocks swapped for `lv`, `TABLE`, the
  hole);
- the model's state, and the continuation from it to the run's `Loops` from `x0`.

The model is `Loops (execDriver plan) (segMachine plan) threads` (`ProverAsm.Model.Segments`) over
`WalkState GPow`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem Run Plan ExecError WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Loops Walk Prediction Arg SegOut RunSegs mergeAll prep bounds
  segmentCount reach execDriver segMachine LoopsRows SegsCountRows)

open ProverAsm.Model.Trace (CountRow)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun (OutRowsRan)

open ProverX64V3Clmul.Execute.SegRun (SegRan SegRanFix slot OutAt OutHdrs mergedSeg mergeMems MemAt
  PredAt ArgsAt RunAt outBytes ErrAt ErrIs WalkKit outsBlocks)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel emptyGroupLabel
  seedsPoolLabel)

open ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The call -/

namespace Ctx

variable [Kraken.Labels] (c : Ctx)

end Ctx

/-! ## What every cut holds -/

/-- **The pool itself at a cut** (`AtSite`), for the call's blocks `lv`, its places and the scratches' lines not
named. From the segments' dispatch on; producer at `Ran`: the end of that dispatch. -/
def SiteAt [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop :=
  ∃ P l, AtSite c P σ l tb lv d

/-- **No dispatch may change what the environment reads.** `finish` needs it. An environment that writes `TOPOLOGY`, which it reads, does not have it. -/
def ReadsOff [Kraken.Labels] (c : Ctx) : Prop := ∀ m q, c.E.reads m q → ¬ EnvW c q

/-- **The pool at a cut of `segments::run`**: `SiteAt`, and for the same places `PoolHeld`, if `N` holds. -/
def SiteOf [Kraken.Labels] (N : Prop) (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop :=
  ∃ P l, AtSite c P σ l tb lv d ∧ (N → PoolHeld c P σ l d)

/-- **The pool at a cut of the merge**: `SiteAt`, and for the same places `PoolHeld`, where the environment is one that `finish` takes (`ReadsOff`): the merge runs in
each environment, and has no use of `PoolHeld`. -/
def SiteIn [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop :=
  ∃ P l, AtSite c P σ l tb lv d ∧ (ReadsOff c → PoolHeld c P σ l d)

/-- **The rows' continuation** (`SegRunPost`'s `LoopsRows`): the steps `es'` pushed since the entry
are the emits of rows `rs`, and the rows of every run with segments from `s` follow `rs` to make
the rows of a run from the entry's `x0`. -/
def ContE [Kraken.Labels] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) :
    Prop :=
  ∃ rs : List CountRow, es' = rs.map (·.emit) ∧ ∀ y rs'', LoopsRows c.plan c.prog c.threads s y rs'' →
    LoopsRows c.plan c.prog c.threads c.x0 y (rs ++ rs'')

/-! ## The environment the calls need -/

/-- **The prediction's arguments fit** `Prediction::args`' `u32` cells at every bound, without
two at one offset (`ArgsPre`'s `nodup`, `fits`). -/
def ArgsFit (p : Prediction Arg) (bs : List Nat) : Prop :=
  (p.args.map (·.1)).Nodup ∧ ∀ b ∈ bs, ∀ a ∈ p.args, (p.start b).fp + a.1 < 2 ^ 32

/-! ## The cuts -/

/-- **`Ready` (1873, `.LBB485_256`)**: the dispatch of `p` next (`Pass`), the objects holding
`D.prepare v (reach p n)` (`yp`) with the steps `es0 ++ es'`, owning `bl`; the prediction at
`R + 328` (`PredAt`, its cursors' `Vec`s `hc`, `hd`, its arguments `ArgsAt` at `R + 384`); the
bounds' `Vec<usize>` (pointer at `112`, length at `80`: `bounds n segs`), the segment count at `72`,
`reach` at `256`; the function's own live blocks `own` (the prediction's three `Vec`s, the bounds',
`frame1`'s buffer, and no other: `blocks`); `Head`'s slots and precondition for `yp` (`SegRunPre`). -/
structure Ready [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 1873 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads yp (c.es0 ++ es') bl tb
    (c.virt st.data.dmem)
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * j)) 8
      ((Pass.bs n c.threads).getD j 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧ reg st.data .rbx = bp
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  reach : WordAt st.data.dmem (c.R + 256#64) 8 (reach p n)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)
  /-- `own` exactly: the prediction's three `Vec`s, the bounds' and `frame1`'s buffer `fb`, a block
  exactly when the flag at `R + 7` is `0`, its pointer at `R + 48`. (`predict` takes `at1` by value and
  frees its cursors.) -/
  blocks : ∃ (hc hd ha : VecHdr) (bp : BitVec 64) (fb : List Region),
    PredAt st.data.dmem (c.R + 328#64) hc hd p ∧ ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    own.Perm (hc.block 8 ++ hd.block 8 ++ ha.block 48 ++ fb ++
      [(bp, 8 * (segmentCount n c.threads + 1))]) ∧
    ∃ f, WordAt st.data.dmem (c.R + 7#64) 1 f ∧
      (f = 0 → ∃ b : Region, fb = [b] ∧ WordAt st.data.dmem (c.R + 48#64) 8 b.1.toNat) ∧
      (f ≠ 0 → fb = [])

/-- **The segment worker's environment at `Launch`** (the job's closure, directives 1960-2005): the
closure at `R + 448` points to `R + 1704`, which holds `R + 704` (the outputs' pointer `ob`) and
`R + 1024`, the captures: the bounds' pointer `bp` and length (`80`), the prediction at `R + 328`, the
pages' `Vec` at `R + 776`, `par_lo` at `R + 768`, the g-power table at `R + 1744`, the `Run` (`120`),
its counts at `Run + 24` (`1000`), the plan (`440`). -/
def launchEnv [Kraken.Labels] (c : Ctx) (ob bp : BitVec 64) : WorkerEnv where
  env := c.R + 448#64
  mc := c.R + 1704#64
  op := c.R + 704#64
  base := ob
  dc := c.R + 1024#64
  bp := bp
  pr := c.R + 328#64
  pv := c.R + 776#64
  plo := c.R + 768#64
  ga := c.R + 1744#64
  sv := c.ra
  cv := c.ra + 24#64
  pl := c.pl

/-- **`Launch` (2006)**: `Ready`'s facts but the frame's dispatch words, after `par_lo`, the pages'
pointers (`m.page_ptrs()`, a `Vec<SendPtr<Cell>>` at `776` (capacity) and `784` (pointer), `pg`'s
pages), the g-power table taken (its 648 bytes at `R + 1744`, `GPow::new(0)` in the `Mem`), the
outputs' `Vec<Option<Out>>` (`segs` slots of `outBytes` at `ob`), the job's closure environment
(`R + 1704`, `R + 1712`, `448`). The `Mem` at `ma` holds `yp`'s but its table (`MemAt`). The
callees' environment as at `Ready` (`env`; `segments::run`'s precondition no longer holds for `yp`:
the `Mem` holds `GPow::new(0)`); the job's closure the segment worker's environment (`launchEnv`, `WorkerEnvAt`) over the outputs at `ob`
and the bounds at `bp`, both the function's own. -/
structure Launch [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2006 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args
  mem : ∃ h pg ctrl tt, MemAt st.data.dmem c.ma h pg ctrl tt yp.1 ∧
    WordAt st.data.dmem (c.R + 776#64) 8 yp.1.pages ∧
    ∃ pp : BitVec 64, WordAt st.data.dmem (c.R + 784#64) 8 pp.toNat ∧
      ∀ i < yp.1.pages, WordAt st.data.dmem (pp + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  table : ∃ hg, GPowAt st.data.dmem (c.R + 1744#64) hg yp.1.g
  outs : ∃ ob : BitVec 64, Mapped st.data.dmem ob (outBytes * segmentCount n c.threads) ∧
    (ob, outBytes * segmentCount n c.threads) ∈ own
  segs : WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  ownApart : Disjoint (bl ++ own)
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  wenv : ∃ ob bp : BitVec 64,
    WorkerEnvAt st.data.dmem (launchEnv c ob bp) (segmentCount n c.threads + 1) ∧
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    ∀ j < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * j)) 8
      ((Pass.bs n c.threads).getD j 0)
  /-- The run's streams' names on the call's shared reads, for the streams' `Vec` `hs` at the `Run`:
  what `WorkerPre.names` asks (`Launch.launch_names`). Producer: part (b), from `Ready.pre.objs`
  (`WalkMem.ObjsAt.names`), the `Run` and its streams' block kept to here. -/
  names : ∀ (hs : VecHdr) (len : Nat), VecHdrAt st.data.dmem c.ra hs len →
    ∀ i < yp.2.1.streams.size,
      SegWalk.StreamNameIn c.K.reads st.data.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  /-- `TABLE` and its blocks apart from `walk::<Segment>`'s jump tables, for `WorkerPre.jt`
  (`Launch.launch_workerJt`). A fact about `tb` alone, so it is `Ready`'s: producer part (b), by
  `Launch.segJtTable_of_pre` from `Ready.pre`. -/
  segJtTable : OffTable tb SegRun.segJtRegions

/-- **`Ran` (2131)**: the segments ran: output `j` of the `segs` at `ob` (the function's own) holds
segment `j`'s result (`SegRan`, from `yp` with the pages `pg`), owning the blocks `obl j` (the
function's own), and its fixups (`SegRanFix`, read in its slot and blocks); the outputs and their
blocks ending below `2 ^ 64` (live blocks, `LiveMapped`: no byte the merge's fixups read is the last
address); the pool's environment back (`Sofar.pool`). -/
structure Ran [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg)
    (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2131 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  site : SiteAt c σ tb (bl ++ own) st.data.dmem
  slots : ∃ it, HeadSlots c it st.data.dmem
  ran : ∃ (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region),
    (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (∀ j < segmentCount n c.threads, obl j ⊆ own) ∧
    ob.toNat + outBytes * segmentCount n c.threads < 2 ^ 64 ∧
    (∀ j < segmentCount n c.threads, ∀ b ∈ obl j, b.1.toNat + b.2 < 2 ^ 64) ∧
    ∀ j < segmentCount n c.threads,
      SegRan c.KS c.plan yp p (Pass.bs n c.threads) j ob pg (obl j) st.data.dmem ∧
        SegRanFix c.plan yp p (Pass.bs n c.threads) j ob (obl j) st.data.dmem
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2

/-- **The merge's facts the model does not give** (rule 38, kind (b), discharged from
`Model/Segments/CountBound` and `MAX_STEPS`): each output's `used` fits a `u32` index, its
overlay's counts plus the deltas and its `counts` fit a `u32`, the step counts fit a `u64`, and a cell's links with what the
merge appends to them are fewer than `2 ^ 31` (no capacity overflows). -/
def Fits (m : Mem GPow) (r : Run) (gs : List SegOut) : Prop :=
  ∀ g ∈ gs, g.2.1.used ≤ 2 ^ 32 ∧ g.2.1.counts < 2 ^ 32 ∧ r.steps + g.1.steps < 2 ^ 64 ∧
    (∀ x o, g.2.1.overlay x = some o →
      o.cell.count + ((ProverAsm.Model.Segments.memCell m x).count - o.init) < 2 ^ 32) ∧
    ∀ k, (m.links k).length + (g.2.1.links k).length +
      2 * ProverAsm.Model.Segments.linkEvents g.2.1.events.toList < 2 ^ 31

/-- **The predicted starts the merge computes fit its words** (`pred.start(b)`, in `u32` for the
frame and `next_free`; the cursors are modulo `2 ^ 64`): discharged from `qualifies`
(`reach < MAX_CELLS`) and `Reserved`. -/
def StartsFit (p : Prediction Arg) (bs : List Nat) : Prop :=
  ∀ b ∈ bs, (p.start b).fp < 2 ^ 32 ∧ (p.start b).nextFree < 2 ^ 32

/-- **What the merge carries from the segments' run** (`OutsPin`), for a caller to choose: `holds`, a fact of the outputs' array's address, which the merge's cuts
have under `∃` (`finish_frame`: it is the segments' run's); `links`, whether the links' table, where empty, points at the static group. -/
class ObPin where
  holds : BitVec 64 → Prop
  links : Prop

/-- **The outputs with their walks' rows, and what the merge carries** (`ObPin`): the fact of their array's address, and the links' static empty group. -/
structure OutsPin [ObPin] [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (own : List Region) (ob : BitVec 64) (obl : Nat → List Region) (L : Nat) (d : DataMem) : Prop
    extends OutsRan c yp p n own ob obl L d where
  pin : ObPin.holds ob
  links : ObPin.links → ExecOnce.LinksStatic d c.ma

/-- **An allocated table's block** whose buckets are `size` bytes, `mask + 1` of them (a power of two,
`size (mask + 1)` a multiple of 16): the buckets below the control bytes `ctrl`, the control bytes
and the trailing group. The seeds' `Args.cellTableBlock` (`size = 40`), the overlay's
`HashTable.block 48`'s. -/
def tabBlk (size : Nat) (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (size * (mask + 1)), size * (mask + 1) + mask + 1 + 16)

/-- **Output `j`'s table at its byte `o`** (control bytes at `o`, mask at `o + 8`; buckets of `size`
bytes), if allocated, **has a block that is not the outputs' block** (memory `d`; the outputs' base
and count at the frame's words `24` and `16`). -/
def TabOff [Kraken.Labels] (c : Ctx) (j o size : Nat) (d : DataMem) : Prop :=
  ∀ (ob : BitVec 64) (L : Nat) (ctrl : BitVec 64) (mask : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
    WordAt d (c.R + 16#64) 8 L → WordAt d (slot ob j + BitVec.ofNat 64 o) 8 ctrl.toNat →
    WordAt d (slot ob j + BitVec.ofNat 64 (o + 8)) 8 mask → mask ≠ 0 →
    tabBlk size ctrl mask ≠ (ob, outBytes * L)

/-- **Output `j`'s streams' block and its seeds' and overlay's tables' blocks are not the outputs'
block** (memory `d`; the outputs' base and count at the frame's words `24` and `16`, the streams'
`Vec` at output `j`'s slot, the tables at its bytes `376` and `408`), as `MergeHead.pred`'s last
conjunct for the prediction's blocks: the window of the merge's copy of the streams' cursors
(`Merge.StrWin`) and those of its scans of the two tables (`Merge.HeadB.winTab`) need it. All are
blocks of output `j`'s `KS.Heap`, so one freshness fact of the outputs gives the three. -/
def StreamsOff [Kraken.Labels] (c : Ctx) (j : Nat) (d : DataMem) : Prop :=
  (∀ (ob : BitVec 64) (L : Nat) (hs : VecHdr) (len : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
    WordAt d (c.R + 16#64) 8 L → VecHdrAt d (slot ob j) hs len →
    ∀ x ∈ hs.block 40, x ≠ (ob, outBytes * L)) ∧
  TabOff c j 376 40 d ∧ TabOff c j 408 48 d

/-- The headers and pointers in memory `d`, the table `t`. -/
structure Hdrs.At [Kraken.Labels] (h : Hdrs) (c : Ctx) (t : GPow) (d : DataMem) : Prop where
  table : GPowAt d (c.R + 1744#64) h.hg t
  pages : ∃ n, VecHdrAt d (c.R + 776#64) h.hp n
  cursors : ∃ n, VecHdrAt d (c.R + 328#64) h.hc n
  steps : ∃ n, VecHdrAt d (c.R + 360#64) h.hd n
  args : ∃ n, VecHdrAt d (c.R + 384#64) h.ha n
  cap : WordAt d (c.R + 192#64) 8 h.cap ∧ h.cap ≠ 0
  outs : WordAt d (c.R + 24#64) 8 h.ob.toNat
  bounds : WordAt d (c.R + 112#64) 8 h.bp.toNat

/-- **The counts' lengths where the segments ran** (memory `d`, `L` outputs at `ob`): each output that is not
`None` has as many counts as the `Run`. Producer: the segment worker (`SegRan`), through part (c). -/
def RanCounts [Kraken.Labels] (c : Ctx) (ob : BitVec 64) (L : Nat) (d : DataMem) : Prop :=
  ∃ m, WordAt d (c.ra + 40#64) 8 m ∧
    ∀ i < L, ¬ WordAt d (slot ob i) 8 (2 ^ 64 - 1) → WordAt d (slot ob i + 40#64) 8 m

/-- **`MergeHead j` (2241, `.LBB485_319`)**: the merge of output `j` next. The segments ran
(`RunSegs` to `some (s', gs)`, `L` of them) and the first `j` merged (`mergeAll` of `gs.take j` to
`some w`); the `Mem` at `ma` holds `w`'s with the placeholder table (`MemHeld` of `gless`), the
`Run` at `ra` holds `w`'s; outputs below `j` are merged (`mergedSeg`), the rest as they ran, each
owning its blocks `obl i` (`KS.Heap`) and holding its fixups (`SegFixupsAt`, of the overlay of its
`OutAt`); the merge's frame words (`24` the outputs' base, `104` their end, `16`, `72`, `424` `L`,
`240` `j`, `176` output `j`; the prediction at `328`, its copies at `480`, `256`, `224`, `312`,
`952`, `248`, `896`, `696`, `700`, `692`; the bounds at `112`, `80`); the callees' environment
(`RunEnv`, `ArgsEnv`). What each output's fixups read (`SegFixupsReads`) is its slot's bytes or its
blocks `obl i` (an empty overlay's static group is not read: its segment has no fixup): produced
where `SegFixupsAt` is first established (`SegRanFix`, from the segment worker's postcondition;
ProofSegC's part (c)) and carried with `SegFixupsAt`. The prediction's cursors' and steps' blocks
are not the outputs' block (at the frame's words `24`, `16`; `pred`'s last conjunct): an internal
fact of the cuts, produced by part (d) (`Ran` to `MergeHead 0`) and part (e) (`MergeHead (j+1)`),
for the merge's windows over them (`Merge.LoopA`). Output `j`'s streams' block and its seeds' and
overlay's tables' blocks are not the outputs' block (`strOff`, `StreamsOff`): the same kind of fact,
with the same producers, for the windows over them (`Merge.LoopB`, `Merge.SeedsWin`). -/
structure MergeHead [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow)
    (p : Prediction Arg) (n : Nat) (j : Nat) (es' : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 2241 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  site : SiteIn c σ tb (bl ++ own) st.data.dmem
  slots : ∃ it, HeadSlots c it st.data.dmem
  env : RunEnv c σ tb st.data.dmem ∧ ArgsEnv c σ st.data.dmem
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt st.data.dmem (c.R + 328#64) hc hd p ∧
    ArgsAt st.data.dmem (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt st.data.dmem (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt st.data.dmem (c.R + 256#64) 8 hd.ptr.toNat ∧
    ∀ (ob : BitVec 64) (L : Nat), WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat →
      WordAt st.data.dmem (c.R + 16#64) 8 L → ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L)
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt st.data.dmem (c.R + 224#64) 8 nn ∧
    WordAt st.data.dmem (c.R + 312#64) 8 (8 * nn) ∧
    WordAt st.data.dmem (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt st.data.dmem (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt st.data.dmem (c.R + 896#64) 4 p.at2.fp ∧ WordAt st.data.dmem (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt st.data.dmem (c.R + 700#64) 4 p.stride ∧ WordAt st.data.dmem (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat ∧
    WordAt st.data.dmem (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt st.data.dmem (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt st.data.dmem (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt st.data.dmem (c.R + 72#64) 8 (segmentCount n c.threads)
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (ob : BitVec 64)
      (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ j < gs.length ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w ∧
    Fits w.1 w.2.1 (gs.drop j) ∧
    ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es') bl ∧
    (∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < j then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt st.data.dmem (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (j ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap st.data.dmem (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1
        g'.2.2 (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt st.data.dmem (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q) ∧
    (ob, outBytes * gs.length) ∈ own ∧ OutsPin c yp p n own ob obl gs.length st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat ∧
    WordAt st.data.dmem (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt st.data.dmem (c.R + 16#64) 8 gs.length ∧
    WordAt st.data.dmem (c.R + 240#64) 8 j ∧
    WordAt st.data.dmem (c.R + 176#64) 8 (slot ob j).toNat
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  /-- The frame (with the return address) and the caller's objects, apart from each other and
  from every block of `bl` and `own`, mapped. -/
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped st.data.dmem (c.R - 8#64) 2456 ∧
    Mapped st.data.dmem c.ma memBytes ∧ Mapped st.data.dmem c.ra runBytes
  /-- Output `j`'s streams' block is not the outputs' block: produced by part (d) (`Ran` to
  `MergeHead 0`) and part (e) (`MergeHead (j+1)`). -/
  strOff : StreamsOff c j st.data.dmem

/-- **The dispatch failed** (`Dispatch … none`): a segment's walk did not stop where it should
(`RunSegs` to `none`), or a merge's check failed (`mergeAll` to `none`). -/
def Failed [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n : Nat) (yp : WalkState GPow) : Prop :=
  RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp none ∨
    ∃ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = none

/-- **`Fail` (4355, `.LBB485_696`)**: the dispatch failed (`Failed`); the objects hold some state, which
the caller drops; the outputs are dropped, their blocks no longer in `own`, which is the blocks the tail
puts back or frees (`OwnHeld`), the outputs' `Vec` (`192`, `24`) among them; the pool is set up (`SiteIn`). -/
structure Fail [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow)
    (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4355 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  failed : Failed c p n yp
  env : RunEnv c σ tb st.data.dmem
  objs : ∃ w es'', ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es'') bl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 h.ob.toNat ∧
    WordAt st.data.dmem (c.R + 192#64) 8 h.cap ∧ h.cap = segmentCount n c.threads
  site : SiteIn c σ tb (bl ++ own) st.data.dmem
  links : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma

/-- **`Ret` (4843, `.LBB485_786`)**: the epilogue next; the result written for the model's end `r`
from the entry, as `ExecOnce.SegRunPost`'s cases say; no block of the function's own live; the blocks
returned pairwise apart (`apart`, from the cuts' `ownApart` and, for an error's, `Ends.ErrAt.nodup`
with `Ends.disjoint_of_live`). -/
structure Ret [Host] (c : Ctx) (σ : RtState) (bl eb : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4843 σ (bl ++ eb) tb st
  apart : Disjoint (bl ++ eb)
  run : ∃ r, c.Run' c.x0 r ∧
    match r with
    | .ok (some y) => eb = [] ∧ (∃ rows, LoopsRows c.plan c.prog c.threads c.x0 y rows ∧
        WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ rows.map (·.emit)) bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 1 ∧
        WordAt st.data.dmem (c.ra + 40#64) 8 c.plan.prog.size
    | .ok none => eb = [] ∧ (∃ y es', WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ es') bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0
    | .error e => ErrAt st.data.dmem c.res eb ∧ ErrIs st.data.dmem c.res e ∧
        WalkMem.RunTaken st.data.dmem c.ra ∧
        ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
          WalkMem.MemFullAt st.data.dmem c.ma hm y ∧ VecHdrAt st.data.dmem c.la hk n ∧
          bl = hm.blocks y ++ hk.block lanesBytes

end

end ProverX64V3Clmul.Execute.SegRun.Top

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Segments (LoopsRows SegsCountRows RunSegs segMachine bounds segmentCount
  Prediction Arg SegOut)

open ProverAsm.Model.Trace (CountRow)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : Ctx}

/-- **After a merged dispatch**, whose segments' rows made serial are `rows`: the rows'
continuation from the merged state. -/
theorem PassE.contE {p : Prediction Arg} {n : Nat} {yp w s' : WalkState GPow} {gs : List SegOut}
    {es' : List ProverAsm.Model.Trace.Emit} {rows : List CountRow} (h : PassE c p n yp es')
    (hd : ProverAsm.Model.Segments.Dispatch (segMachine c.plan) p
      (bounds n (segmentCount n c.threads)) yp (some w))
    (hs : RunSegs (segMachine c.plan) p (bounds n (segmentCount n c.threads)) 0 yp (some (s', gs)))
    (hr : SegsCountRows c.plan c.prog p (bounds n (segmentCount n c.threads))
      (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows) :
    ContE c w (es' ++ rows.map (·.emit)) := by
  obtain ⟨-, rs, he, hk⟩ := h
  exact ⟨rs ++ rows, by rw [he, List.map_append], fun y rs'' h' ↦ hk w y s' gs rows rs'' hd hs hr h'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
