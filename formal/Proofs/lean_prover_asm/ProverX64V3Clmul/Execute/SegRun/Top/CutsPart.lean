module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMovePart
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.SegRun.Top.CutsDef

/-!
# Part of `Cuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Cuts`:
`RanCounts`, `tabBlk`, `StreamsOff`, `TabOff`, `OutsPin`, `ArgsFit`, `StartsFit`, `SiteAt`, `Fits`, `Ran`, `MergeHead`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem Run WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll bounds segmentCount reach execDriver segMachine)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun (SegRan SegRanFix slot OutAt OutHdrs mergedSeg mergeMems PredAt ArgsAt outBytes)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverAsm.Statement.RawVec

@[expose] public section

/-- **The pool itself at a cut** (`AtSite`), for the call's blocks `lv`, its places and the scratches' lines not
named. From the segments' dispatch on; producer at `Ran`: the end of that dispatch. -/
def SiteAt [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop :=
  ∃ P l, AtSite c P σ l tb lv d

/-- **The prediction's arguments fit** `Prediction::args`' `u32` cells at every bound, without
two at one offset (`ArgsPre`'s `nodup`, `fits`). -/
def ArgsFit (p : Prediction Arg) (bs : List Nat) : Prop :=
  (p.args.map (·.1)).Nodup ∧ ∀ b ∈ bs, ∀ a ∈ p.args, (p.start b).fp + a.1 < 2 ^ 32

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

end

end ProverX64V3Clmul.Execute.SegRun.Top
