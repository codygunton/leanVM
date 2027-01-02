module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port

/-!
# C3.07:stops: 

`Deployment.C3.C307CalleeStops`. A statement on the model alone: three contracts of the callees, with the stops that a grow failure ends in.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `Ssend : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sa : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `tb : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `cell : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `off : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `sp : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `bytes : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `openings : List (List UInt8)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `h : PsHeap`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `bs : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `sp : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `bytes : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `openings : List (List UInt8)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `h : PsHeap`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `x : E`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `T : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `p : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `wp : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `sc : Scratches`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `sp : Sponge`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `bytes : List UInt8`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `openings : List (List UInt8)`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `h : PsHeap`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):


No state of a run: each key is `not checked`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC307Stops : Row :=
  { id := "C3.07:stops", thm := "Deployment.C3.C307CalleeStops", draft := true, work := ["C3.07"]
    stops := []
    premises := [
      .notChecked "le" "free: Sr, Ssend: the stacks of the model, chosen; no run fixes them",
      .notChecked "le#2" "free: Sr, Sa: the stacks of the model, chosen; no run fixes them",
      .notChecked "le#3" "free: Sr, Sg: the stacks of the model, chosen; no run fixes them",
      .notChecked "le#4" "free: Sg, Sw: the stacks of the model, chosen; no run fixes them",
      .notChecked "le#5" "free: Sg, the stack of the model, chosen; grindClaimStack is a constant of the model",
      .notChecked "c1:pre.SendPre.PsCallPre" "open: PsCallPre rt Ssend σ (reg m rdi) sp bytes openings h [(reg m rsi, 24)]",
      .notChecked "c1:pre.SendPre.length" "open: bs.length = 24",
      .notChecked "c1:pre.SendPre.BytesAt" "open: BytesAt m.dmem (reg m rsi) bs",
      .notChecked "c2:pre.AddScalarPre.PsCallPre" "open: PsCallPre rt (addScalarStack Sa) σ (reg m rdi) sp bytes openings h [(r",
      .notChecked "c2:pre.AddScalarPre.RcAt" "open: RcAt m.dmem",
      .notChecked "c2:pre.AddScalarPre.ground" "open: sp.ground = none",
      .notChecked "c2:pre.AddScalarPre.BytesAt" "open: BytesAt m.dmem (reg m rsi) x.toBytes",
      .notChecked "c3:tbs" "open: sc.tbs 0 = tb",
      .notChecked "c3:off" "open: sc.off = off",
      .notChecked "c3:pre.GrindPre.PsCallPre" "open: PsCallPre rt (grindStack Sg) σ (reg m rdi) sp bytes openings h (tableR",
      .notChecked "c3:pre.GrindPre.RcAt" "open: RcAt m.dmem",
      .notChecked "c3:pre.GrindPre.TablesAt" "open: TablesAt m (grindStack Sg) firstNonceTables",
      .notChecked "c3:pre.GrindPre.forall" "open: ∀ t ∈ firstNonceTables, GotApart (label! t.1).toBitVec t.2.length",
      .notChecked "c3:pre.GrindPre.ground" "open: sp.ground = none",
      .notChecked "c3:pre.GrindPre.NoPanics" "open: NoPanics m.dmem",
      .notChecked "c3:pre.GrindPre.PoolReady" "open: PoolReady σ T p wp cell sc m.dmem",
      .notChecked "c3:pre.GrindPre.forall#2" "open: 2 ≤ T → PoolPre p wp T (tb + addrOf inTaskDtpoffLabel) cell σ m.dmem",
      .notChecked "c3:pre.GrindPre.NoWrap" "open: NoWrap (addrOf topologyLabel) topoBytes",
      .notChecked "c3:pre.GrindPre.NoWrap#2" "open: NoWrap (addrOf poolLabel) poolStaticBytes",
      .notChecked "c3:pre.GrindPre.NoWrap#3" "open: NoWrap (addrOf globalPanicCountLabel) 8",
      .notChecked "c3:pre.GrindPre.ScratchPre" "open: ScratchPre T sc (stackRegion m (grindStack Sg) :: tableRegions firstNo",
      .notChecked "c3:pre.GrindPre.VtableSlotAt" "open: VtableSlotAt m.dmem (addrOf grindVtableLabel) vtableCall (label! grind",
      .notChecked "c3:pre.GrindPre.Mapped" "open: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16",
      .notChecked "c3:pre.GrindPre.NoWrap#4" "open: NoWrap (addrOf inTaskTlsIndexLabel) 16",
      .notChecked "c3:pre.GrindPre.WordAt" "open: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0",
      .notChecked "c3:pre.GrindPre.WordAt#2" "open: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0",
      .notChecked "c3:pre.GrindPre.not_PoolReads" "open: ¬PoolReads p wp T cell sc.tbs sc.off m.dmem (tb + addrOf inTaskDtpoffL",
      .notChecked "c3:pre.GrindPre.GotApart" "open: GotApart (tb + addrOf inTaskDtpoffLabel) 1",
      .notChecked "c3:pre.GrindPre.RegionsApart" "open: RegionsApart [(tb + addrOf inTaskDtpoffLabel, 1)] (vtableRegions (disp",
      .notChecked "c3:pre.GrindPre.RodataSafe" "open: RodataSafe σ p wp T m.dmem (vtableRegions (dispatchVtables grindVtable",
      .notChecked "c3:pre.GrindPre.forall#3" "open: ∀ (q : BitVec 64), GrindShared p wp T tb cell m.dmem q ∨ WorkerMem σ w",
      .notChecked "c3:pre.GrindPre.forall#4" "open: ∀ (q : BitVec 64), GrindRo q → ¬InRegions (stackRegion m (grindStack S",
      .notChecked "c3:pre.GrindPre.StartReady" "open: StartReady σ T sc.tbs m.dmem",
      .notChecked "c3:pre.GrindPre.forall#5" "open: 2 ≤ T → ∀ (q : BitVec 64), ThreadRo q → ¬InRegions (stackRegion m (gri",
      .notChecked "c3:pre.GrindPre.forall#6" "open: 2 ≤ T → ∀ (q : BitVec 64), LateMem σ T sc.tbs q → ¬InRegions (vtableRe"
] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
