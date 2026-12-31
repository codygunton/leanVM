module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit

/-!
# C307Stops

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
  { id := "C307Stops", thm := "Deployment.C3.C307CalleeStops", work := ["C3.07"]
    stops := []
    premises := [
      .notChecked "c1:pre.SendPre.PsCallPre" "no check yet: PsCallPre rt Ssend σ (reg m rdi) sp bytes openings h [(reg m rsi, 24)]",
      .notChecked "c1:pre.SendPre.length" "no check yet: bs.length = 24",
      .notChecked "c1:pre.SendPre.BytesAt" "no check yet: BytesAt m.dmem (reg m rsi) bs",
      .notChecked "c2:pre.AddScalarPre.PsCallPre" "no check yet: PsCallPre rt (addScalarStack Sa) σ (reg m rdi) sp bytes openings h [(r",
      .notChecked "c2:pre.AddScalarPre.RcAt" "no check yet: RcAt m.dmem",
      .notChecked "c2:pre.AddScalarPre.ground" "no check yet: sp.ground = none",
      .notChecked "c2:pre.AddScalarPre.BytesAt" "no check yet: BytesAt m.dmem (reg m rsi) x.toBytes",
      .notChecked "c3:tbs" "no check yet: sc.tbs 0 = tb",
      .notChecked "c3:off" "no check yet: sc.off = off",
      .notChecked "c3:pre.GrindPre.PsCallPre" "no check yet: PsCallPre rt (grindStack Sg) σ (reg m rdi) sp bytes openings h (tableR",
      .notChecked "c3:pre.GrindPre.RcAt" "no check yet: RcAt m.dmem",
      .notChecked "c3:pre.GrindPre.TablesAt" "no check yet: TablesAt m (grindStack Sg) firstNonceTables",
      .notChecked "c3:pre.GrindPre.forall" "no check yet: ∀ t ∈ firstNonceTables, GotApart (label! t.1).toBitVec t.2.length",
      .notChecked "c3:pre.GrindPre.ground" "no check yet: sp.ground = none",
      .notChecked "c3:pre.GrindPre.NoPanics" "no check yet: NoPanics m.dmem",
      .notChecked "c3:pre.GrindPre.PoolReady" "no check yet: PoolReady σ T p wp cell sc m.dmem",
      .notChecked "c3:pre.GrindPre.forall#2" "no check yet: 2 ≤ T → PoolPre p wp T (tb + addrOf inTaskDtpoffLabel) cell σ m.dmem",
      .notChecked "c3:pre.GrindPre.NoWrap" "no check yet: NoWrap (addrOf topologyLabel) topoBytes",
      .notChecked "c3:pre.GrindPre.NoWrap#2" "no check yet: NoWrap (addrOf poolLabel) poolStaticBytes",
      .notChecked "c3:pre.GrindPre.NoWrap#3" "no check yet: NoWrap (addrOf globalPanicCountLabel) 8",
      .notChecked "c3:pre.GrindPre.ScratchPre" "no check yet: ScratchPre T sc (stackRegion m (grindStack Sg) :: tableRegions firstNo",
      .notChecked "c3:pre.GrindPre.VtableSlotAt" "no check yet: VtableSlotAt m.dmem (addrOf grindVtableLabel) vtableCall (label! grind",
      .notChecked "c3:pre.GrindPre.Mapped" "no check yet: Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16",
      .notChecked "c3:pre.GrindPre.NoWrap#4" "no check yet: NoWrap (addrOf inTaskTlsIndexLabel) 16",
      .notChecked "c3:pre.GrindPre.WordAt" "no check yet: WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0",
      .notChecked "c3:pre.GrindPre.WordAt#2" "no check yet: WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0",
      .notChecked "c3:pre.GrindPre.not_PoolReads" "no check yet: ¬PoolReads p wp T cell sc.tbs sc.off m.dmem (tb + addrOf inTaskDtpoffL",
      .notChecked "c3:pre.GrindPre.GotApart" "no check yet: GotApart (tb + addrOf inTaskDtpoffLabel) 1",
      .notChecked "c3:pre.GrindPre.RegionsApart" "no check yet: RegionsApart [(tb + addrOf inTaskDtpoffLabel, 1)] (vtableRegions (disp",
      .notChecked "c3:pre.GrindPre.RodataSafe" "no check yet: RodataSafe σ p wp T m.dmem (vtableRegions (dispatchVtables grindVtable",
      .notChecked "c3:pre.GrindPre.forall#3" "no check yet: ∀ (q : BitVec 64), GrindShared p wp T tb cell m.dmem q ∨ WorkerMem σ w",
      .notChecked "c3:pre.GrindPre.forall#4" "no check yet: ∀ (q : BitVec 64), GrindRo q → ¬InRegions (stackRegion m (grindStack S",
      .notChecked "c3:pre.GrindPre.StartReady" "no check yet: StartReady σ T sc.tbs m.dmem",
      .notChecked "c3:pre.GrindPre.forall#5" "no check yet: 2 ≤ T → ∀ (q : BitVec 64), ThreadRo q → ¬InRegions (stackRegion m (gri",
      .notChecked "c3:pre.GrindPre.forall#6" "no check yet: 2 ≤ T → ∀ (q : BitVec 64), LateMem σ T sc.tbs q → ¬InRegions (vtableRe"
] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
