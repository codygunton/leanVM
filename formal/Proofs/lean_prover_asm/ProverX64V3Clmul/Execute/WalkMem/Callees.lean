module

public import ProverX64V3Clmul.Execute.WalkMem.Contract

/-!
# The `Mem` between calls (x86-64)

`MemHeld`: the `Mem` at `a` holds the model's memory, its blocks live and apart.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (SitesAt WordE GenTableAt)

@[expose] public section

/-! ## Labels -/

/-! ## The `Mem` held -/

/-- Where the `Mem`'s machine lies: the `Mem`'s bytes and its blocks. -/
def memRegions (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow) : List Region :=
  (ma, memBytes) :: hm.blocks x

/-- **The `Mem` `x` at `ma` in memory `d`**, the runtime at `σ`: `MemFullAt` in the headers `hm`; its bytes data memory; its blocks live, positive; `bounded_dlog`'s table (`tb`); the
regions (`memRegions`) pairwise apart, apart from `TABLE` and its blocks and the module's constants,
none the runtime's or a GOT slot; the links' static empty group (`EmptyGroupOk`) apart from them and
from `TABLE`; no byte of the `Mem` in a live block (`liveOff`). -/
structure MemHeld [Kraken.Labels] (σ : RtState) (d : DataMem) (ma : BitVec 64) (hm : MemHdrs)
    (x : Mem GPow) (tb : Option GPowHdr) : Prop where
  full : MemFullAt d ma hm x
  mapped : Mapped d ma memBytes
  live : BlocksLive σ d (hm.blocks x)
  table : DlogTableAt σ d tb
  disj : Disjoint (memRegions ma hm x)
  notOwned : NotOwned σ (memRegions ma hm x)
  got : ∀ r ∈ memRegions ma hm x, GotApart r.1 r.2
  offTable : OffTable tb (memRegions ma hm x)
  consts : ConstsOff (memRegions ma hm x)
  vtable : ∀ r ∈ memRegions ma hm x, Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  pos : ∀ b ∈ hm.blocks x, 0 < b.2
  liveOff : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p
  empty : EmptyGroupOk σ d ma (memRegions ma hm x) ∧ (hm.t.mask = 0 → OffTable tb [(hm.ctrl, 16)])

/-! ## A call on the `Mem` -/

/-! ## `Mem::grow` -/

/-! ## `Mem::spread`, `Mem::conflict` -/

/-! ## `Mem::link` -/

/-! ## The unwritten reads -/

/-! ## The g-power table -/

end

end ProverX64V3Clmul.Execute.WalkMem
