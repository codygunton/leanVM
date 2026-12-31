module

public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksStage
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergeWrites

/-!
# The second half of an output's merge in `segments::run` (x86-64), all its stages proved

`mergeWrites`: `MergeWrites c` from the callees' contracts, the links' stage being `links_stage`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (ReserveAlloc)
open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (coreReserveSym)

open ProverX64V3Clmul.Execute.Links (LinksRehashKept)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

public section

/-- **The second half of an output's merge**: links, events, counts and end. Beside the merge's callees (`C`, `E`,
`D`), the
links' `reserve_rehash` (`hr`), `Vec<u32>`'s `do_reserve_and_handle` (`hrs`) and `memcpy` (`hcp`). -/
theorem mergeWrites [ObPin] [Host] {rt : Runtime} {c : Ctx} (C : Callees c) (E : EvCallees c) (D : EvDrops c)
    (hr : LinksRehashKept c.rt (c.S + walkFrame))
    (hrs : ReserveAlloc coreReserveSym 4 4 c.rt (c.S + walkFrame)) (hcp : MemcpySpec rt (c.S + walkFrame)) :
    MergeWrites c :=
  mergeWrites_of_links C E D fun h ↦ links_stage C hr hrs hcp h

end

#guard_axioms mergeWrites

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
