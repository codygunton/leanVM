module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public import ProverAsm.Model.Segments.WalkEntries

/-!
# Part of `MemBack` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack`:
`KitImage`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- **The workers' kit reads read-only bytes**: its data (`KS.ro`) and its shared reads (`KS.reads`) are
among the call's (`RoByte`), so no `TABLE` built since the entry holds one. Producer: the composition that
fixes `c.KS`, at the entry (`KS.ro` is `walkConsts`' regions, of the image; `KS.reads` the call's). -/
def KitImage [Host] (c : Ctx) : Prop := ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → RoByte c q

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
