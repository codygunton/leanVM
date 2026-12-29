module

public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.WalkMem.CalleesPart
public import ProverX64V3Clmul.Execute.WalkMem.HandlerDef

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Held`:
`trans`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region}
  {outs outs' : Region → Prop} {h : Hdrs} {buf : List Region} {d d' : DataMem}

omit [Kraken.Labels] in
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.LinksKept.trans {d d1 d' : DataMem} {a : BitVec 64} (h : WalkMem.LinksKept a d d1)
    (h' : WalkMem.LinksKept a d1 d') : WalkMem.LinksKept a d d' := fun ctrl h1 h2 ↦
  have ⟨k1, k2⟩ := h' ctrl h1 h2
  h ctrl k1 k2

end

end ProverX64V3Clmul.Execute.SegRun.Top
