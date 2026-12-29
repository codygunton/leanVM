module

public import ProverAsm.Model.Segments.LinkBound
public import ProverX64V3Clmul.Execute.SegRun.Top.Site
public import ProverX64V3Clmul.Execute.ExecOnce.Image
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Held`:
`countsLen_off`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region}
  {outs outs' : Region → Prop} {h : Hdrs} {buf : List Region} {d d' : DataMem}

omit [Kraken.Labels] in
/-- The `Run`'s counts' length is off its steps' word. -/
theorem countsLen_off {a : BitVec 64} {i : Nat} (hi : i < 8) :
    ¬ InRange (a + 264#64) 8 (a + 40#64 + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

end

end ProverX64V3Clmul.Execute.SegRun.Top
