module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRun
public import ProverAsm.Runtime.LibcWitness.Pool
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import ProverX64V3Clmul.DropGlue.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit

/-!
# Part of `FirstHalf` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf`:
`lines`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- The workers' lines are live and none of the call's blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.SiteIn.lines {lv : List Region} {d : DataMem}
    (h : SiteIn c σ tb lv d) : ∃ lines, LinesOffLv c.threads lines lv ∧
      ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live :=
  have ⟨_, l, h, _⟩ := h
  ⟨l, fun b hb _ i hi e ↦ h.blks b hb (.inl ⟨i, hi, e⟩), fun i hi hp ↦ (h.ctx.tls i hi).2.1 hp⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
