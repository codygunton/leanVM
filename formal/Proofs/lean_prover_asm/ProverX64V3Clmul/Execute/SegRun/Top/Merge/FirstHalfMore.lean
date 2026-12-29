module

public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBackDef
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverAsm.Layout.X64.Build.Size.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Objs
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit

/-!
# Part of `FirstHalf` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf`:
`roOff`.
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

/-- The kit's data is static at the entry. -/
theorem KitImage.roOff (hK : KitImage c) {lv : List Region} {d : DataMem} (so : Sofar c σ lv tb d) : KitRoOff c :=
  fun q hq ↦ have ⟨h1, h2, _, h4⟩ := (so.image q (hK q (.inl hq))).1; ⟨h1, h2, h4⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
