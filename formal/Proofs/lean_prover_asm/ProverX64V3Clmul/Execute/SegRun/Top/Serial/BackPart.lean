module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public import ProverX64V3Clmul.Execute.SegRun.Top.BridgeRest
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldRest
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverAsm.Model.Segments.WalkEntries

/-!
# Part of `Back` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back`:
`offTable_byte`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt OffTable)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own own' nb : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {p : BitVec 64}

/-- A byte of regions off `TABLE` is none of its memory. -/
theorem offTable_byte (ht : DlogTableAt σ d tb) (hla : LiveApart σ d) {rs : List Region}
    (h : OffTable tb rs) {r : Region} (hr : r ∈ rs) (hn : NoWrap r.1 r.2)
    (hp : InRange r.1 r.2 p) : ¬ TableMem tb p := by
  rintro (hq | ⟨g, e, y, hy, hq⟩)
  · exact not_inRange_both (h r hr).1 hn ht.2.1 hp hq
  · exact not_inRange_both ((h r hr).2 g e y hy) hn (hla.2.2 y (table_live ht e hy)).2.1 hp hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
