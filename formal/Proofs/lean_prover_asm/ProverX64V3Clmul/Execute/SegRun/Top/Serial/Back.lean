module

public import ProverAsm.Model.Segments.E3Facts
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep
public import ProverX64V3Clmul.Execute.SegRun.Top.PreKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap

/-!
# `segments::run` (x86-64): its precondition across a call that changes the objects

`walk::<Mem>` changes the objects and may build `TABLE`; the loop then goes on under the same
precondition at the new state. `Back`: what such a call leaves, beside `Sofar` before and after:
the runtime came to own bytes of the objects' old blocks `bl` only, memory changed only in what the
walk writes, `TABLE`'s memory and the stack, and each block of the new ones `nb` is an old one or was
handed out. `SegRunPre.back`: `segments::run`'s precondition after it.

The read-only facts of the precondition are about *static* bytes (`St`: data memory the runtime does
not own, off the stack, none the walk writes, none `TABLE`'s). `Back.static`: a static byte keeps
its value and is static after the call, and no block handed out holds it. The precondition's facts on
what the walk writes next (`wOk`) come back from `Sofar` and from the static bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew OffTable ConstArea
  inRange_off0)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region} {tb tb' : Option GPowHdr}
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
