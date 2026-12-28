module

public import ProverX64V3Clmul.Execute.ExecOnce.Image
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `segments::run` (x86-64): its precondition across writes on its stack

The serial part's cuts hold `segments::run`'s precondition on the entry's machine with the current
memory (`SegRunPre` at `c.virt d`). The code between two calls writes its frame. `SegRunPre.onStack`:
the precondition stays when memory changes on the call's stack only, since nothing it reads is there.
`objsAt_agree`: the objects where memory agrees on their bytes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)

open ProverAsm.Statement.RawVec

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr TableMem inRange_off0)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)

open ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Commit.X64 (not_inRange_of_apart' InRange.exists)

public section

variable [Host] {c : Ctx} {σ : RtState} {lv bl : List Region} {tb : Option GPowHdr}
  {d d' : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **The image's read-only data at a cut**, from `segments::run`'s precondition there. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.image
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    SegRunImage d where
  jt := h.jt
  wconsts := h.wconsts
  lookups l hl := ⟨(h.consts.1.1 l hl).1, (h.consts.1.1 l hl).2.1⟩
  frob := h.consts.1.2.1.1
  vtable := h.consts.2.1
  constsOffTable := h.consts.2.2.2
  errBytes := h.errConsts.1.1
  runRo t ht := (h.runRo.1 t ht).1
  segRo := h.segRo.1
  groupPool := h.segRo.2.2
  segPools := h.segPools.1

end

end ProverX64V3Clmul.Execute.SegRun.Top
