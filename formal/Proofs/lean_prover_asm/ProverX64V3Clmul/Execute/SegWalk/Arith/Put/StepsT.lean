module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the event
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full), then `linked`; or a stop entry in
`grow_one`. -/
theorem stored_next (hp : Placed code k)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH stored (PT X) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X) st' ∨ AtStop st') st := by
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
