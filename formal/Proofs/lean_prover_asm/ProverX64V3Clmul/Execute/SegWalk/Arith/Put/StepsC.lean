module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: the store's tests
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH cell (PC X) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X stored (PT X) st' ∨ AtP k X exit (PX X) st') st := by
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
