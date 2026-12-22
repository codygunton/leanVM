module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: `spread`
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hp : Placed code k) (hSp : SpreadSpec X.c.rt X.c.S) (H : PPre X) (ht : X.t = X.ac)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH linked (PL X) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X) st' ∨ AtStop st') st := by
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
