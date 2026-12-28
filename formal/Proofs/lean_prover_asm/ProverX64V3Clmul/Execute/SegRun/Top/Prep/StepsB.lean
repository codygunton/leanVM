module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# `segments::run`'s dispatch's preparation (x86-64): the g-power table taken out

The steps `1942` to `1960`:

- `vec_next`: the pages' `Vec` stored, `GPow::new(0)` into `R + 1024` (`GPowNewAllocSpec`);
- `new_next`: `memcpy(R + 1744, Mem + 48, 648)`, the `Mem`'s table copied to the frame;
- `take_next`: `memcpy(Mem + 48, R + 1024, 648)`, the new table put in the `Mem`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned LiveSwap)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt GPowNewAllocSpec GPowNewPre GPowNewPost HandedAll HeapOk ConstsOff HintsConsts gpowNewLabel gpowNewFrame inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverAsm.Commit.X64 (InRange.exists)
@[expose] public section
end
public section
variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
omit [Host] in
theorem callee_le {r s F W : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) : s + W ≤ r - 2448 := by
  omega
omit [Host] in
theorem callee_base {r s F W : Nat} (hF : F = 2448 + W) (h1 : s + F ≤ r) :
    r - (s + F) ≤ r - 2448 - (s + W) := by
  omega
omit [Host] in
theorem callee_end {x s F W : Nat} (hF : F = 2448 + W) : x + (s + W + 8) ≤ x + (s + F + 8) := by
  omega
end
end ProverX64V3Clmul.Execute.SegRun.Top.Prep
