module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Setup


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: from the entry to the slot's cell
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **`ensure(c)`**: from the entry to `ens`, `used` stored. -/
theorem entry_ens (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH entry (PE X) g st) :
    Eventually (step1 Host.exe) (AtP k X ens (PN X)) st := by
  sorry

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (the page table's bound, `over`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.c.rt X.c.S) (H : PPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH ens (PN X) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X pgSlot (PP X) st' ∨ AtP k X cell (PC X) st' ∨ AtStop st') st := by
  sorry

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH pgSlot (PP X) g st) :
    Eventually (step1 Host.exe) (AtP k X cell (PC X)) st := by
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
