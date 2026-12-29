module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf

/-!
# The merge's counts and end in `segments::run` (x86-64): the stage

`counts_stage`: from the events replayed (`EvAt` at 3480) to the merge of output `j` done (`OutDone`, 3620), or a stop.
The invariant, against `OutDone j`:

- scan (3480 to 3551, `CountSt`, `ItemsPut`): `EvAt` with no event left and memory `m`; the counts of the overlay's first
  `v` full buckets are put in `m` (`putCount`), so the model's `mergeEnd m` stays the same (`mergeEnd_put`);
- end (3551 to 3614, `EndRun`): the counts' maximum with the segment's; the run's `fp`, `next_free` and first `k` cursors
  are `end`'s; every other byte is the memory's at 3551;
- free (3614 to 3620): `end`'s block goes; `OutDone j` is `MergeAt` at `j + 1`, its `Fits` from `CountsBy s`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr}
  {m : Mem GPow} {st : MachineState} {it : BitVec 64} {g : Nat → BitVec 64}

/-- **The counts and the end of output `j`'s merge** (3480 to 3620): every event replayed, the counts are made serial, the
run is set to `end`, `end`'s block is given back. -/
theorem counts_stage [ObPin] (C : Callees c) (hcb : HeadBy s) (hg : BaseG c it g)
    (h : EvAt c 3480 s t yp p n j es' bl own ab σ tb [] m st)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCounts0 (fun _ _ ↦ True) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ bl' σ' tb', OutDone c s t yp p n j es' bl' own σ' tb' st') st :=
  mergeEnd_walk C.code C.layout C.kit C.table0 C.grow C.free hcb hg h hA (fun _ ↦ .inl) fun bl' σ' tb' _ h ↦
    .done _ (.inr ⟨bl', σ', tb', h⟩)

end

#guard_axioms counts_stage

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
