module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Launch.Keep

/-!
# The outputs' counts are as many as the run's, across the segments' dispatch (x86-64)

`ranCounts_of`: where every output that is not `None` has as many bytecode counts as the `Run` had at
`Launch` (`OutLen`, the worker's result), the outputs have as many as the `Run` at `Ran` (`RanCounts`):
the dispatch keeps the `Run`'s bytes (`LaunchAgree`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- A byte of the length of the `Run`'s counts is one of the `Run`'s. -/
theorem runLen_in {a : BitVec 64} {i : Nat} (hi : i < 8) :
    InRange a runBytes (a + 24#64 + 16#64 + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc a, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact ProverX64V3Clmul.Hints.inRange_off0 (by show 24 + 16 + i < 288; omega)

variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {d d' : DataMem}

/-- The number of the `Run`'s counts, at `Launch`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.LaunchKeep.runLen
    (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) : ∃ k, WordAt d (c.ra + 24#64 + 16#64) 8 k := by
  obtain ⟨_, _, _, _, _, _, _, -, hr, -⟩ := hK.objs
  exact ⟨_, hr.counts.2.2.1⟩

/-- **The outputs' counts' lengths at `Ran`**, for the outputs' base at `R + 536`. -/
theorem ranCounts_of (hA : LaunchAgree c yp n ob pg bl own d d') {k : Nat}
    (hk : WordAt d (c.ra + 24#64 + 16#64) 8 k) (hb : WordAt d' (c.R + 536#64) 8 ob.toNat)
    (hl : ∀ j < segmentCount n c.threads, OutLen ob j k d') :
    ∀ ob', WordAt d' (c.R + 536#64) 8 ob'.toNat → RanCounts c ob' (segmentCount n c.threads) d' := by
  intro ob' hb'
  obtain rfl : ob' = ob := BitVec.eq_of_toNat_eq (hb'.2.symm.trans hb.2)
  refine ⟨k, ?_, fun i hi ↦ hl i hi⟩
  rw [show c.ra + 40#64 = c.ra + 24#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact hk.of_agree fun i hi ↦ hA.objs (c.ra, runBytes)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ (runLen_in hi)

end

#guard_axioms ranCounts_of

end ProverX64V3Clmul.Execute.SegRun.Launch
