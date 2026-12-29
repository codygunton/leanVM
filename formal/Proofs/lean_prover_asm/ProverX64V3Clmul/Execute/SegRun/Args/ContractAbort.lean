module

public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `Prediction::args`' contract with a failed allocation as its only stop (x86-64)

`ArgsSpecAbort` against `ArgsSpec` (`Args/Contract`): the precondition has one more fact, fewer than `2 ^ 60` cursors, so that
`capacity_overflow` is not reached; and the only stop is a failed allocation (`AllocAbort`). Neither contract gives the other.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.Runtime (SpecOrAbort)

@[expose] public section

/-- **`Prediction::args`' precondition with a bound on its cursors.** -/
structure ArgsPreAbort [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (p : Prediction Arg) (hc hd ha : VecHdr) (m : MachineData) : Prop
    extends ArgsPre rt S σ p hc hd ha m where
  /-- The shorter of the predicted cursors and their steps: a `Vec<u64>`'s buffer is below `2 ^ 63` bytes. So `capacity_overflow` is not reached. -/
  cursors : min p.at2.cursors.length p.dcur.length < 2 ^ 60

/-- **The contract of `Prediction::args`, which returns or reaches a failed allocation.** -/
def ArgsSpecAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (p : Prediction Arg) hc hd ha, SpecOrAbort (Kraken.label! PredictionArgs.entryLabel) (ArgsPreAbort rt S σ p hc hd ha) (ArgsPost rt S σ p)

end

end ProverX64V3Clmul.Execute.SegRun.Args
