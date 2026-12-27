module

public import ProverX64V3Clmul.Ntt.GatheredRun.SweepRun
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: `LoopCalls` from the callees' contracts

`loopCalls_of` proves `LoopCalls`, what is left of the closure's code, for a placed closure and a placed `Stage::fill`.
Its premises are the contracts of the code below: `run_layers` with a table of its own dimension (`RunLayersWide`),
and its three leaves (`OctIn`, `QuadIn`, `LoneIn`), each with its stack above the runtime's budget. `Closed.lean`
proves them for the placed code.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64

public section

/-- **What is left of the closure's code**, from the callees' contracts. -/
theorem loopCalls_of [Host] {k kf N NR NL : Nat}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hf : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kf) (hR : RunLayersWide NR) (h3 : OctIn NL)
    (h2 : QuadIn NL) (h1 : LoneIn NL) (hN : 696 ≤ N) (hNR : NR + 560 ≤ N) (hNL : NL + 512 ≤ N) : LoopCalls k N where
  fill := LoopCx.fill_call hf hN
  layers := LoopCx.layers_call hR hNR
  stage := LoopCx.stage_layers hk h3 h2 h1 hNL

end

#guard_axioms loopCalls_of

end ProverX64V3Clmul.Ntt.GatheredRun
