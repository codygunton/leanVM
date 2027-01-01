import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopRun
import ProverAsm.Model.KeccakGkr.Stage.Adapter
import ProverAsm.Heavy

/-!
# C9.15: the layer loop of `Witness::prove`, for the deployed layer

`DeployedLayerLoop` is `loop_run` for `Stage.stageLayer`.
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr

/-- **C9.15: `Witness::prove`'s depth loop**, from the cut `c1992` at its head to the call of `open` (`AtOpen`), or to a stop.

- **Premises:** the placed code, `Witness::prove`'s entry state `Entry` with the linked file's read-only objects (`EntryImage`), the contract of `prove_layer` for the
  deployed layer `Stage.stageLayer` (`ProveLayerSpec`, whose precondition has the file's constants and a valid shape), and the contracts of `free` and `memcpy`.
- **At `open`'s call:** the same witness, the initial claim's packet and the transcript, after the two scratch blocks are free (`P2032`).
- **Open:** that the run of `Witness::prove` reaches `c1992` from its entry (C9.12), and a proof of `ProveLayerSpec` (C9.14). -/
def DeployedLayerLoop [Host] : Prop :=
  ∀ (k : Nat) (c : Prove.Call) (g : Nat → BitVec 64) (st : MachineState),
    Placed WitnessProve.code k → Prove.Entry c → Prove.EntryImage c →
    Prove.ProveLayerSpec c.rt c.S c.X ProverAsm.Model.KeccakGkr.Stage.stageLayer →
    FreeSpec c.rt c.S → MemcpySpec c.rt c.S →
    At2 k c.m0 2008 (Prove.OutT c) Prove.NoH Prove.c1992
      (Prove.LoopH c ProverAsm.Model.KeccakGkr.Stage.stageLayer) g st (rtRel (Prove.RelC c)) →
    Eventually (step1 Host.exe) (Prove.AtOpen c ProverAsm.Model.KeccakGkr.Stage.stageLayer k) st

theorem DeployedLayerLoop_holds [Host] : DeployedLayerLoop :=
  fun _ _ g st h1 h2 hI h3 h4 h5 h6 ↦ Prove.loop_run h1 h2 hI h3 h4 h5 _ g st rfl h6

end Deployment.C9.Target

#guard_axioms Deployment.C9.Target.DeployedLayerLoop_holds
