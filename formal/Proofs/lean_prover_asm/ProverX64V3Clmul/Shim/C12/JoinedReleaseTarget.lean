import ProverX64V3Clmul.Shim.C12.JoinedRelease
import ProverAsm.Heavy

/-!
# C12.13: the corrected text against the landed one

`Deployment.C12.Target.joinedDispatchRelease` is C12.13's corrected text, `ProverFVDraft.Runtime.joinedDispatchReleaseAt`
by definition (`joinedDispatchRelease_eq`), so `joinedDispatchReleaseAt_holds` proves it.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (JoinAt)
open ProverAsm.Statement.Commit.X64

/-- C12.13 · The text was corrected on 31 December 2026. The old fixed text (`drafts/targets/C12.13.lean`,
`joinedDispatchRelease`) was false: its end, the pool ready again, needs the dispatch's fixed bytes as they were before,
but the release clears the per-thread flag `IN_TASK`, and no premise kept `IN_TASK` off the statics `TOPOLOGY`, `POOL`
and `WORKER_ID` that must not change. The corrected text is the old one under the one added premise
`¬ DispatchStatics c.X.cell c.X.it`, which C12.06 proves of the linked file: weaker by that premise only, the same
conclusion. -/
def joinedDispatchRelease [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (out : BitVec 64)
    (expected : List UInt8) : Prop :=
  ¬ DispatchStatics c.X.cell c.X.it →
    ProverFVDraft.Runtime.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ out expected

theorem joinedDispatchRelease_eq [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k n S : Nat)
    (c : DispCtx) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop) (J : MachineState → Prop)
    (μ : MachineState → Nat) (out : BitVec 64) (expected : List UInt8) :
    Deployment.C12.Target.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ out expected =
      ProverFVDraft.Runtime.joinedDispatchReleaseAt D k n S c σ lines before m o offs kn priv J μ out expected := rfl

theorem joinedDispatchRelease_holds [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k n S : Nat)
    (c : DispCtx) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop) (J : MachineState → Prop)
    (μ : MachineState → Nat) (out : BitVec 64) (expected : List UInt8) :
    Deployment.C12.Target.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ out expected :=
  ProverFVDraft.Runtime.joinedDispatchReleaseAt_holds D k n S c σ lines before m o offs kn priv J μ out expected

#guard_axioms joinedDispatchRelease_eq
#guard_axioms joinedDispatchRelease_holds

end Deployment.C12.Target
