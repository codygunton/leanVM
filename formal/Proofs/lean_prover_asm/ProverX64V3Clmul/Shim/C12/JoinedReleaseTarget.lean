import ProverX64V3Clmul.Shim.C12.JoinedRelease
import ProverAsm.Heavy

/-!
# C12.13: the statement and the theorem that proves it

`Deployment.C12.Target.joinedDispatchRelease` is the statement that `joinedDispatchReleaseAt_holds` proves; it is `ProverFVDraft.Runtime.joinedDispatchReleaseAt` by definition (`joinedDispatchRelease_eq`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (JoinAt)
open ProverAsm.Statement.Commit.X64

/-- C12.13 · The wait of a published dispatch, and the release of its locks; or a stop of one of its claims (`DrainStop Stp`; each
`Stp short` is a set that a dispatch may have: `StopsOk`), as at a refused allocation.

**The premise `¬ DispatchStatics c.X.cell c.X.it`.** The end, the pool ready again, needs the dispatch's fixed bytes as they were before, but the release clears the per-thread flag `IN_TASK`. So `IN_TASK` must be off the
statics `TOPOLOGY`, `POOL` and `WORKER_ID`, which must not change. `ImageLink.inTask_statics` gives it at the thread's own addresses: from the linked file, and from a thread's block that is apart from the file's objects. -/
def joinedDispatchRelease [Host] {code : List Directive} {K : DispSite}
    (D : DispCode code K) (k n S : Nat) (c : DispCtx) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop)
    (J : MachineState → Prop) (μ : MachineState → Nat) (Stp : Prop → MachineState → Prop) (out : BitVec 64)
    (expected : List UInt8) : Prop :=
  ¬ DispatchStatics c.X.cell c.X.it →
    ProverFVDraft.Runtime.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ Stp out expected

theorem joinedDispatchRelease_eq [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k n S : Nat)
    (c : DispCtx) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop) (J : MachineState → Prop)
    (μ : MachineState → Nat) (Stp : Prop → MachineState → Prop) (out : BitVec 64) (expected : List UInt8) :
    Deployment.C12.Target.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ Stp out expected =
      ProverFVDraft.Runtime.joinedDispatchReleaseAt D k n S c σ lines before m o offs kn priv J μ Stp out expected := rfl

theorem joinedDispatchRelease_holds [Host] {code : List Directive} {K : DispSite} (D : DispCode code K) (k n S : Nat)
    (c : DispCtx) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (before : DataMem) (m : MachineData) (o : MachineState)
    (offs : List Nat) (kn : List (Reg64 × Nat)) (priv : BitVec 64 → Prop) (J : MachineState → Prop)
    (μ : MachineState → Nat) (Stp : Prop → MachineState → Prop) (out : BitVec 64) (expected : List UInt8) :
    Deployment.C12.Target.joinedDispatchRelease D k n S c σ lines before m o offs kn priv J μ Stp out expected :=
  ProverFVDraft.Runtime.joinedDispatchReleaseAt_holds D k n S c σ lines before m o offs kn priv J μ Stp out expected

#guard_axioms joinedDispatchRelease_eq
#guard_axioms joinedDispatchRelease_holds

end Deployment.C12.Target
