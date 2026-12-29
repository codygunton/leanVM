module

public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.OpDef
public import ProverX64V3Clmul.Shim.Spec

/-!
# `ExecError::new`, whose stops are allocation failures

`ExecErrorNewAllocSpec` is `ExecErrorNewSpec` (`SegWalk/Callees.lean`) with an allocation failure as the only stop, as
`execute_once` needs it: the same precondition (`ErrNewPre`) and postcondition (`ErrNewPost`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **`ExecError::new(out, program, pc, &fault)`** (RDI, RSI, EDX, RCX, `execute.rs:214`): `out`'s
104 bytes the error (`NewErrAt`) of the program's site at `pc` and the 72 bytes of `fault`
(`ErrNewPre`, `ErrNewPost`), or an allocation failure. -/
def ExecErrorNewAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! execErrorNewLabel) (ErrNewPre rt S σ)
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

end

end ProverX64V3Clmul.Execute.SegWalk
