module

public import ProverX64V3Clmul.Runtime.Ghost.FnsOk
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# The bytes of a run that `ExecError::new` takes (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.RunIn`: `Reads`, `Owns`, `ErrIn`, `ExecErrorNewE`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The run `E` may read the bytes `X` in every state. -/
def Reads (E : RunCfg) (X : BitVec 64 → Prop) : Prop := ∀ d q, X q → E.Rd d q

/-- The run `E` may read and write the bytes `X` in every state. -/
def Owns (E : RunCfg) (X : BitVec 64 → Prop) : Prop := ∀ d q, X q → E.Rd d q ∧ E.Wr d q

/-- **The bytes that `ExecError::new` takes** beside the runtime's (`ErrNewPre`): its stack, the error, the fault, the
program's sites, its strings. -/
structure ErrIn [Kraken.Labels] (E : RunCfg) (σ : RtState) (S : Nat) (m : MachineData) : Prop where
  stk : E.OnStk S m
  out : Owns E (InRange (reg m .rdi) errBytes)
  fault : Reads E (InRange (reg m .rcx) faultBytes)
  sites : Reads E (sitesFoot m.dmem (reg m .rsi))
  consts : Reads E (InRegions errConstRegions)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw E σ S m fun _ ↦ False

/-- **`ExecError::new`'s contract under the run `E`.** -/
def ExecErrorNewE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, E.SpecStop (Kraken.label! execErrorNewLabel) (fun m ↦ ErrNewPre rt S σ m ∧ ErrIn E σ S m)
    (fun m m' ↦ ErrNewPost rt S σ (fun i ↦ m.dmem.get? (reg m .rcx + BitVec.ofNat 64 i)) m m')

end

end ProverX64V3Clmul.Execute.SegWalk
