module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.X64.EnvLookup.Inner
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf

/-!
# C12.16: the lookup of `DBG_PROF` by `std::env::var::inner`

The first text of `dbgProfLookup` (`drafts/targets/C12.16.lean`) was too weak to prove:

- it placed only `EnvVarInner.code` (at `k`); the walk also runs the `getenv` closure's body (`Getenv0.code`), whose
  place that text did not give, so the run of that call was unconstrained;
- its precondition left out facts the walk uses and `EnvVarPre` states: the key's `NoWrap` and off-stack bytes, the
  lock's `Mapped`/`NoWrap`/`GotApart` and its apartness from the runtime and the stack, the GOT slots' `NoWrap` and
  apartness from the result;
- its postcondition was of another shape (`SameOutside` against `scratch`, `InRange out 16`) than the one the walk proves.

`dbgProfLookup` here is the corrected text: the closure's place `k'` is a premise, and the contract is
`EnvVarDbgProfSpec` (`ProverAsm.Runtime.X64.EnvLookup.Inner.envVar_dbg`), with the external premise
`dbgProfAbsentGetenv` in place of `GetenvDbgProfSpec` (`getenvDbgProfSpec_of_absent`).
-/

namespace Deployment.C12

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- C12.16 · Approved external premise: the literal NUL-terminated DBG_PROF key is
absent throughout the admitted environment view (user-decisions-b.md final ruling;
v14 assembly 416427–416438). The callee is the resolved getenv, with its ABI frame.
No assertion about DBG_PROF_DUMP or any other key. -/
def dbgProfAbsentGetenv [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "getenv")
    (fun m ↦ StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]))
    (fun m m' ↦ reg m' .rax = 0#64 ∧ NoEffectPost S m m' ∧ m'.df = false)

/-- C12.16 · The lookup of `DBG_PROF` by the placed `std::env::var::inner`, given the placed closure of `getenv`,
the external premise and `memcpy`'s contract, at every runtime state. -/
def dbgProfLookup [Host] (rt : Runtime) (S0 S k k' : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' →
  dbgProfAbsentGetenv S0 → MemcpySpec rt S0 → S0 + 512 ≤ S → EnvVarDbgProfSpec rt S

theorem dbgProfLookup_holds [Host] (rt : Runtime) (S0 S k k' : Nat) : dbgProfLookup rt S0 S k k' :=
  fun hp hp' hge hmc hS ↦ ProverAsm.Runtime.X64.EnvLookup.Inner.envVar_dbg hp hp'
    (ProverX64V3Clmul.Execute.ExecOnce.getenvDbgProfSpec_of_absent hge) hmc hS

end

end Deployment.C12
