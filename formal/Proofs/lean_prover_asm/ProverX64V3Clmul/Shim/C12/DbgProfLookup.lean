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
`dbgProfAbsentGetenv`, which is `GetenvDbgProfSpec` written out.
-/

namespace Deployment.C12

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- C12.16 · Approved external premise: the literal NUL-terminated DBG_PROF key is
absent throughout the admitted environment view. The callee is the resolved getenv, with its ABI frame.
No assertion about DBG_PROF_DUMP or any other key.

The text was corrected on 31 December 2026. The old text asked of the entry only the stack, the flag and the key, at every memory. But `getenv` reads `environ` and the strings that it
names, which are the C library's data, so the old text is false for the real function. The new text asks for the runtime at the entry (`RtPre`) and for the key off the
runtime's memory and the call's stack, and it lets the call change the runtime's memory. -/
def dbgProfAbsentGetenv [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "getenv")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]) ∧ NoWrap (reg m .rdi) 9 ∧
      ∀ i < 9, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
      m'.df = false ∧ reg m' .rax = 0#64)

/-- C12.16 · The lookup of `DBG_PROF` by the placed `std::env::var::inner`, given the placed closure of `getenv`,
the external premise and `memcpy`'s contract, at every runtime state. -/
def dbgProfLookup [Host] (rt : Runtime) (S0 S k k' : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' →
  dbgProfAbsentGetenv rt S0 → MemcpySpec rt S0 → S0 + 512 ≤ S → EnvVarDbgProfSpec rt S

theorem dbgProfLookup_holds [Host] (rt : Runtime) (S0 S k k' : Nat) : dbgProfLookup rt S0 S k k' :=
  fun hp hp' hge hmc hS ↦ ProverAsm.Runtime.X64.EnvLookup.Inner.envVar_dbg hp hp'
    (ProverX64V3Clmul.Execute.ExecOnce.getenvDbgProfSpec_iff.mpr hge) hmc hS

end

end Deployment.C12
