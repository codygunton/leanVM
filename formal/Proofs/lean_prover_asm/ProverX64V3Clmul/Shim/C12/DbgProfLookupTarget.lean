import ProverX64V3Clmul.Shim.C12.DbgProfLookup
import ProverAsm.Heavy

/-!
# C12.16: the statement and the theorem that proves it

`Deployment.C12.Target.dbgProfLookup` is the statement that `Deployment.C12.dbgProfLookup_holds` proves; it is `Deployment.C12.dbgProfLookup` by definition (`dbgProfLookup_eq`). Its premise `dbgProfAbsentGetenv` is restated too.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.16 · Approved external premise: the literal NUL-terminated DBG_PROF key is
absent throughout the admitted environment view. The callee is the resolved getenv, with its ABI frame.
No assertion about DBG_PROF_DUMP or any other key.

`getenv` reads `environ` and the strings that it names, which are the C library's data, so the entry has the runtime (`RtPre`) and the key off the runtime's memory and the call's stack, and the call may change the runtime's memory. -/
def dbgProfAbsentGetenv [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "getenv")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]) ∧ NoWrap (reg m .rdi) 9 ∧
      ∀ i < 9, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
      m'.df = false ∧ reg m' .rax = 0#64)

/-- C12.16 · The lookup of `DBG_PROF`. It places `EnvVarInner.code` at `k` and the code of `getenv`'s wrapper (`Getenv0.code`) at `k'`, which the run also enters. Its precondition gives the facts on mapped and separate memory that the walk needs (the key's `NoWrap` and off-stack bytes, the lock's `Mapped`, `NoWrap`, `GotApart` and apartness, the GOT slots'), with `S0 + 512 ≤ S`. It concludes `EnvVarDbgProfSpec rt S`, whose postcondition is the walk's own (the result words `1` and `2^64 − 1`, the runtime's end). The external premise `dbgProfAbsentGetenv` is stated above. -/
def dbgProfLookup [Host] (rt : Runtime) (S0 S k k' : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' →
  dbgProfAbsentGetenv rt S0 → MemcpySpec rt S0 → S0 + 512 ≤ S → EnvVarDbgProfSpec rt S

theorem dbgProfAbsentGetenv_eq [Host] : Deployment.C12.Target.dbgProfAbsentGetenv = Deployment.C12.dbgProfAbsentGetenv := rfl

theorem dbgProfLookup_eq [Host] : Deployment.C12.Target.dbgProfLookup = Deployment.C12.dbgProfLookup := rfl

theorem dbgProfLookup_holds [Host] (rt : Runtime) (S0 S k k' : Nat) : Deployment.C12.Target.dbgProfLookup rt S0 S k k' :=
  Deployment.C12.dbgProfLookup_holds rt S0 S k k'

#guard_axioms dbgProfAbsentGetenv_eq
#guard_axioms dbgProfLookup_eq
#guard_axioms dbgProfLookup_holds

end Deployment.C12.Target
