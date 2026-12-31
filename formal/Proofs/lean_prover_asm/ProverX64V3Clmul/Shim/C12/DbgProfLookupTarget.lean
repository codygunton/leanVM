import ProverX64V3Clmul.Shim.C12.DbgProfLookup
import ProverAsm.Heavy

/-!
# C12.16: the corrected text against the landed one

`Deployment.C12.Target.dbgProfLookup` is C12.16's corrected text, `Deployment.C12.dbgProfLookup` by definition
(`dbgProfLookup_eq`), so `Deployment.C12.dbgProfLookup_holds` proves it. Its premise `dbgProfAbsentGetenv` is restated too.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.16 · Approved external premise: the literal NUL-terminated DBG_PROF key is
absent throughout the admitted environment view (user-decisions-b.md final ruling;
v14 assembly 416427–416438). The callee is the resolved getenv, with its ABI frame.
No assertion about DBG_PROF_DUMP or any other key. -/
def dbgProfAbsentGetenv [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "getenv")
    (fun m ↦ StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
      BytesAt m.dmem (reg m .rdi) ("DBG_PROF".toUTF8.toList ++ [0]))
    (fun m m' ↦ reg m' .rax = 0#64 ∧ NoEffectPost S m m' ∧ m'.df = false)

/-- C12.16 · The text was corrected on 31 December 2026. The old fixed text (`drafts/targets/C12.16.lean`,
`dbgProfLookup`) was too weak to prove: it placed only `EnvVarInner.code`, but the run also enters the code of `getenv`'s
wrapper (`Getenv0.code`), which it did not place; its precondition left out facts on mapped and separate memory that the
walk needs (the key's `NoWrap` and off-stack bytes, the lock's `Mapped`, `NoWrap`, `GotApart` and apartness, the GOT
slots'), and its postcondition had another shape. The corrected text adds the wrapper's placement `k'` and `S0 + 512 ≤ S`
as premises and concludes `EnvVarDbgProfSpec rt S`, whose precondition asks those memory facts (weaker there) and whose
postcondition is the walk's own (the result words `1` and `2^64 − 1`, the runtime's end); the external premise
`dbgProfAbsentGetenv` is the old one, word for word. -/
def dbgProfLookup [Host] (rt : Runtime) (S0 S k k' : Nat) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.EnvVarInner.code k →
  NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code k' →
  dbgProfAbsentGetenv S0 → MemcpySpec rt S0 → S0 + 512 ≤ S → EnvVarDbgProfSpec rt S

theorem dbgProfAbsentGetenv_eq [Host] : Deployment.C12.Target.dbgProfAbsentGetenv = Deployment.C12.dbgProfAbsentGetenv := rfl

theorem dbgProfLookup_eq [Host] : Deployment.C12.Target.dbgProfLookup = Deployment.C12.dbgProfLookup := rfl

theorem dbgProfLookup_holds [Host] (rt : Runtime) (S0 S k k' : Nat) : Deployment.C12.Target.dbgProfLookup rt S0 S k k' :=
  Deployment.C12.dbgProfLookup_holds rt S0 S k k'

#guard_axioms dbgProfAbsentGetenv_eq
#guard_axioms dbgProfLookup_eq
#guard_axioms dbgProfLookup_holds

end Deployment.C12.Target
