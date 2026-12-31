import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# C1.05 and C1.06, the return: the statements of `mleEval_alloc_libc` and `mleEvalPar_alloc_libc`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul.Mle.EvalPar
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalSpecAlloc MleEvalParSpecAlloc)
open ProverX64V3Clmul.Mle.MleEval (evalStack)

/-- **C1.05, `mle_eval` returns.** The text was not fixed in advance: it repeats the landed statement.

`MleEvalSpecAlloc`: for few threads (`FewThreads`) and a table of `2 ^ |point|` words, the call returns with the value or stops at a failed
allocation. For other sizes or more threads it may end at any stop entry. -/
def mleEval_alloc_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke → Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp →
    Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, evalStack (calleeStack S0) ≤ S →
    MleEvalSpecAlloc rt S cell tb off

/-- **C1.06, `mle_eval_par` returns.** The text was not fixed in advance: it repeats the landed statement.

`MleEvalParSpecAlloc`: for few threads (`FewThreads`) and sizes that the code's assertions take (`ParFits`), the call returns with the value or
stops at a failed allocation. For other sizes or more threads it may end at any stop entry. -/
def mleEvalPar_alloc_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {km kt kr ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km → Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt →
    Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke →
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, closedStack S0 ≤ S →
    MleEvalParSpecAlloc rt S cell tb off

theorem mleEval_alloc_libc_eq : Deployment.C1.Target.mleEval_alloc_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEval_alloc_libc := rfl

theorem mleEval_alloc_libc_holds : Deployment.C1.Target.mleEval_alloc_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEval_alloc_libc

theorem mleEvalPar_alloc_libc_eq : Deployment.C1.Target.mleEvalPar_alloc_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_alloc_libc := rfl

theorem mleEvalPar_alloc_libc_holds : Deployment.C1.Target.mleEvalPar_alloc_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_alloc_libc

/-- **C1.05 and C1.06, both evaluators return.** The row of the work plan names one text for the two statements above. -/
def evaluatorsReturn : Prop := Deployment.C1.Target.mleEval_alloc_libc ∧ Deployment.C1.Target.mleEvalPar_alloc_libc

theorem evaluatorsReturn_holds : Deployment.C1.Target.evaluatorsReturn := ⟨Deployment.C1.Target.mleEval_alloc_libc_holds, Deployment.C1.Target.mleEvalPar_alloc_libc_holds⟩

end

#guard_axioms mleEval_alloc_libc_eq
#guard_axioms mleEval_alloc_libc_holds
#guard_axioms mleEvalPar_alloc_libc_eq
#guard_axioms mleEvalPar_alloc_libc_holds
#guard_axioms evaluatorsReturn_holds

end Deployment.C1.Target
