import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# C1.04, C1.05 and C1.06: the statements of the evaluators' contracts, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.EvalPar
open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabSpec FillTabSpecAlloc mleDisp fill_spec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec PackedEqSpecAlloc packed_eq_spec)
open ProverX64V3Clmul.Mle.FoldLadder (fold_ladder_spec)
open ProverX64V3Clmul.Mle.MleEval (evalStack mleEval_spec)

/-- **C1.04, the fill: `fill_eq_table`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Supplies the equality-table fill contract from placed code and the runtime contracts."

The statement covers this. The call can also end at a stop entry (`SpecOrStop`). -/
def fillTab_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb →
    PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {X : Disp}, X.tb = tb → X.cell = cell → X.off = off →
    FillTabSpec rt (calleeStack S0) X

theorem fillTab_spec_libc_eq : Deployment.C1.Target.fillTab_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.fillTab_spec_libc := rfl

theorem fillTab_spec_libc_holds : Deployment.C1.Target.fillTab_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.fillTab_spec_libc

/-- **C1.04: `packed_eq`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Builds the packed weights under the placed code, allocator, TLS and dispatch contracts."

The statement covers this. The call can also end at a stop entry (`SpecOrStop`). The contract C1.04 asks more, which is not here: `eq_eval` and
`BitFold::new`. -/
def packedEq_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {kp kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {X : Disp}, X.tb = tb → X.cell = cell → X.off = off →
    PackedEqSpec rt (calleeStack S0) X

theorem packedEq_spec_libc_eq : Deployment.C1.Target.packedEq_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.packedEq_spec_libc := rfl

theorem packedEq_spec_libc_holds : Deployment.C1.Target.packedEq_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.packedEq_spec_libc

/-- **C1.05: `mle_eval`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Serial evaluation with the packed weights, fold and library contracts. It does not establish arbitrary callers' entry states."

The statement covers this: the result is `mleValue table point`. The call can also end at a stop entry (`SpecOrStop`). -/
def mleEval_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke → Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp →
    Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, evalStack (calleeStack S0) ≤ S →
    MleEvalSpec rt S cell tb off

theorem mleEval_spec_libc_eq : Deployment.C1.Target.mleEval_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEval_spec_libc := rfl

theorem mleEval_spec_libc_holds : Deployment.C1.Target.mleEval_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEval_spec_libc

/-- **C1.06: `mle_eval_par`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "The evaluator supplies the correct result on normal return, under the stated placement, stack, allocator, TLS and DrainSpec premises.
The theorem allows a stop entry."

The statement covers this: the result is `mleValue table point`, the table taken as zero past its end. The contract C1.06 asks more, which is not
here: that the reduction takes each live row once, and the claims' bounds and scratch from the real caller. -/
def mleEvalPar_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {km kt kr ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km → Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt →
    Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke →
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, closedStack S0 ≤ S →
    MleEvalParSpec rt S cell tb off

theorem mleEvalPar_spec_libc_eq : Deployment.C1.Target.mleEvalPar_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec_libc := rfl

theorem mleEvalPar_spec_libc_holds : Deployment.C1.Target.mleEvalPar_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec_libc

end

#guard_axioms fillTab_spec_libc_eq
#guard_axioms fillTab_spec_libc_holds
#guard_axioms packedEq_spec_libc_eq
#guard_axioms packedEq_spec_libc_holds
#guard_axioms mleEval_spec_libc_eq
#guard_axioms mleEval_spec_libc_holds
#guard_axioms mleEvalPar_spec_libc_eq
#guard_axioms mleEvalPar_spec_libc_holds

end Deployment.C1.Target
