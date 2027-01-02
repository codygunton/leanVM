import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Heavy

/-!
# C1.04, C1.05 and C1.06: the statements of the evaluators' contracts, written out

Each `def` has the proved statement with its arguments in the text. It is that statement by definition (`…_eq`), so the theorem proves it
(`…_holds`).

Each call returns with its value or ends as `StopIf` says: where the condition holds (few threads, and sizes that the code's assertions take),
at `raw_vec::handle_error` after an allocation of the stage's list that told of a failure in the run from the call's entry; elsewhere at any stop
entry. A list has each call by its function and its return address, in the function's own code and in its callees'.
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.EvalPar
open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabPre FillTabPost)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqPre PackedEqPost)
open ProverX64V3Clmul.Mle.MleEval (evalStack)

/-- **C1.04, the fill: `fill_eq_table`.**

The row says: "Supplies the equality-table fill contract from placed code and the runtime contracts."

For fewer than `2 ^ 56` threads a stop is after one of its two `malloc`s failed (`fillCalls`), in the call itself or in a call that it makes of
itself. -/
def fillTab_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb →
    PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {X : Disp}, X.tb = tb → X.cell = cell → X.off = off →
    ∀ (S : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (r : List E),
      SpecNamed (failStage (fillCalls kf)) (FewThreads X.T) (Kraken.label! Field.MultilinearFillEqTable.entryLabel)
        (FillTabPre rt S (calleeStack S0) σ X lines r) (FillTabPost rt S σ X lines r)

theorem fillTab_spec_libc_eq : Deployment.C1.Target.fillTab_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.fillTab_named_libc := rfl

theorem fillTab_spec_libc_holds : Deployment.C1.Target.fillTab_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.fillTab_named_libc

/-- **C1.04: `packed_eq`.**

The row says: "Builds the packed weights under the placed code, allocator, TLS and dispatch contracts."

For fewer than `2 ^ 56` threads a stop is after its `malloc` or its `posix_memalign` failed (`packedCalls`), or one of `fill_eq_table`'s
`malloc`s. The contract C1.04 asks more, which is not here: `eq_eval` and `BitFold::new`. -/
def packedEq_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {kp kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {X : Disp}, X.tb = tb → X.cell = cell → X.off = off →
    ∀ (S : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (r : List E),
      SpecNamed (failStage (packedCalls kp ++ fillCalls kf)) (FewThreads X.T) (Kraken.label! Field.MultilinearPackedEq.entryLabel)
        (PackedEqPre rt S (calleeStack S0) σ X lines D r) (PackedEqPost rt S σ X lines D r)

theorem packedEq_spec_libc_eq : Deployment.C1.Target.packedEq_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.packedEq_named_libc := rfl

theorem packedEq_spec_libc_holds : Deployment.C1.Target.packedEq_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.packedEq_named_libc

/-- **C1.05: `mle_eval`.**

The row says: "Serial evaluation with the packed weights, fold and library contracts. It does not establish arbitrary callers' entry states."

The result is `mleValue table point`. For few threads and a table of `2 ^ |point|` words a stop is after an allocation of `evalCalls` failed. -/
def mleEval_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke → Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp →
    Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, evalStack (calleeStack S0) ≤ S →
    MleEvalSpecNamed (failStage (evalCalls ke kp kf)) rt S cell tb off

theorem mleEval_spec_libc_eq : Deployment.C1.Target.mleEval_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEval_named_libc := rfl

theorem mleEval_spec_libc_holds : Deployment.C1.Target.mleEval_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEval_named_libc

/-- **C1.06: `mle_eval_par`.**

The row says: "The evaluator supplies the correct result on normal return, under the stated placement, stack, allocator, TLS and DrainSpec premises.
The theorem allows a stop entry."

The result is `mleValue table point`, the table taken as zero past its end. For few threads and the sizes on which the code returns (`ParTakes`)
a stop is after an allocation of `evalParCalls` failed. These are the empty table (zero, with no assertion), a whole table of `2 ^ |point|` words
below `PAR_THRESHOLD = 4096` (through `mle_eval`, C1.05), and the sizes that the assertions take (`ParFits`): so a table of four words at a
point of two scalars, or an empty table at a point of at most two, that panics or stops elsewhere does not meet the end. The contract C1.06 asks
more, which is not here: that the reduction takes each live row once, and the claims' bounds and scratch from the real caller. -/
def mleEvalPar_spec_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {km kt kr ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km → Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt →
    Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke →
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, closedStack S0 ≤ S →
    MleEvalParSpecNamed (failStage (evalParCalls km ke kp kf)) rt S cell tb off

theorem mleEvalPar_spec_libc_eq : Deployment.C1.Target.mleEvalPar_spec_libc = type_of% @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_named_libc := rfl

theorem mleEvalPar_spec_libc_holds : Deployment.C1.Target.mleEvalPar_spec_libc := @ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_named_libc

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
