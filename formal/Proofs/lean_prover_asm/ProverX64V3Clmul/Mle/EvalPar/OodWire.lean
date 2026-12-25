module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverAsm.Commit.X64.Ood.Spec

/-!
# `ood_sample`'s contract with `mle_eval_par`'s contract proved (x86-64)

`ood_spec` takes `mle_eval_par`'s contract as `hmle : MleEvalParSpec rt Sr cell tb off`. `mleEvalPar_spec`
proves exactly that statement (its conclusion, for the scratches whose first TLS block is `tb` and whose
`SCRATCH` offset is `off`), from the callees' contracts and the placed code of `mle_eval_par`, the trampoline
and the row evaluation. `ood_spec_par` composes them: `ood_sample`'s contract under the leaf contracts only,
with `Sr`, the call's stack, at least `stackNeed Sc`. `ood_spec_closed` takes `mleEvalPar_spec_placed`
instead: the placements, the runtime's contracts, and the three other callees' contracts (`sample_vec`,
`duplex`, `do_reserve_and_handle`), with `Sr` at least `closedStack S0`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (SampleVecSpec DuplexSpec ReserveSpec duplexStack)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (mleDisp FillTabSpec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec)

public section

variable [Host] {k km kt kE : Nat}

/-- **`ood_sample`'s contract** (`OodSpec`), with `mle_eval_par` discharged by `mleEvalPar_spec` (the
placed `mle_eval_par` at `km`, the trampoline at `kt`, the row evaluation at `kE`) in place of `hmle`. -/
theorem ood_spec_par
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpmp : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) {rt : Runtime} {S Sr Sc : Nat}
    {cell tb : BitVec 64} {off : Nat}
    (hS8 : 8 ≤ S) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S)
    (hsv : SampleVecSpec rt Sr) (hDup : DuplexSpec) (hRS : ReserveSpec rt Sr)
    (hEval : MleEvalSpec rt Sr cell tb off)
    (hPE : ∀ T pool wp w0 (sc : Scratches), sc.tbs 0 = tb → sc.off = off →
      PackedEqSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hFill : ∀ T pool wp w0 (sc : Scratches), sc.tbs 0 = tb → sc.off = off →
      FillTabSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hmal : MallocSpec rt Sc) (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    {St Sd Sw : Nat} (htlsT : TlsGetAddrSpec rt St tb)
    (h24 : 24 ≤ St) (hSt : St + 152 ≤ Sd) (hd : DrainSpecRaceFree rt Sd cell off)
    (hSd : Sd + drainFrame ≤ Sc) (hwake : FutexWakeSpec Sw) (hSw : Sw ≤ Sc)
    (hS : stackNeed Sc ≤ Sr) (hSc : 160 ≤ Sc) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc :=
  ProverAsm.Commit.X64.Ood.ood_spec hp hS8 hSr hDS hsv
    (mleEvalPar_spec hpmp hpT hpE hEval hPE hFill hmal hpm hfree htls hplt htlsT h24 hSt hd hSd hwake
      hSw hS hSc) hDup hRS

/-- **`ood_sample`'s contract** (`OodSpec`), with `mle_eval_par` and all it runs discharged by
`mleEvalPar_spec_placed`: the contracts left are `sample_vec`'s, `duplex`'s and `do_reserve_and_handle`'s. -/
theorem ood_spec_closed {ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj) (hdk : DfKept) {rt : Runtime}
    {S0 Sw S Sr : Nat} {tb cell : BitVec 64} {off : Nat} (hrt : RuntimeContracts rt S0 Sw tb cell off)
    (hSw : claimStack S0 ≤ Sw) (hcl : closedStack S0 ≤ Sr) (hSr : Sr + 8 ≤ S) (hDS : duplexStack + 8 ≤ S)
    (hsv : SampleVecSpec rt Sr) (hDup : DuplexSpec) (hRS : ReserveSpec rt Sr) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc :=
  ProverAsm.Commit.X64.Ood.ood_spec hp (by omega) hSr hDS hsv
    (mleEvalPar_spec_placed hpm hpt hpr hpe hpp hpl hpf hpd hpj hdk hrt hSw hcl) hDup hRS

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.ood_spec_par
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.ood_spec_closed

end ProverX64V3Clmul.Mle.EvalPar
