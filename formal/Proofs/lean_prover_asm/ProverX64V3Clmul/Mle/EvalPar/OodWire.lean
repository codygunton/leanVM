module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Proof
public import ProverAsm.Commit.X64.Ood.Spec

/-!
# `ood_sample`'s contract with `mle_eval_par`'s contract proved (x86-64)

`ood_spec` takes `mle_eval_par`'s contract as `hmle : MleEvalParSpec rt Sr cell tb off`. `mleEvalPar_spec`
proves exactly that statement (its conclusion, for the scratches whose first TLS block is `tb` and whose
`SCRATCH` offset is `off`), from the callees' contracts and the placed code of `mle_eval_par`, the trampoline
and the row evaluation. `ood_spec_par` composes them: `ood_sample`'s contract under the leaf contracts only,
with `Sr`, the call's stack, at least `stackNeed Sc`.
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
    (hPE : ∀ T pool wp w0 (sc : Scratches), PackedEqSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hFill : ∀ T pool wp w0 (sc : Scratches), FillTabSpec rt Sc (mleDisp T pool wp cell w0 sc))
    (hmal : MallocSpec rt Sc) (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc)
    (htls : TlsGetAddrSpec rt Sc tb)
    (hplt : Kraken.label! "__tls_get_addr@PLT" = Kraken.label! "__tls_get_addr")
    {St Sd Sw : Nat} (htlsT : TlsGetAddrSpec rt St tb) (hpltT : PltJmp "__tls_get_addr")
    (h24 : 24 ≤ St) (hSt : St + 152 ≤ Sd) (hd : DrainSpecRaceFree rt Sd cell off)
    (hSd : Sd + drainFrame ≤ Sc) (hwake : FutexWakeSpec Sw) (hSw : Sw ≤ Sc)
    (hS : stackNeed Sc ≤ Sr) (hSc : 160 ≤ Sc) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc :=
  ProverAsm.Commit.X64.Ood.ood_spec hp hS8 hSr hDS hsv
    (mleEvalPar_spec hpmp hpT hpE hEval hPE hFill hmal hpm hfree htls hplt htlsT hpltT h24 hSt hd hSd hwake
      hSw hS hSc) hDup hRS

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.ood_spec_par

end ProverX64V3Clmul.Mle.EvalPar
