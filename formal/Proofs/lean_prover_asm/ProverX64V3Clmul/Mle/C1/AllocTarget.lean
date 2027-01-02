import ProverX64V3Clmul.Mle.EvalPar.Named
import ProverAsm.Heavy

/-!
# C1.05 and C1.06, the return: `mle_eval` and `mle_eval_par` return, or one of their allocations failed

The two statements are C1.05's and C1.06's (`EvalTarget.lean`) for the sizes that the code's assertions take and few threads: the run's stop is
named (`StageStop`), and no other stop entry is an end.

**Who gives the two premises on the sizes** at the real call of `mle_eval_par`, in `ood_sample`: see `entry_ood` (`OodTarget.lean`).
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul.Mle ProverX64V3Clmul.Mle.EvalPar
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.MleEval (evalStack)

/-- **C1.05, `mle_eval` returns**, for few threads (`FewThreads`) and a table of `2 ^ |point|` words: the call returns with the value, or is at
`raw_vec::handle_error` after an allocation of `evalCalls` failed in its run. -/
def mleEval_alloc_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke → Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp →
    Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl → Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd → Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 →
    MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 → TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" →
    DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, evalStack (calleeStack S0) ≤ S →
    ∀ σ T pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off → FewThreads T → table.length = 2 ^ point.length →
      ∀ m, MleEvalPre rt S σ T pool wp cell sc table point m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
          MleEvalParPost rt S σ T pool wp cell sc table point m st.data) ∨
          StageStop (failStage (evalCalls ke kp kf)) ⟨m, Kraken.label! mleEvalLabel⟩ st) ⟨m, Kraken.label! mleEvalLabel⟩

theorem mleEval_alloc_libc_holds : Deployment.C1.Target.mleEval_alloc_libc :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 _ hS σ T pool wp sc table point htb hoff hT hl m hm ↦
    (mleEval_named_libc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hS σ T pool wp sc table point htb hoff m hm).mono
      fun _ h ↦ h.imp_right fun h ↦ h.named ⟨hT, hl⟩

/-- **C1.06, `mle_eval_par` returns**, for few threads (`FewThreads`) and sizes that the code's assertions take (`ParFits`): the call returns
with the value, or is at `raw_vec::handle_error` after an allocation of `evalParCalls` failed in its run. -/
def mleEvalPar_alloc_libc : Prop :=
  ∀ [Host] {rt : Runtime} {S0 : Nat} {tb cell : BitVec 64} {off : Nat} {km kt kr ke kp kl kf kd kj : Nat},
    Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km → Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt →
    Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr → Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke →
    Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp → Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl →
    Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf → Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd →
    Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj → rt.budget ≤ S0 → MallocSpec rt S0 → PosixMemalignSpec rt S0 → FreeSpec rt S0 →
    TlsGetAddrSpec rt S0 tb → PltJmp "__tls_get_addr" → DrainSpec rt (claimStack S0) cell off → ∀ {S : Nat}, closedStack S0 ≤ S →
    ∀ σ T pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off → FewThreads T → ParFits table.length point.length →
      ∀ m, MleEvalParPre rt S σ T pool wp cell sc table point m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
          MleEvalParPost rt S σ T pool wp cell sc table point m st.data) ∨
          StageStop (failStage (evalParCalls km ke kp kf)) ⟨m, Kraken.label! mleEvalParLabel⟩ st) ⟨m, Kraken.label! mleEvalParLabel⟩

theorem mleEvalPar_alloc_libc_holds : Deployment.C1.Target.mleEvalPar_alloc_libc :=
  fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ hS σ T pool wp sc table point htb hoff hT hl m hm ↦
    (mleEvalPar_named_libc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hS σ T pool wp sc table point htb hoff m hm).mono
      fun _ h ↦ h.imp_right fun h ↦ h.named ⟨hT, hl.takes⟩

/-- **C1.05 and C1.06, both evaluators return.** The row of the work plan names one text for the two statements above. -/
def evaluatorsReturn : Prop := Deployment.C1.Target.mleEval_alloc_libc ∧ Deployment.C1.Target.mleEvalPar_alloc_libc

theorem evaluatorsReturn_holds : Deployment.C1.Target.evaluatorsReturn := ⟨Deployment.C1.Target.mleEval_alloc_libc_holds, Deployment.C1.Target.mleEvalPar_alloc_libc_holds⟩

end

#guard_axioms mleEval_alloc_libc_holds
#guard_axioms mleEvalPar_alloc_libc_holds
#guard_axioms evaluatorsReturn_holds

end Deployment.C1.Target
