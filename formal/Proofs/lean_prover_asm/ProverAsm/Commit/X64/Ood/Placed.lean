module

public import ProverAsm.Commit.X64.Ood.Spec
public import ProverAsm.Transcript.X64Tier.Callees
public import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# `ood_sample`'s contract from the placed code and the runtime's contracts

`ood_run` takes its callees' contracts as hypotheses. `ood_run_libc` proves them from the callees' placed code
and the runtime's contracts that they use: `sample_vec` (`sampleVec_spec`: `malloc` and `duplex`), `duplex`
(`duplex_spec`), `do_reserve_and_handle` (`reserve_grow_spec`: `malloc` and `realloc`) and `mle_eval_par` with all it
runs (`mleEvalPar_alloc_libc`). What stays a hypothesis: the placements, those contracts and the stack bounds.
`ood_spec_libc` is `ood_run_libc` with the trusted postcondition (`OodSpec`). `ood_spec_placed` takes the contracts from
the end statements' `RuntimeContracts`, with `claimStack S0 ≤ Sw` (a worker's stack holds a claim of `mle_eval_par`'s
job).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget mleEvalPar_alloc_libc)

public section

/-- **`ood_sample`'s run**, `OodSpec` with `OodEnd`, at `prove_execution`'s site, on the placed code of the fragment
(`k`) and its callees: `sample_vec` (`kv`), `duplex` (`kx`), `do_reserve_and_handle` (`kg`) and its `finish_grow`
(`kh`), `mle_eval_par` (`km`), its rows' trampoline (`kt`) and row evaluation (`kr`), `mle_eval` (`ke`), `packed_eq`
(`kp`), `fold_ladder` (`kl`), `fill_eq_table` (`kf`) with its trampoline (`kj`), `fill_eq_doubling` (`kd`); under the
contracts of `malloc`, `posix_memalign`, `realloc`, `free` and `__tls_get_addr` at the budget `S0`, and `drain`'s at a
claim's. Each callee has `Sr` bytes of stack, enough for `mle_eval_par` and for `sample_vec`'s frame above `duplex`'s
stack, and the fragment `8` more for their return address. -/
theorem ood_run_libc [Host] {k kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {rt : Runtime} {S0 S Sr : Nat} {tb cell : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) :
    ∀ σ T pool wp (sc : Scratches) sponge proof buf cap0 stack, sc.tbs 0 = tb → sc.off = off →
      ∀ m, OodPre rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m →
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3748) ∧
          OodEnd rt S σ T pool wp cell sc sponge proof buf cap0 stack m st.data) ∨
          AllocStopIf (proof.length < 2 ^ 61 ∧ FewThreads T ∧
            ProverAsm.Contract.Commit.MleEvalPar.ParFits stack.length (proveOodLoc.logN m)) st)
          ⟨m, Host.addrOf (k + 3677)⟩ := by
  have hb : S0 + frameSize ≤ Sr := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := closed_budget S0
    simp only [frameSize]
    omega
  exact ood_run hp (by omega) hSr (by omega)
    (ProverAsm.Transcript.X64Tier.SampleVec.sampleVec_spec hpv hmal (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx) hb hSd)
    (mleEvalPar_alloc_libc hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hpma hfree htls hplt hdr hS0)
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx)
    (ProverAsm.Runtime.X64.ReserveFs.reserve_grow_spec hpg hph hmal hrea (by simp only [frameSize] at hb; omega))

/-- **`ood_sample`'s contract** (`OodSpec`) from the placed code, from `ood_run_libc`. -/
theorem ood_spec_libc [Host] {k kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {rt : Runtime} {S0 S Sr : Nat} {tb cell : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc :=
  fun σ T pool wp sc sponge proof buf cap0 stack htb hoff m h =>
    (ood_run_libc hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls hplt hdr hS0
      hSd hSr σ T pool wp sc sponge proof buf cap0 stack htb hoff m h).mono fun _ h =>
        h.imp (fun h => ⟨h.1, h.2.post⟩) fun h => h.1

/-- `ood_sample`'s contract from the end statements' bundle (`RuntimeContracts`): `ood_spec_libc`, with the workers'
stack `Sw` holding a claim. -/
theorem ood_spec_placed [Host] {k kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {rt : Runtime} {S0 Sw S Sr : Nat} {tb cell : BitVec 64} {off : Nat}
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc := by
  obtain ⟨-, -, h0d, -⟩ := closed_budget S0
  obtain ⟨hfit, -, -, -, -, -, hmal, -, hrea, hpma, hfree, -, htls, hplt, -⟩ := hC.1
  exact ood_spec_libc hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit.1 hmal hrea hpma hfree htls hplt
    (hC.2.1 _ h0d hSw) hS0 hSd hSr

end

#guard_axioms ood_run_libc
#guard_axioms ood_spec_libc
#guard_axioms ood_spec_placed

end ProverAsm.Commit.X64.Ood
