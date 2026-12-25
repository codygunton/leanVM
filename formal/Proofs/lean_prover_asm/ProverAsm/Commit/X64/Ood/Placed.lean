module

public import ProverAsm.Commit.X64.Ood.Spec
public import ProverAsm.Transcript.X64Tier.Callees
public import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverAsm.Heavy

/-!
# `ood_sample`'s contract from the placed code and the runtime's contracts

`ood_spec` takes its callees' contracts as hypotheses. `ood_spec_placed` takes them from the end statements'
`RuntimeContracts` and the callees' placed code: `sample_vec` (`sampleVec_spec_of_runtime`: `malloc` and `duplex`),
`duplex` (`duplex_spec`), `do_reserve_and_handle` (`reserve_of_runtime`: `malloc` and `realloc`) and `mle_eval_par`
with all it runs (`mleEvalPar_spec_placed`). What stays a hypothesis: the placements, and the stack bounds,
`claimStack S0 ≤ Sw` among them (a worker's stack holds a claim of `mle_eval_par`'s job).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget mleEvalPar_spec_placed)

public section

/-- **`ood_sample`'s contract** at `prove_execution`'s site, on the placed code of the fragment (`k`) and its
callees: `sample_vec` (`kv`), `duplex` (`kx`), `do_reserve_and_handle` (`kg`) and its `finish_grow` (`kh`),
`mle_eval_par` (`km`), its rows' trampoline (`kt`) and row evaluation (`kr`), `mle_eval` (`ke`), `packed_eq` (`kp`),
`fold_ladder` (`kl`), `fill_eq_table` (`kf`) with its trampoline (`kj`), `fill_eq_doubling` (`kd`); under the runtime's
contracts at the budget `S0`. Each callee has `Sr` bytes of stack, enough for `mle_eval_par` and for `sample_vec`'s
frame above `duplex`'s stack, and the fragment `8` more for their return address. -/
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
  have hb : S0 + frameSize ≤ Sr := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := closed_budget S0
    simp only [frameSize]
    omega
  exact ood_spec hp (by omega) hSr (by omega)
    (ProverAsm.Transcript.X64Tier.Callees.sampleVec_spec_of_runtime hpv hpx hC hb hSd)
    (mleEvalPar_spec_placed hpm hpt hpr hpe hpp hpl hpf hpd hpj hC hSw hS0)
    (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx)
    (ProverAsm.Transcript.X64Tier.Callees.reserve_of_runtime hpg hph hC (by simp only [frameSize] at hb; omega))

end

#guard_axioms ood_spec_placed

end ProverAsm.Commit.X64.Ood
