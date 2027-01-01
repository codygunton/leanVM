module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C3.06 on a record: the grind's search

The theorem (`Deployment.C3.Target.C306GrindSearch`) has no state premise: seven placements, `RuntimeContracts rt S0 Sw tb cell
off`, three stack bounds, `Grind.StaticsGot` (the statics apart from the GOT slots: a fact of the host's labels) and `¬ ThreadRo
(tb + addrOf inTaskDtpoffLabel)`. The two call sites and `GrindAllocSpec` are its conclusion.

**One stop**, for `tb` only: `site`: directive 3209 of `recursive_prover_with_prepared_basis` (the first grind call), the first
arrival. `tb` is the arriving thread's thread pointer (`fs_base`): the block of thread-local storage that `__tls_get_addr` gives
this thread (Kraken has no FS base; the record has it per thread).

**Ghosts.** `k kg kd kn kc kr kf`: the placements' directives on the record's host. `tb`: `fs_base` at `site`. `rt S0 Sw S cell
off`: of the model (the runtime and its stacks); the bounds `S0 + 80 ≤ S ≤ Sw`, `grindClaimStack ≤ S` are arithmetic on the
chosen values, not facts of the run.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def whirRecursiveSym : String := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with_prepared_basis"

/-- **C3.06.** -/
def c306 : Row where
  id := "C3.06"
  thm := "Deployment.C3.Target.C306GrindSearch"
  stops := [{ id := "grind_site", sym := some whirRecursiveSym, directive := some 3209 }]
  premises :=
    placedAt "Placed Whir.WhirRecursiveProverWithPreparedBasis.code k" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
      whirRecursiveSym "grind_site" ++
    placedAt "Placed Transcript.ProverStateGrind.code kg" ProverX64V3Clmul.Transcript.ProverStateGrind.code
      "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind" "grind_site" ++
    placedAt "Placed Transcript.FiatShamirStateDuplex.code kd" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
      "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex" "grind_site" ++
    placedAt "Placed Keccak.LanesFirstNonce.code kn" ProverX64V3Clmul.Keccak.LanesFirstNonce.code
      "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" "grind_site" ++
    placedAt "Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc"
      ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code
      "_RNCINvCsbEINLP2WzYj_8parallel10find_firstNCNCNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtBM_15FiatShamirState5grinds_00E0BM_"
      "grind_site" ++
    placedAt "Placed Runtime.ReserveFiatShamir.code kr" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
      "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"
      "grind_site" ++
    placedAt "Placed Runtime.FinishGrowFiatShamir.code kf" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
      "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"
      "grind_site" ++ [
    contract "RuntimeContracts rt S0 Sw tb cell off",
    model "S0 + 80 ≤ S, S ≤ Sw, grindClaimStack ≤ S" "the stacks of the model's runtime: chosen, not recorded",
    needs "Grind.StaticsGot: each static, and each of std's start statics, apart from the GOT slots" "staticsGotB on the host's labels",
    needs "¬ ThreadRo (tb + addrOf inTaskDtpoffLabel), tb = fs_base at site" "threadRoB on the host's labels, tb from the stop's thread"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
