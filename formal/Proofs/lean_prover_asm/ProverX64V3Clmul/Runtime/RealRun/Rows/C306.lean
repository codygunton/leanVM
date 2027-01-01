module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverX64V3Clmul.Runtime.RealRun.State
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
(tb + addrOf inTaskDtpoffLabel)`. The two call sites and `GrindSpec` are its conclusion.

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
    placedAt "Placed" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
      whirRecursiveSym "grind_site" ++
    placedAt "Placed#2" ProverX64V3Clmul.Transcript.ProverStateGrind.code
      "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind" "grind_site" ++
    placedAt "Placed#3" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
      "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex" "grind_site" ++
    placedAt "Placed#4" ProverX64V3Clmul.Keccak.LanesFirstNonce.code
      "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" "grind_site" ++
    placedAt "Placed#5"
      ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code
      "_RNCINvCsbEINLP2WzYj_8parallel10find_firstNCNCNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtBM_15FiatShamirState5grinds_00E0BM_"
      "grind_site" ++
    placedAt "Placed#6" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
      "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"
      "grind_site" ++
    placedAt "Placed#7" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
      "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul"
      "grind_site" ++ contractsOf "RuntimeContracts" ++ [
    model "RuntimeContracts.Contracts.RuntimeFits" "free: rt.budget and S0, the model's stacks: chosen, no run fixes them",
    eqCellK "RuntimeContracts.Contracts.eq_cell",
    model "le" "free: S0, S, the stacks of the model's runtime: chosen, not recorded",
    model "le#2" "free: S, Sw, the stacks of the model's runtime: chosen, not recorded",
    model "le#3" "free: S, the stack of the model's runtime: chosen; grindClaimStack is a constant of the model",
    atHost "grind_site" "StaticsGot" (fun h _ ↦ letI : Host := h; staticsGotB) (fun _ _ ↦ "a static overlaps a GOT slot (staticsGotB)"),
    needs "not_ThreadRo" "threadRoB on the host's labels, tb := fs_base of the stop's thread",
    model "c1:mem" "free: i, a variable of the conclusion c1 (the grind call at each directive in [3209, 7697])"] ++
    ["tbs", "off"].map (fun k ↦ model s!"c3:{k}" "a premise of the conclusion c3, grind's contract over all states: no run decides it") ++
    (["PsCallPre", "RcAt", "TablesAt", "forall", "ground", "NoPanics", "PoolReady", "forall#2", "NoWrap", "NoWrap#2", "NoWrap#3", "ScratchPre",
      "VtableSlotAt", "Mapped", "NoWrap#4", "WordAt", "WordAt#2", "not_PoolReads", "GotApart", "RegionsApart", "RodataSafe", "forall#3", "forall#4",
      "StartReady", "forall#5", "forall#6"].map fun k ↦
      model s!"c3:pre.GrindPre.{k}" "a premise of the conclusion c3, grind's contract over all states: no run decides it")

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
