module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirSampleQueriesOrdered
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSend
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0

/-!
# The open C3 statements of Wave 2 on a record (`drafts/targets/C3.lean`, `C3Live.lean`, `C3.sampling.lean`)

Nine rows: C3.02 (the announcement, and its input from the build), C3.03 (a stored grind challenge is drawn once; the Keccak
segment's draw), C3.07 (the reserve bound, the reserve's provenance, the callees' stops, the two WHIR handoffs, their provenance).

**Pattern**: a statement that starts at a directive `start` of a function and says `Pre m → Eventually … ⟨m, start⟩` is a row with a
stop at `start` and one premise per conjunct of `Pre`; the placements are `placedAt`; the callees' contracts, the runtime's, the
`SpecOrStop` hypotheses are `contract`; the stacks `S`, `Sr` and the runtime `rt σ` are `model` / `rtPreAt` (S = `libStack`).

**CONTRACTS per row** (premises over all states, to be read for "true for every state of the precondition"):
- C3.02 `C302InitAnnounce`: `MallocSpec rt Sr`, `ReallocSpec rt Sr`.
- C3.02 `C302InputFromBuild`: `DropTraceSpec rt Sd`.
- C3.03 `StoredChallengeDrawnOnce`: `MallocSpec rt Sm`.
- C3.03 `KeccakSegmentDraws`: `RuntimeContracts c.rt S0 Sw tb cell off` (TLS, drain, counters, libc, alloc, pool, Once).
- C3.07 `C307ReserveBound`, `C307ReserveProvenance`: `MallocSpec rt Sr`, `ReallocSpec rt Sr`.
- C3.07 `C307CalleeStops`: `SendSpecOrStopIn`, `AddScalarSpecOrStopIn`, `GrindSpecOrStopIn` (each with `grindGrowthStop`): a row of three contracts.
- C3.07 `C307GrindHandoff`: `ObserveSpec`, `C307CalleeStops`. `C307HandoffProvenance`: those plus `RuntimeContracts`, `C307ReserveProvenance`,
  `SendSpec`, `AddScalarSpec`, `GrindSpec`.

**Checks missing** (all `needs` here): `poolReadyB`, `tlsIndexB`, `rodataPreB`, `vtablesAtB`, `rodataSafeB`, `scratchPreB`, `panicFreeB`,
`sharedApartB`, `regionsB` on decoded regions, `initPreB` (`InitPre S iv pi m`: the IV's and public input's buffers), `at2656B`,
`rawVecAtB` / `blocksLiveB` (`ReservePreFor`), `callPreB` of `SampleQueries` / `SampleVec`, `keccakProveEntryB`, `sitePreB`,
`grindReadyB`, `polyPreB` (the two WHIR handoffs), `fsAtB`, `proverStateAtB` (a sponge and a proof decoded from memory).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The placements that the announcement takes. -/
def announcePlaced (stop : String) : List Premise :=
  placedAt "Placed Prove.CpuProveExecution.code k" ProverX64V3Clmul.Prove.CpuProveExecution.code
    (symOf ProverX64V3Clmul.Prove.CpuProveExecution.code) stop ++
  placedAt "Placed Transcript.FiatShamirStateDuplex.code kd" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
    (symOf ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) stop ++
  placedAt "Placed Runtime.ReserveFiatShamir.code kr" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
    (symOf ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) stop ++
  placedAt "Placed Runtime.FinishGrowFiatShamir.code kf" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
    (symOf ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) stop

/-- `ProveFrame rt S σ m`: the enclosing frame, the round constants, the runtime (`TranscriptAnnounce.lean`). -/
def proveFrame (stop pre : String) : List Premise := [
  rspModAt stop pre 16 0,
  rtPreAt stop pre,
  noWrapAt stop pre "rsp" 2888,
  mappedAt stop pre "rsp" 2888,
  needs s!"{pre}: ∀ i < 2888, ¬ σ.own (frameAt m i)" "notOwnedB (Regions.lean) at rsp, 2888 bytes",
  gotApartAt stop pre "rsp" 2888,
  { name := s!"{pre}: RcAt m.dmem (the round constants)", stops := [stop]
    check := fun c ↦ c.at stop fun s ↦ c.onHost fun h ↦
      letI : Host := h
      (verdictOf (rcAtB s) "the round constants are not at their label", "") },
  needs s!"{pre}: ∀ i < rcSize, ¬ σ.own (rcAddr + i); NoWrap rcAddr rcSize; Apart rcAddr rcSize (rsp - S) (S + 2888)"
    "notOwnedB and apartB on the host's rcAddr"]

/-- `ProveSizes logMem rows ρ m`: the frame's words at 2104, 2056 + 8 i and 136 (the ghosts are these words). -/
def proveSizes (stop pre : String) : Premise :=
  frameMappedAt stop s!"{pre}: ProveSizes logMem rows ρ m (ghosts read off)" [2104, 2056, 2064, 2072, 2080, 2088, 2096, 136]

/-- **C3.02, the announcement** (`C302InitAnnounce`): `prove_execution` from 2950 to 3267. -/
def c302 : Row where
  id := "C3.02"
  thm := "Deployment.C3.C302InitAnnounce"
  stops := [
    atD "start" ProverX64V3Clmul.Prove.CpuProveExecution.code 2950,
    afterD "fin" ProverX64V3Clmul.Prove.CpuProveExecution.code 3267 "start"]
  premises := announcePlaced "start" ++ [
    contract "MallocSpec rt Sr",
    contract "ReallocSpec rt Sr",
    model "duplexStack + 16 ≤ S, Sr + 96 ≤ S" "the stacks of the model: chosen"] ++
    [needs "StartPre.init: InitPre S iv digest m (the IV's and the public input's buffers, the constants)"
      "initPreB (TranscriptInit.lean: the IV bytes at the actual address, the public input's digest)"] ++
    proveFrame "start" "StartPre.base: ProveFrame" ++ [
    proveSizes "start" "ProveSizes",
    model "iv, digest: fiatShamirIv (bytecodeWords program), publicInputDigest pi" "the program and public input are the run's: decoded from RDI's input"]

/-- **C3.02, the input from the build** (`C302InputFromBuild`): 2656 to 2950. -/
def c302Input : Row where
  id := "C3.02:input"
  thm := "Deployment.C3.C302InputFromBuild"
  stops := [
    atD "drop" ProverX64V3Clmul.Prove.CpuProveExecution.code 2656,
    afterD "start" ProverX64V3Clmul.Prove.CpuProveExecution.code 2950 "drop"]
  premises :=
    placedAt "Placed Prove.CpuProveExecution.code k" ProverX64V3Clmul.Prove.CpuProveExecution.code
      (symOf ProverX64V3Clmul.Prove.CpuProveExecution.code) "drop" ++ [
    contract "DropTraceSpec rt Sd",
    model "Sd + 8 ≤ S" "the stacks of the model: chosen",
    needs "At2656 rt S σ T pool wp cell sc msg iv digest p len ip m (the build's return: the public input, the message, the pool)"
      "at2656B (EntryImage: the frame's words, the pool, the message's buffer)",
    proveSizes "drop" "ProveSizes"]

/-- **C3.03, a stored grinding challenge is drawn once** (`StoredChallengeDrawnOnce`): `sample_queries_ordered`'s entry. -/
def c303Stored : Row where
  id := "C3.03:stored"
  thm := "ProverFv.Drafts.C3Sampling.StoredChallengeDrawnOnce"
  stops := [entryStop ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered.code]
  premises :=
    placedAt "Placed Whir.WhirSampleQueriesOrdered.code kq" ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered.code
      (symOf ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered.code) "entry" ++
    placedAt "Placed Transcript.FiatShamirStateDuplex.code kd" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
      (symOf ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) "entry" ++ [
    contract "MallocSpec rt Sm",
    model "Sm + SampleQueries.frameSize ≤ N, duplexStack + SampleQueries.frameSize ≤ N" "the stacks of the model: chosen",
    needs "sp.ground = some c (the sponge's stored grinding challenge)" "fsAtB (the sponge at the ProverState: its ground word)",
    needs "SampleQueries.CallPre rt N σ sp pf os h D m (the ProverState, the position vector, count > 0, D = bits)" "sampleQueriesCallPreB (SampleQueries/Run.lean's CallPre, conjunct by conjunct)"]

/-- **C3.03, the Keccak prover's draw** (`KeccakSegmentDraws`): `Witness::prove`'s entry. -/
def c303Seg : Row where
  id := "C3.03:segment"
  thm := "ProverFv.Drafts.C3Sampling.KeccakSegmentDraws"
  stops := [entryStop ProverX64V3Clmul.KeccakGkr.WitnessProve.code]
  premises :=
    placedAt "Placed KeccakGkr.WitnessProve.code k" ProverX64V3Clmul.KeccakGkr.WitnessProve.code
      (symOf ProverX64V3Clmul.KeccakGkr.WitnessProve.code) "entry" ++
    placedAt "Placed Transcript.ProverStateSampleVec.code kv" ProverX64V3Clmul.Transcript.ProverStateSampleVec.code
      (symOf ProverX64V3Clmul.Transcript.ProverStateSampleVec.code) "entry" ++
    placedAt "Placed Transcript.FiatShamirStateDuplex.code kd" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
      (symOf ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) "entry" ++ [
    contract "RuntimeContracts c.rt S0 Sw tb cell off",
    model "S0 + SampleVec.frameSize ≤ c.S, duplexStack + SampleVec.frameSize ≤ c.S" "the stacks of the model: chosen",
    needs "KeccakGkr.Prove.Entry c (ProvePre: rsp16, gotApart, RtPre, the witness, the ProverState, the segment's size)"
      "keccakProveEntryB (conjunct by conjunct from Segment.lean's ProvePre; shared with C9.12)"]

/-- `ReservePreFor 1 1 false rt S σ h m`, conjunct by conjunct. -/
def reservePre (stop pre : String) : List Premise := [
  dfAt stop pre,
  rtPreAt stop pre,
  needs s!"{pre}: RawVecAt m.dmem rdi h (the Vec's capacity and pointer words at rdi)" "rawVecAtB (RawVec.lean's layout)",
  needs s!"{pre}: rsi ≤ h.cap" "rawVecAtB (cap) and the register rsi",
  needs s!"{pre}: BlocksLive σ m.dmem (h.block 1)" "blocksLiveB (stop.live)",
  needs s!"{pre}: Disjoint ((rdi, 16) :: stackRegion m S :: h.block 1)" "disjointB (Regions.lean)",
  notOwnedOffStackAt stop pre "rdi" 16,
  gotApartAt stop pre "rdi" 16]

/-- **C3.07, the reserve bound** (`C307ReserveBound`): `do_reserve_and_handle`'s entry. -/
def c307Bound : Row where
  id := "C3.07:bound"
  thm := "Deployment.C3.C307ReserveBound"
  stops := [entryStop ProverX64V3Clmul.Runtime.ReserveFiatShamir.code]
  premises :=
    placedAt "Placed Runtime.ReserveFiatShamir.code k" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) "entry" ++
    placedAt "Placed Runtime.FinishGrowFiatShamir.code kf" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) "entry" ++ [
    contract "MallocSpec rt Sr",
    contract "ReallocSpec rt Sr",
    model "Sr + 80 ≤ S" "the stacks of the model: chosen"] ++
    reservePre "entry" "ReservePreFor 1 1 false" ++ [
    needs "max 8 (max (2 * h.cap) (rsi + rdx)) < 2^63" "rawVecAtB (cap) with the registers rsi, rdx"]

/-- **C3.07, the reserve's provenance** (`C307ReserveProvenance`): the same entry, the failure arms of the conclusion. -/
def c307Provenance : Row where
  id := "C3.07:provenance"
  thm := "Deployment.C3.C307ReserveProvenance"
  stops := [entryStop ProverX64V3Clmul.Runtime.ReserveFiatShamir.code]
  premises :=
    placedAt "Placed Runtime.ReserveFiatShamir.code kr" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) "entry" ++
    placedAt "Placed Runtime.FinishGrowFiatShamir.code kf" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) "entry" ++ [
    contract "MallocSpec rt Sr",
    contract "ReallocSpec rt Sr",
    model "Sr + 80 ≤ S" "the stacks of the model: chosen"] ++
    reservePre "entry" "ReservePreFor 1 1 false"

/-- **C3.07, the callees' stops** (`C307CalleeStops`): no state; three contracts. -/
def c307Stops : Row where
  id := "C3.07:calleeStops"
  thm := "Deployment.C3.C307CalleeStops"
  stops := []
  premises := [
    contract "∀ σ sp bytes openings h bs, SpecOrStopIn grindGrowthStop sendLabel (SendPre …) (SendPost …)",
    contract "∀ σ sp bytes openings h x, SpecOrStopIn grindGrowthStop addScalarSym (AddScalarPre …) (AddScalarPost …)",
    contract "∀ σ T p wp sc sp bytes openings h, sc.tbs 0 = tb → sc.off = off → SpecOrStopIn grindGrowthStop grindSym (GrindPre …) (GrindPost …)"]

/-- The two WHIR handoff cuts: 3193 (the grind's site) and 7687 (the polynomial's). -/
def whirHandoffStops : List StopReq := [
  atD "site" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 3193,
  atD "poly" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 7687]

/-- **C3.07, the grind handoff** (`C307GrindHandoff`): two cuts of `recursive_prover_with_prepared_basis`. -/
def c307Handoff : Row where
  id := "C3.07:handoff"
  thm := "Deployment.C3.C307GrindHandoff"
  stops := whirHandoffStops
  premises :=
    placedAt "Placed Whir.WhirRecursiveProverWithPreparedBasis.code k"
      ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
      (symOf ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code) "site" ++ [
    contract "ObserveSpec",
    contract "C307CalleeStops rt (S - 8) Sa Sg tb cell off",
    model "sc.tbs 0 = tb, sc.off = off, S ≤ grindStack Sg + 8, observeStack + 16 ≤ S, addScalarStack Sa + 8 ≤ S"
      "the scratches and the stacks: tb is fs_base at site, off is dtpoff(SCRATCH), the rest chosen",
    needs "site: SitePre rt S σ sp proof openings h x ps m (the observe's scalar, the ProverState)" "sitePreB (ObserveSite: conjunct by conjunct)",
    needs "site: GrindReady rt Sg tb cell σ T p wp sc sp proof openings h ps whirSite.frame m" "grindReadyB (the pool, the TLS, the scratches, the frame)",
    needs "poly: PolyPre rt S Sg tb cell σ T p wp sc sp proof openings h xs ps m" "polyPreB (GrindPoly: conjunct by conjunct)"]

/-- **C3.07, the handoffs' provenance** (`C307HandoffProvenance`): the same two cuts, the reserve's failure arms. -/
def c307HandoffProv : Row where
  id := "C3.07:handoffProvenance"
  thm := "Deployment.C3.C307HandoffProvenance"
  stops := whirHandoffStops
  premises :=
    placedAt "Placed Whir.WhirRecursiveProverWithPreparedBasis.code k"
      ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
      (symOf ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code) "site" ++
    placedAt "Placed Runtime.ReserveFiatShamir.code kr" ProverX64V3Clmul.Runtime.ReserveFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) "site" ++
    placedAt "Placed Runtime.FinishGrowFiatShamir.code kf" ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code
      (symOf ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) "site" ++
    placedAt "Placed Transcript.ProverStateSend.code ks" ProverX64V3Clmul.Transcript.ProverStateSend.code
      (symOf ProverX64V3Clmul.Transcript.ProverStateSend.code) "site" ++
    placedAt "Placed Transcript.ProverStateAddScalar.code ka" ProverX64V3Clmul.Transcript.ProverStateAddScalar.code
      (symOf ProverX64V3Clmul.Transcript.ProverStateAddScalar.code) "site" ++
    placedAt "Placed Transcript.ProverStateGrind.code kg" ProverX64V3Clmul.Transcript.ProverStateGrind.code
      (symOf ProverX64V3Clmul.Transcript.ProverStateGrind.code) "site" ++
    placedAt "Placed Transcript.FiatShamirStateObserve.code ko" ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code
      (symOf ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code) "site" ++
    placedAt "Placed Transcript.FiatShamirStateDuplex.code kd" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code
      (symOf ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) "site" ++
    placedAt "Placed Keccak.LanesFirstNonce.code kn" ProverX64V3Clmul.Keccak.LanesFirstNonce.code
      (symOf ProverX64V3Clmul.Keccak.LanesFirstNonce.code) "site" ++
    placedAt "Placed Transcript.FiatShamirProverFiatShamirStateClosure0.code kc"
      ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code
      (symOf ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code) "site" ++ [
    contract "RuntimeContracts rt Sr Sw tb cell off",
    contract "C307ReserveProvenance",
    contract "ObserveSpec",
    contract "SendSpec rt (S - 8)",
    contract "AddScalarSpec rt Sa",
    contract "GrindSpec rt Sg tb cell off",
    model "Sr + 80 ≤ Sg, Sg ≤ Sw, grindClaimStack ≤ Sg, sc.tbs 0 = tb, sc.off = off, S ≤ grindStack Sg + 8" "the stacks and scratches of the model",
    needs "Grind.StaticsGot" "staticsGotB (State.lean)",
    needs "¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)" "threadRoOffB (State.lean) on the host's labels, tb = fs_base",
    needs "site: SitePre …, GrindReady … (as C3.07:handoff)" "sitePreB, grindReadyB",
    needs "poly: PolyPre … (as C3.07:handoff)" "polyPreB"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
