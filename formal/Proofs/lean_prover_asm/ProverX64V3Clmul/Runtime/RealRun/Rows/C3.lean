module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# C3 on a record: the transcript's rows at a function's entry (C3.01, C3.03, C3.04, C3.05, C3.08)

Each is a contract's row (`Rows/Plain.lean`, C2.05): one stop `entry`, the placement as `placedP`, the callees' contracts as
`contract`, the stack `S` and the runtime `rt`, `σ` as `model`, and one premise per conjunct of the precondition.

`duplex(out = RDI, fs = RSI)`, `observe(fs = RDI, x = RSI)`, `add_scalar(ps = RDI, x = RSI)`, `add_root(ps = RDI, root = RSI)`,
`into_proof(out = RDI, ps = RSI)`. The sponge, the scalar and the `ProverState`'s `proof`, `openings`, heap are ghosts that the
theorem quantifies; the row chooses them by reading memory (`fsAtB`, `proverStateAtB`: not there yet).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **C3.01.** `duplex_spec`: `Placed FiatShamirStateDuplex.code k → DuplexSpec`. -/
def c301 : Row where
  id := "C3.01"
  thm := "Deployment.C3.Target.duplex_spec"
  stops := [entryStop ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code]
  premises := [
    placedP "Placed Transcript.FiatShamirStateDuplex.code k" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code,
    dfAt "entry" "DuplexPre sponge",
    stackAt "entry" "DuplexPre sponge" "duplexStack" duplexStack,
    needs "DuplexPre sponge: RcAt m.dmem (the round constants)" "rcAtB (Kinds.lean)",
    needs "DuplexPre sponge: FsAt m.dmem fs sponge (rsi, 240 bytes)" "fsAtB (the sponge's words)",
    mappedAt "entry" "DuplexPre sponge" "rdi" 24,
    needs "DuplexPre sponge: Disjoint [stackRegion, (rcAddr, rcSize), (fs, 240), (out, 24)]" "disjointB (Kinds.lean)"]

/-- **C3.03.** `observe_spec`: the placement and `DuplexSpec`, then `ObserveSpec`. -/
def c303 : Row where
  id := "C3.03"
  thm := "Deployment.C3.Target.observe_spec"
  stops := [entryStop ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code]
  premises := [
    placedP "Placed Transcript.FiatShamirStateObserve.code k" ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code,
    contract "DuplexSpec",
    dfAt "entry" "ObservePre sponge x",
    stackAt "entry" "ObservePre sponge x" "observeStack" observeStack,
    needs "ObservePre sponge x: RcAt m.dmem" "rcAtB (Kinds.lean)",
    needs "ObservePre sponge x: FsAt m.dmem fs sponge (rdi), sponge.ground = none" "fsAtB (the sponge's words)",
    needs "ObservePre sponge x: BytesAt m.dmem xa x.toBytes (rsi, 24 bytes: a canonical scalar)" "scalarAtB (the scalar's words)",
    needs "ObservePre sponge x: Disjoint [stackRegion, (rcAddr, rcSize), (fs, 240), (xa, 24)]" "disjointB (Kinds.lean)"]

/-- The conjuncts of `PsCallPre rt n σ ps sponge proof openings h extra`, `ps` the register `psReg`, at `entry`. -/
def psCallPre (pre psReg : String) : List Premise := [
  dfAt "entry" pre,
  rspModAt "entry" pre 16 8,
  needs s!"{pre}: RtPre rt n σ m" "rtPreB (σ from stop.live)",
  needs s!"{pre}: ProverStateAt σ m.dmem {psReg} sponge proof openings h" "proverStateAtB (the state's words, the heap's blocks)",
  needs s!"{pre}: Disjoint (stackRegion m n :: extra ++ (ps, psSize) :: h.blocks)" "disjointB (Kinds.lean)",
  needs s!"{pre}: NotOwned σ ((ps, psSize) :: extra)" "notOwnedB (σ from stop.live)",
  needs s!"{pre}: GotApart ps psSize" "gotApartB (Kinds.lean)"]

/-- **C3.04.** `add_scalar_spec`: the placement, `DuplexSpec` and `ReserveSpec rt S`, then `AddScalarSpec rt S`. -/
def c304 : Row where
  id := "C3.04"
  thm := "Deployment.C3.Target.add_scalar_spec"
  stops := [entryStop ProverX64V3Clmul.Transcript.ProverStateAddScalar.code]
  premises := [
    placedP "Placed Transcript.ProverStateAddScalar.code k" ProverX64V3Clmul.Transcript.ProverStateAddScalar.code,
    contract "DuplexSpec",
    contract "ReserveSpec rt S",
    model "n = addScalarStack S; rt, S, σ" "rt, S, σ: the model's runtime and stack, chosen"] ++
    psCallPre "AddScalarPre: PsCallPre" "rdi" ++ [
    needs "AddScalarPre: RcAt m.dmem" "rcAtB (Kinds.lean)",
    needs "AddScalarPre: sponge.ground = none" "fsAtB (the sponge's words)",
    needs "AddScalarPre: BytesAt m.dmem xa x.toBytes (rsi, 24 bytes)" "scalarAtB (the scalar's words)"]

/-- **C3.05.** `add_root_spec`: the placement, `DuplexSpec` and `ReserveSpec rt S`, then `AddRootSpec rt S`. -/
def c305 : Row where
  id := "C3.05"
  thm := "Deployment.C3.Target.add_root_spec"
  stops := [entryStop ProverX64V3Clmul.Transcript.ProverStateAddRoot.code]
  premises := [
    placedP "Placed Transcript.ProverStateAddRoot.code k" ProverX64V3Clmul.Transcript.ProverStateAddRoot.code,
    contract "DuplexSpec",
    contract "ReserveSpec rt S",
    model "n = addRootStack S; rt, S, σ" "rt, S, σ: the model's runtime and stack, chosen"] ++
    psCallPre "AddRootPre: PsCallPre" "rdi" ++ [
    needs "AddRootPre: RcAt m.dmem" "rcAtB (Kinds.lean)",
    needs "AddRootPre: sponge.ground = none" "fsAtB (the sponge's words)",
    needs "AddRootPre: BytesAt m.dmem ra (digestBytes root) (rsi, 32 bytes)" "digestAtB (the root's 32 bytes)"]

/-- **C3.08.** `intoProof_spec`: the placement, `ReserveSpec rt S` and `FreeSpec rt S`, then `IntoProofSpec rt S`. -/
def c308 : Row where
  id := "C3.08"
  thm := "Deployment.C3.Target.intoProof_spec"
  stops := [entryStop ProverX64V3Clmul.Transcript.ProverStateIntoProof.code]
  premises := [
    placedP "Placed Transcript.ProverStateIntoProof.code k" ProverX64V3Clmul.Transcript.ProverStateIntoProof.code,
    contract "ReserveSpec rt S",
    contract "FreeSpec rt S",
    model "n = intoProofStack S; rt, S, σ" "rt, S, σ: the model's runtime and stack, chosen"] ++
    psCallPre "IntoProofPre: PsCallPre at rsi" "rsi" ++ [
    mappedAt "entry" "IntoProofPre" "rdi" 24,
    needs "IntoProofPre: GotApart out 24 (rdi)" "gotApartB (Kinds.lean)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
