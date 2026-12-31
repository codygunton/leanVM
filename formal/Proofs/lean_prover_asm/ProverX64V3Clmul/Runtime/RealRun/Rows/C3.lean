module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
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
theorem quantifies; the row chooses them by reading memory (`fsOf`, the scalar's three words, the root's four words, `psOf`
with `proverStateAtB`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.TranscriptTier LeanVM.Parameters

@[expose] public section

@[nospecialize, noinline] def rcAtL (L : Kraken.Labels) (s : Stop) : Bool := @rcAtB L s

/-- `Disjoint [stackRegion m n, (rcAddr, rcSize), (fs, 240), (b, len)]`, `fs` and `b` registers. -/
@[nospecialize, noinline] def rcFsDisjointL (L : Kraken.Labels) (s : Stop) (n : Nat) (fs b : String) (len : Nat) : Bool :=
  disjointB [(s.reg .rsp - BitVec.ofNat 64 n, n + 8), (@ProverAsm.Statement.TranscriptTier.rcAddr L, ProverAsm.Statement.TranscriptTier.rcSize), (reg64 s fs, 240), (reg64 s b, len)]

/-- `RcAt m.dmem`. -/
def rcAtP (pre : String) : Premise :=
  { name := s!"{pre}: RcAt m.dmem (the round constants)", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ (verdictOf (rcAtL (labelsOnce h) s) "", "") }

/-- `Disjoint [stackRegion m n, (rcAddr, rcSize), (fs, 240), (b, len)]`. -/
def rcFsDisjointP (pre : String) (n : Nat) (fs b : String) (len : Nat) : Premise :=
  { name := s!"{pre}: Disjoint [stackRegion m {n}, (rcAddr, rcSize), ({fs}, 240), ({b}, {len})]", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦
      (verdictOf (rcFsDisjointL (labelsOnce h) s n fs b len) (showRegs s ["rsp", fs, b]), "") }

/-- `FsAt m.dmem fs sponge`, `fs` the register `r`, the sponge read off its bytes (`fsOf`); with `noGround`, also
`sponge.ground = none`. -/
def fsAtP (pre r : String) (noGround : Bool) : Premise :=
  { name := s!"{pre}: FsAt m.dmem {r} sponge" ++ (if noGround then ", sponge.ground = none" else ""), stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦
      let sp := fsOf s (reg64 s r)
      (verdictOf (fsAtB s (reg64 s r) && (!noGround || sp.ground.isNone)) (showRegs s [r]),
        s!"sponge: {sp.pending.length} scalars waiting, ground {sp.ground.isSome}") }

/-- **C3.01.** `duplex_spec`: `Placed FiatShamirStateDuplex.code k → DuplexSpec`. At the second arrival: the first is the
sponge's seeding (`spongeSeedWith`), whose state is the seed's input, not a sponge's (`FsAt` fails there). -/
def c301 : Row where
  id := "C3.01"
  thm := "Deployment.C3.Target.duplex_spec"
  stops := [{ entryStop ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code with nth := 2 }]
  premises := [
    placedP "Placed Transcript.FiatShamirStateDuplex.code k" ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code,
    dfAt "entry" "DuplexPre sponge",
    stackAt "entry" "DuplexPre sponge" "duplexStack" duplexStack,
    rcAtP "DuplexPre sponge",
    fsAtP "DuplexPre sponge" "rsi" false,
    mappedAt "entry" "DuplexPre sponge" "rdi" 24,
    rcFsDisjointP "DuplexPre sponge" duplexStack "rsi" "rdi" 24]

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
    rcAtP "ObservePre sponge x",
    fsAtP "ObservePre sponge x" "rdi" true,
    onStop "entry" "ObservePre sponge x: BytesAt m.dmem xa x.toBytes (xa = rsi, x its three words)" ["rsi"] fun s ↦
      let xa := reg64 s "rsi"
      bytesB s xa (E.ofLimbs (K.ofLane (wordOf s xa 0)) (K.ofLane (wordOf s xa 1)) (K.ofLane (wordOf s xa 2))).toBytes,
    rcFsDisjointP "ObservePre sponge x" observeStack "rdi" "rsi" 24]

/-- `ProverStateAt σ m.dmem ps sponge proof openings h`, `ps` the register `r`, the ghosts read off the memory (`psOf`),
`σ` the runtime's state chosen at the stop (`Stop.σ`). -/
def proverStateAtP (pre r : String) : Premise :=
  { name := s!"{pre}: ProverStateAt σ m.dmem {r} sponge proof openings h", stops := ["entry"]
    check := fun c ↦ c.at "entry" fun s ↦
      let a := reg64 s r
      (verdictOf (proverStateAtB c.rcd s a) (showRegs s [r]),
        match psOf s a with
        | some v => s!"proof: {v.proof.length} bytes, openings: {v.openings.length}; σ from stop.live"
        | none => "the Vecs' lengths are beyond their bounds") }

/-- The scalar at the register `r`: its three words. -/
def scalarAtP (pre r : String) : Premise :=
  onStop "entry" s!"{pre}: BytesAt m.dmem xa x.toBytes (xa = {r}, x its three words)" [r] fun s ↦
    let xa := reg64 s r
    bytesB s xa (E.ofLimbs (K.ofLane (wordOf s xa 0)) (K.ofLane (wordOf s xa 1)) (K.ofLane (wordOf s xa 2))).toBytes

/-- `sponge.ground = none`, the sponge the `ProverState` at the register `r` holds (`fsOf`). -/
def noGroundP (pre r : String) : Premise :=
  onStop "entry" s!"{pre}: sponge.ground = none" [r] fun s ↦ (fsOf s (reg64 s r)).ground.isNone

/-- The conjuncts of `PsCallPre rt n σ ps sponge proof openings h extra`, `ps` the register `psReg`, at `entry`. -/
def psCallPre (pre psReg : String) : List Premise := [
  dfAt "entry" pre,
  rspModAt "entry" pre 16 8,
  needs s!"{pre}: RtPre rt n σ m" "rtPreB with the row's n (n is the model's stack: chosen)",
  proverStateAtP pre psReg,
  needs s!"{pre}: Disjoint (stackRegion m n :: extra ++ (ps, psSize) :: h.blocks)" "disjointB with the row's n and extra",
  needs s!"{pre}: NotOwned σ ((ps, psSize) :: extra)" "notOwnedB with the row's extra",
  gotApartAt "entry" pre psReg psSize]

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
    rcAtP "AddScalarPre",
    noGroundP "AddScalarPre" "rdi",
    scalarAtP "AddScalarPre" "rsi"]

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
    rcAtP "AddRootPre",
    noGroundP "AddRootPre" "rdi",
    onStop "entry" "AddRootPre: BytesAt m.dmem ra (digestBytes root) (ra = rsi, root its four words)" ["rsi"] fun s ↦
      let ra := reg64 s "rsi"
      bytesB s ra (LeanVM.Protocol.KeccakHash.digestBytes #v[wordOf s ra 0, wordOf s ra 1, wordOf s ra 2, wordOf s ra 3])]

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
    gotApartAt "entry" "IntoProofPre" "rdi" 24]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
