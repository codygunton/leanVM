module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The open C4 statements of Wave 2 on a record (`drafts/targets/C4.lean`)

Seven rows: C4.04 (`FirstData`), C4.06 (`DeepAndHandOver`), C4.07 (`KeepWindowReturn`), C4.08 (`SelectedRowsBody`, `L0RowsHandoff`
as `RowsPreAtL0`, `SelectedRowsAtL0`).

Stops: `transform`'s entry (C4.04, C4.06's `c.m0`), its directive 842 (`c842`, C4.06's `mid`), `prove_execution`'s call at 3567 and
`transform`'s entry after it (C4.07), `additive_ntt::rows`' entry (C4.08 body), `recursive_prover_with_prepared_basis`'s directive
3283 (C4.08 handoff, producer and composition).

**CONTRACTS per row**:
- C4.04 `FirstData`: `Call.Parts` (the placed transform, the transpose closure, its jobs, `MallocSpec`/`ReallocSpec` and the drain,
  TLS and counter contracts, with the stacks `Ss Sc St Sg Sr`).
- C4.06 `DeepAndHandOver`: `Call.Parts`, `SinkSpec rt Ss a.sink j J H` (the Keep callback), `j.Steps`, `j.Composes J H`.
- C4.07 `KeepWindowReturn`: `WholeParts`, `SinkSpec rt Ss (keepSink m0) j …`, `j.Steps`, `j.Composes …`.
- C4.08 `SelectedRowsBody`: `RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off`, `RunLayersSpec Sl`. `RowsPreAtL0`: none (the
  conclusion is the call's argument setup). `SelectedRowsAtL0`: `RowsPreAtL0`, `SelectedRowsBody`, `RuntimeContracts`, `RunLayersSpec`.

**Checks missing**: `callEntryB` (`Call.Entry c.inTask`: Transform/Facts.lean, unexpanded here), `transformPreOnceB`
(`TransformPreOnce`: unexpanded), `pinStartB`, `dispatchRtB`, `proverDataAtB`, `l0RowsBackingB`, `codewordAtB`, `poolReadyB`, `tlsIndexB`,
`rodataPreB`, `vtablesAtB`, `rodataSafeB`, `scratchPreB`, `panicFreeB`, `sharedApartB`, `regionsB` on decoded regions, `liveBlocksB`, `vecUsizesAtB`,
`tablesAtB` (exists, Kinds.lean) on `runLayersTables`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

/-- The Keep transform's code. -/
abbrev transformCode : List Directive := ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code

/-- The word at `rsp + o`, as a number. -/
def frameW (s : Stop) (o : Nat) : Nat := wordVal s (reg64 s "rsp" + BitVec.ofNat 64 o) 8

/-- The `n` bytes at `rsp + o` are mapped. -/
def mappedOff (stop pre : String) (o n : Nat) : Premise :=
  onStop stop s!"{pre}: Mapped (frameAt m {o}) {n}" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 o) n

/-- `KsAt m.dmem stackPtr msg`, the pointer the frame word at `ptrO` and the length the frame word at `lenO`
(`msg` is chosen as the words there). -/
def ksFrameAt (stop pre : String) (ptrO lenO : Nat) : Premise :=
  onStop stop s!"{pre}: KsAt m.dmem (the pointer at rsp + {ptrO}) msg, msg.length the word at rsp + {lenO}" ["rsp"] fun s ↦
    let p := BitVec.ofNat 64 (frameW s ptrO)
    ksAtB s p (ksOf s p (frameW s lenO))

/-- **C4.04, first data and transpose** (`FirstData`): `transform`'s entry. -/
def c404 : Row where
  id := "C4.04"
  thm := "ProverFV.Draft.C4.FirstData"
  stops := [entryStop transformCode]
  premises :=
    placedAt "Placed Ntt.AdditiveNttF64Transform.code k" transformCode (symOf transformCode) "entry" ++ [
    model "c.exe = Host.exe" "the record's host is the executable",
    contract "Call.Parts Ss k Sc St Sg Sr (the placed transform, transpose closure and jobs; MallocSpec, ReallocSpec, the drain, TLS and counter contracts)",
    model "the stacks Ss, Sc, St, Sg, Sr" "chosen",
    dfAt "entry" "Call.Entry",
    rspModAt "entry" "Call.Entry" 16 8,
    rtPreAt "entry" "Call.Entry",
    needs "Call.Entry c.inTask: the window a.w, the NTT table at rsi, the sink, the pool, the TLS (Transform/Facts.lean; unexpanded)"
      "callEntryB (conjunct by conjunct from Transform/Facts.lean)"]

/-- **C4.06, deep pass and hand-over** (`DeepAndHandOver`): `transform`'s entry and its directive 842. -/
def c406 : Row where
  id := "C4.06"
  thm := "ProverFV.Draft.C4.DeepAndHandOver"
  stops := [entryStop transformCode, afterD "mid" transformCode 842 "entry"]
  premises :=
    placedAt "Placed Ntt.AdditiveNttF64Transform.code k" transformCode (symOf transformCode) "entry" ++ [
    model "c.exe = Host.exe, c.a = keepArgs mCommit msg b w buf, c.j = readJobP …, c.J = readJ …, c.H = readHeap …"
      "the Keep window's arguments: read off the caller's frame at the call (C4.07)",
    contract "Call.Parts Ss k Sc St Sg Sr",
    contract "SinkSpec c.rt Ss c.a.sink c.j c.J c.H (the Keep callback)",
    contract "c.j.Steps, c.j.Composes c.J c.H",
    needs "Call.Entry c.inTask (at entry)" "callEntryB (Transform/Facts.lean)",
    needs "TransformPreOnce InHole Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0 (at entry)"
      "transformPreOnceB (Commit/Contract: conjunct by conjunct)",
    needs "∀ q ∈ the window, ¬ c.j.Fresh q" "regionsB on the window's bytes and the job's fresh regions",
    needs "c.AtM k c.inTask c842 (fun _ => True) mid: the state at directive 842" "atMB (the cut's frame words, registers and the pre-deep buffer)"]

/-- **C4.07, the Keep window's return** (`KeepWindowReturn`): the call at 3567 and `transform`'s entry. -/
def c407 : Row where
  id := "C4.07"
  thm := "ProverFV.Draft.C4.KeepWindowReturn"
  stops := [
    atD "site" ProverX64V3Clmul.Prove.CpuProveExecution.code 3567,
    afterD "entry" transformCode 0 "site"]
  premises :=
    placedAt "Placed Prove.CpuProveExecution.code k" ProverX64V3Clmul.Prove.CpuProveExecution.code
      (symOf ProverX64V3Clmul.Prove.CpuProveExecution.code) "site" ++
    placedAt "Placed Ntt.AdditiveNttF64Transform.code kt" transformCode (symOf transformCode) "entry" ++ [
    model "sc.tbs 0 = tb" "tb is fs_base at site",
    contract "WholeParts rt Sr Ss cell tb sc.off kt Sc St Sg Sm",
    retIsAt "entry" "retOf m = Host.addrOf (k + 3568)" ProverX64V3Clmul.Prove.CpuProveExecution.code 3568,
    model "b ≤ 1, 0 < w, w ≤ 2 ^ b" "the window's parameters, decoded from the call's frame (C5.04)",
    needs "DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 m (the pool between the Keep call's start and the transform call)" "dispatchRtB",
    needs "PinStart rt σ0 T pool wp cell lanes sc m0 pin σp mp" "pinStartB (Keep/PubStart.lean)",
    needs "TransformPreOnce InHole Host.exe rt Sr Ss σ T pool wp cell {sc with lines} args j (readJ m0 lanes pin) (readHeap lanes m0 pin) m (at entry)"
      "transformPreOnceB (conjunct by conjunct)",
    contract "SinkSpec rt Ss (keepSink m0) j (readJ m0 lanes pin) (readHeap lanes m0 pin)",
    contract "j.Steps, j.Composes (readJ m0 lanes pin) (readHeap lanes m0 pin)",
    needs "∀ q ∈ buf's window, ¬ j.Fresh q" "regionsB on the window's bytes and the job's fresh regions"]

/-- **C4.08, the body** (`SelectedRowsBody`): `rows`'s entry, `RowsPre`. -/
def c408Body : Row where
  id := "C4.08:body"
  thm := "ProverFV.Draft.C4.SelectedRowsBody"
  stops := [entryStop ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code]
  premises :=
    placedAt "Placed Ntt.AdditiveNttF64Rows.code kr" ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code
      (symOf ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code) "entry" ++ [
    contract "RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off",
    contract "RunLayersSpec Sl",
    model "S0 + 8 ≤ S, Sl + 8 ≤ S" "the stacks of the model: chosen"] ++
    callHead "entry" "RowsPre" 8 ++ [
    needs "RowsPre: ∃ ev tb, NttAt m.dmem rsi ev tb N (N = logN - 6 + ρ)" "nttAtB (Layouts.lean) with N from ProverDataAt",
    needs "RowsPre: CodewordAt m.dmem rdx N start numNtts lane msg" "codewordAtB (the codeword's backing tag and buffers)",
    needs "RowsPre: r8 = msg.length, KsAt m.dmem rcx msg" "ksAtB (Layouts.lean) with msg chosen as r8 words at rcx",
    needs "RowsPre: stackArg m 1 = positions.length, 0 < positions.length, positions at r9 (UsizeAt each), sorted, each < 2 ^ N"
      "usizeAtB over r9's words (positions chosen), then a sortedness and bound check",
    needs "RowsPre: 0 < numNtts, N ≤ 63" "nttAtB (the table's header)",
    mappedAt "entry" "RowsPre" "rdi" 24,
    mappedOff "entry" "RowsPre" 8 8,
    needs "RowsPre: TablesAt m S runLayersTables" "tablesAtB (Kinds.lean) with the host's runLayersTables",
    needs "RowsPre: VtablesAt m.dmem rowsVtables" "vtablesAtB"] ++
    [needs "RowsPre: RodataSafe σ pool wp T m.dmem (tableRegions runLayersTables ++ [(panicCountAddr, 8)])" "rodataSafeB",
     needs "RowsPre: Regions σ m S (rowsRegions … ++ tableRegions runLayersTables)" "regionsB on rowsRegions (the NTT's, the codeword's, the positions')",
     needs "RowsPre: ScratchPre T sc (…)" "scratchPreB",
     needs "RowsPre: PanicFree S (… ++ sc.regions T) m" "panicFreeB",
     needs "RowsPre: SharedApart σ S pool wp T cell sc (…) m" "sharedApartB"] ++ [
    needs "ProverDataAt m.dmem packet b logN ρ msg, L0RowsBacking m.dmem packet T N ρ rw nLanes, 0 < nLanes ≤ rw, msg.length = nLanes * rows, rdx = packet, rsi = packet + 72"
      "proverDataAtB, l0RowsBackingB (the packet's tag words and buffers)"]

/-- `L0RowsHandoff` at the stop `site` (directive 3283 of `recursive_prover_with_prepared_basis`), conjunct by conjunct. -/
def l0Handoff (stop pre : String) : List Premise := [
  dfAt stop pre,
  rspModAt stop pre 16 0,
  rtPreAt stop pre,
  noWrapAt stop pre "rsp" 7768,
  poolReady stop pre,
  needs s!"{pre}: 6 ≤ logN, 1 ≤ ρ ≤ 4, N ≤ 63, 0 < nLanes ≤ rw, msg.length = nLanes * 2 ^ (logN - 6)" "proverDataAtB (logN, ρ, nLanes from the packet's words)",
  needs s!"{pre}: qs ≠ [], ∀ q ∈ qs, q < 2 ^ N (the group's positions)" "vecUsizesAtB at the group vector and the model's group_positions",
  needs s!"{pre}: ProverDataAt m.dmem packet b logN ρ msg, L0RowsBacking m.dmem packet T N ρ rw nLanes (packet = frameAt m 1504)" "proverDataAtB, l0RowsBackingB",
  mappedOff stop pre 664 8,
  mappedOff stop pre 560 8,
  ksFrameAt stop pre 664 560,
  needs s!"{pre}: VecUsizesAt m.dmem (frameAt m 336) groupPtr ps (the group's positions: sorted)" "vecUsizesAtB (Layouts.lean) on the vector at rsp + 336",
  needs s!"{pre}: ∃ n ≥ 8 * msg.length, (stackPtr, n) ∈ σ.live" "liveBlocksB (stop.live)",
  needs s!"{pre}: ∃ cap, UsizeAt (frameAt m 336) cap ∧ (groupPtr, 8 * cap) ∈ σ.live" "liveBlocksB (stop.live)",
  needs s!"{pre}: ∀ blk ∈ dataBlocks b m.dmem packet, blk ∈ σ.live" "liveBlocksB (stop.live) on the packet's buffers",
  mappedOff stop pre 256 24,
  needs s!"{pre}: TablesAt m (S + 8) runLayersTables" "tablesAtB (Kinds.lean) with the host's runLayersTables",
  needs s!"{pre}: VtablesAt m.dmem rowsVtables" "vtablesAtB",
  needs s!"{pre}: RodataSafe σ pool wp T m.dmem (tableRegions runLayersTables ++ [(panicCountAddr, 8)])" "rodataSafeB",
  needs s!"{pre}: Regions σ m (S + 8) (rs ++ ts)" "regionsB on the four regions, the codeword buffers and the NTT regions",
  needs s!"{pre}: ScratchPre T sc (rs ++ ts)" "scratchPreB",
  needs s!"{pre}: PanicFree (S + 8) (rs ++ ts ++ sc.regions T) m" "panicFreeB",
  needs s!"{pre}: SharedApart σ (S + 8) pool wp T cell sc (rs ++ ts) m" "sharedApartB"]

/-- The L0 handoff's stop and placements. -/
def l0Stops : List StopReq := [atD "site" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 3283]

def l0Placed : List Premise :=
  placedAt "Placed Whir.WhirRecursiveProverWithPreparedBasis.code k" ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
    (symOf ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code) "site" ++
  placedAt "Placed Ntt.AdditiveNttF64Rows.code kr" ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code
    (symOf ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code) "site"

/-- **C4.08, the producer** (`RowsPreAtL0`): the group return at 3283; the conclusion is the call's setup, so no contract. -/
def c408Pre : Row where
  id := "C4.08:pre"
  thm := "ProverFV.Draft.C4.RowsPreAtL0"
  stops := l0Stops
  premises := l0Placed ++ l0Handoff "site" "L0RowsHandoff"

/-- **C4.08, the composition** (`SelectedRowsAtL0`): the same cut, with the two components as hypotheses. -/
def c408Comp : Row where
  id := "C4.08:l0"
  thm := "ProverFV.Draft.C4.SelectedRowsAtL0"
  stops := l0Stops
  premises := l0Placed ++ [
    contract "RowsPreAtL0 (the producer's statement)",
    contract "SelectedRowsBody (the body's statement)",
    contract "RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off",
    contract "RunLayersSpec Sl",
    model "S0 + 8 ≤ S, Sl + 8 ≤ S" "the stacks of the model: chosen"] ++ l0Handoff "site" "L0RowsHandoff"

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
