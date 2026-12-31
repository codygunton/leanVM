module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7
public import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb

/-!
# Wave 3, C10 on a record: the opening (`drafts/targets/C10.lean`)

C10 has one draft file, `DeploymentTargets.C10`, with no Target file on main: each row is checked against the draft.

| row | text | stops |
|---|---|---|
| `C10.01` | `AssembleActualClaims` | `pcs::open`'s entry |
| `C10.02` | `OpeningEntry` | `prove_execution` 6456 (the call of `pcs::open`: the draft says 6459) |
| `C10.03` | `PreparedRingSwitch` | `open_batch_mixed_whir_stacked` 86 |
| `C10.04` | `BatchAndBasis` | 86, 1627 |
| `C10.05` | `L0LaneFold` | `recursive_prover_with_prepared_basis`, block 122 |
| `C10.05:L0SixRounds` | `L0SixRounds` | block 108 |
| `C10.06` | `DeeperFoldAndCommit` (with `FoldOnlyAt`) | `fold_lsb`'s entry; blocks 343 and 339 |
| `C10.07` | `GrindAndQueryOrder` (both `terminal`) | the two grind calls |
| `C10.08` | `AuthenticateL0` | the return of the first query-powers call |
| `C10.09` | `AuthenticateDeeper` (both `terminal`) | the two calls of `LigeroWitness::open` |
| `C10.10` | `InduceAndRecurse` | block 712 |
| `C10.11` | `TerminalBehavior` | block 1292 |
| `C10.12` | `OpeningReturn` | `open_batch_mixed_whir_stacked`'s entry |

`directCalls`, `CallCut`, `OpeningCuts`, `transcriptState`, `StateBuffers`, `Window`, `stackPoint`, `laneDriver`, `ExtBacking`, `queryScript` and
`fetchedPositions` are definitions that the statements use, not statements: no row. Every statement takes `cuts : OpeningCuts`, whose fields are the
five placements (`placedAt` for each code) and the call cuts, which the row fixes as stops: the call of `pcs::open` (directive 6456 in the pinned code; the draft's `proveCallIndex` says 6459), and
the calls and blocks of `recursive_prover_with_prepared_basis`. A block `N` is the label `.LWhirRecursiveProverWithPreparedBasis_N`, its directive
the index of the label in the code (`labelIdx`); a call is the `n`-th direct call of the callee (`callIdx`). Each index was checked against the code
(in range) and against the one that another row uses (3209; 6459 does NOT match: 6456) by `#eval` in a scratch module, which the module system does not allow here.

**Where a text's state is the conclusion** (the target of `Eventually`, the `post` of `FragmentOrStop`) no premise is listed: C10.02's `OpenPre` at
`pcs::open`'s call target, C10.04's `RecPre`, C10.07's stops after the grind, C10.08's and C10.09's fetched rows.

**Ghosts.** `σ`: `Stop.σ`. `ps`: the word at `rsp + 7824` (`recursive_prover…`'s frame), decoded. `rt S threads pool wp tb cell sc`: the model's runtime,
stacks and pool (`model`); `tb`: `fs_base`. `a : OpenArgs / RecArgs`: the arguments' words (`needs`). `lr`, `terms`, `loc`: `RoundsLoc`'s fields are
`loc.lanes m = rsp + 2176`, `loc.ps m` = the word at `rsp + 7824`, `rsOut = rsp + 688` (as the text says). `level, height, count`: the words of the frame
(`rsp + 656`, `rsp + 2072`, …) and registers (`r9`, `r13`), decoded where a check says so, else chosen (`model`).

**CONTRACTS**: `RingPost …` (C10.04: a relation of the states at 86 and 1627), `Accepts … → …` inside C10.12's conclusion (discharged by C11.08), the
stable-under-writes clauses (none here).

**Checks missing** (`needs`): `proverStateAtB`, `stateBuffersB`, `stackClaimsAtB`, `stackClaimAtB`, `ringOpenAtB`, `vecKAtB`, `proverDataAtB`, `whirConfigAtB`,
`laneRoundsAtB`, `vecEOfB`, `esAtB`, `cutTreeAtB`, `extBackingB`, `usizesAtB`, `ksAtB`, `regionsB`, `scratchPreB`, `sharedApartB`, `framePreB`, `calleesPreB`,
`liveBlocksB`, `poolReadyB`, `tlsIndexB`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.W3

open NativeRustcX64

@[expose] public section

abbrev pcsOpenCode : List Directive := ProverX64V3Clmul.Whir.PcsOpen.code
abbrev openCode : List Directive := ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code
abbrev recCode : List Directive := ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code
abbrev ligeroCode : List Directive := ProverX64V3Clmul.Whir.LigeroWitnessOpen.code
abbrev foldLsbCode : List Directive := ProverX64V3Clmul.Whir.WhirFoldLsb.code

/-- The directive of the `n`-th direct call of `callee` in `code`. -/
def callIdx (code : List Directive) (callee : String) (n : Nat) : Nat :=
  ((code.zipIdx.filterMap fun
    | (.instr (.regular _ _ (.call (.rel (.sub (.label name) .after_current_instruction)))), i) =>
        if name == callee then some i else none
    | _ => none)[n]?).getD code.length

def grindSym : String :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind"
def ligeroOpenSym : String := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whirNtB2_13LigeroWitness4open"
def queryPowersSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"
def pcsOpenSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3pcs4open"

/-- The label of block `n` of `recursive_prover_with_prepared_basis`. -/
def recBlock (n : Nat) : String := s!".LWhirRecursiveProverWithPreparedBasis_{n}"

/-- The stop at block `n` of `recursive_prover_with_prepared_basis`. -/
def atBlock (id : String) (n : Nat) : StopReq := atD id recCode (labelIdx recCode (recBlock n))

/-- A word of the frame, as a number. -/
def frameWordAt (s : Stop) (o : Nat) : Nat := wordVal s (reg64 s "rsp" + BitVec.ofNat 64 o) 8

/-- `StateBuffers σ m ps sp proof openings`: the ProverState's words, and its heap blocks live. -/
def stateBuffers (pre : String) : List Premise :=
  needsAll pre [
    ("StateBuffers: ProverStateAt m.dmem ps sp proof openings b (the sponge, the proof, the openings)", "proverStateAtB"),
    ("StateBuffers: ∀ block ∈ b.blocks, block ∈ σ.live", "liveBlocksB (stop.live)")]

/-- `ps.toNat = wordOf m.dmem (off (rspOf m) 7824) 8`: the word is mapped (it is the ghost `ps`). -/
def psWord (stop pre : String) : Premise :=
  frameRangeAt stop s!"{pre}: ps.toNat = wordOf m.dmem (off (rspOf m) 7824) 8 (ps decoded from the word)" 7824 8

/-- A frame word is a power of two (`2 ^ height`) with `0 < height ≤ 63`. -/
def wordPow (stop name : String) (o : Nat) : Premise :=
  onStop stop name ["rsp"] fun s ↦
    mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 o) 8 && decide (2 ≤ frameWordAt s o) &&
      isPow2 (frameWordAt s o) && decide (frameWordAt s o ≤ 2 ^ 63)

/-- `CalleesPre S σ T pool wp tb cell ts rs m` at `stop`, every conjunct (`Statement/Whir/X64.lean`). -/
def calleesPre (stop pre : String) : List Premise :=
  needsAll pre [
    ("PanicFree S rs m", "panicFreeB"),
    ("RcAt m.dmem", "rcAtB"),
    ("TablesAt m S (ts ++ calleeTables)", "tablesAtB (Kinds.lean) with the host's tables"),
    ("∀ r ∈ rs, ApartTables r.1 r.2 (ts ++ calleeTables)", "apartTablesB per region"),
    ("RodataSafe σ pool wp T m.dmem (tableRegions (ts ++ calleeTables) ++ [panic counter, rc, grind vtable])", "rodataSafeB"),
    ("VtableSlotAt m.dmem (addrOf grindVtableLabel) vtableCall (label! grindClaimSym)", "vtablesAtB"),
    ("VtablesAt m.dmem (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables)", "vtablesAtB"),
    ("∀ q, GrindShared pool wp T tb cell m.dmem q → ¬ InRegions (stackRegion m S :: tableRegions (ts ++ calleeTables) ++ rs) q ∧ ¬ σ.own q", "grindSharedB")] ++
  tlsGroup stop pre

/-- `FragmentPre rt S σ T pool wp tb cell sc frame rs m` at `stop`, every conjunct (`Contract/Whir/X64.lean`). -/
def fragmentPre (stop pre : String) : List Premise :=
  [rtPreAt stop pre, poolReady stop pre, rspModAt stop pre 16 0, dfAt stop pre] ++
  calleesPre stop pre ++
  needsAll pre [
    ("Regions σ m S rs", "regionsB (Regions.lean)"),
    ("FramePre frame rs m (the frame's slots mapped and apart from rs)", "framePreB"),
    ("ScratchPre T sc (rs ++ frame ++ tableRegions (openTables ++ calleeTables))", "scratchPreB"),
    ("SharedApart σ S pool wp T cell sc (rs ++ frame) m", "sharedApartB")]

/-- The placements of `OpeningCuts` at the stop `stop`: the five codes, with their bytes in the memory. -/
def cutsPlaced (stop : String) : List Premise :=
  placedAt "Placed proveCode proveBase" proveCode (symOf proveCode) stop ++
  placedAt "Placed PcsOpen.code pcsBase" pcsOpenCode (symOf pcsOpenCode) stop ++
  placedAt "Placed StackOpenOpenBatchMixedWhirStacked.code openBase" openCode (symOf openCode) stop ++
  placedAt "Placed WhirRecursiveProverWithPreparedBasis.code recBase" recCode (symOf recCode) stop ++
  placedAt "Placed LigeroWitnessOpen.code ligeroBase" ligeroCode (symOf ligeroCode) stop

/-- The model's choices that every statement of C10 has. -/
def c10Model : List Premise := [
  model "cuts : OpeningCuts: the call cuts' indices (the pinned code has 6456, the draft says 6459; and the calls of the recursive code)" "the stops of this row; the indices are checked by #eval against the code",
  model "rt S σ threads pool wp tb cell sc: the runtime, its stacks and the pool" "the model's: chosen (σ is Stop.σ; tb the thread's fs_base; the pool's words are read for PoolReady)"]

/-- **C10.01, the claims' assembly** (`AssembleActualClaims`): `pcs::open`'s entry. -/
def c1001Assemble : Row where
  id := "C10.01"
  thm := "DeploymentTargets.C10.AssembleActualClaims"
  stops := [entryStop pcsOpenCode]
  premises := cutsPlaced "entry" ++ c10Model ++ [
    rtPreAt "entry" "RtPre rt S σ m",
    model "ring.slices.length = 64" "the model: the ring claim of the layout"] ++
    stateBuffers "StateBuffers σ m ps sp proof openings (reg m .rdi = ps)" ++
    needsAll "" [
      ("reg m .rcx = pointPtr, (reg m .r8).toNat = upstream.length (upstream = finishClaims l bus tables rPi pi), reg m .r9 = ringPtr, oodPtr = off (reg m .rsi) 168", "esAtB/stackClaimsAtB: the registers' words against the model's claims (ghosts decoded from the registers)"),
      ("StackClaimsAt m.dmem pointPtr pointPtrs (upstream.map stackPoint)", "stackClaimsAtB"),
      ("∃ ptr, StackClaimAt m.dmem oodPtr ptr (stackPoint ood)", "stackClaimAtB at rsi + 168"),
      ("RingOpenAt m.dmem ringPtr ringBufs (l.window qkeccak).1 ring.point ring.slices", "ringOpenAtB")]

/-- **C10.02, the opening's entry** (`OpeningEntry`): the call of `pcs::open` (6456) of `prove_execution`; `OpenPre` at the callee is the conclusion. -/
def c1002Entry : Row where
  id := "C10.02"
  thm := "DeploymentTargets.C10.OpeningEntry"
  stops := [atD "call" proveCode (callIdx proveCode pcsOpenSym 0)]
  premises := cutsPlaced "call" ++ c10Model ++ [
    rtPreAt "call" "RtPre rt S σ m",
    poolReady "call" "PoolReady σ threads pool wp cell sc m.dmem"] ++
    stateBuffers "StateBuffers σ m a.ps a.sponge a.proof a.openings (reg m .rdi = a.ps)" ++ [
    onStop "call" "UsizeAt m.dmem (off commitData 232) a.ρ: 1 ≤ ρ ≤ 4 (ρ decoded from the word at rsi + 232)" ["rsi"] fun s ↦
      mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 &&
        decide (1 ≤ wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8) &&
        decide (wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 ≤ 4)] ++
    needsAll "" [
      ("reg m .rsi = commitData, reg m .rdx = commitStackVec, reg m .rcx = a.claims, (reg m .r8).toNat = a.rest.length, reg m .r9 = a.ring, oodPtr = off commitData 168", "the registers' words (ghosts decoded from the registers)"),
      ("UsizeAt m.dmem (off commitData 224) a.μ", "usizeAtB (μ decoded from the word)"),
      ("VecKAt m.dmem commitStackVec a.stackBuf a.stack", "vecKAtB"),
      ("ProverDataAt m.dmem commitData commitBufs a.μ a.ρ a.stack", "proverDataAtB"),
      ("StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ))", "stackClaimsAtB"),
      ("∃ ptr, StackClaimAt m.dmem oodPtr ptr ⟨0, oodPoint, oodValue⟩ ∧ oodPoint.length = a.μ", "stackClaimAtB at rsi + 168"),
      ("RingOpenAt m.dmem a.ring a.ringBufs (a.layout.placement qkeccak).index a.point a.slices", "ringOpenAtB"),
      ("Whir.minLogStack ≤ a.μ ≤ Whir.maxLogStack", "usizeAtB (μ) against the constants"),
      ("a.stack.length = a.nLanes * 2 ^ (a.μ - 6), 1 ≤ a.nLanes ≤ 64", "vecKAtB (the stack's length word)"),
      ("a.layout.stackLog = a.μ, a.layout.stackLanes = a.nLanes, a.point.length = (a.layout.placement qkeccak).variableCount, a.slices.length = 64", "ringOpenAtB, the model's layout"),
      ("Window a.μ (a.layout.placement qkeccak).index a.point.length", "the model's layout"),
      ("∀ d ∈ a.rest, Sliced a.μ d ∧ Window a.μ (pointOf a.μ d).offset (pointOf a.μ d).lowPoint.length", "stackClaimsAtB"),
      ("a.rest.length + 2 ≤ maxStackedClaims", "the r8 word against the constant")]

/-- **C10.03, the prepared ring switch** (`PreparedRingSwitch`): `open_batch_mixed_whir_stacked` 86; `RingPost` is the conclusion. -/
def c1003Ring : Row where
  id := "C10.03"
  thm := "DeploymentTargets.C10.PreparedRingSwitch"
  stops := [atD "ring" openCode 86]
  premises := cutsPlaced "ring" ++ c10Model ++
    needsAll "(the arguments)" [
      ("loc.ps m = a.ps ∧ loc.ring m = a.ring (openRingLoc: the frame's words)", "the frame's words at openRingLoc's offsets"),
      ("ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs", "proverStateAtB")] ++
    [rtPreAt "ring" "RingPre: RtPre rt S σ m",
     rspModAt "ring" "RingPre" 16 0,
     dfAt "ring" "RingPre"] ++
    needsAll "RingPre" [
      ("RcAt m.dmem, TablesAt m S openTables, RodataSafe σ pool wp T m.dmem ringRodata", "rcAtB, tablesAtB, rodataSafeB"),
      ("StateAt m.dmem (loc.ps m) sponge", "proverStateAtB"),
      ("RingOpenAt m.dmem (loc.ring m) b offset point sHat ∧ sHat.length = 64", "ringOpenAtB"),
      ("Mapped m.dmem (loc.states m) 24 ∧ Mapped m.dmem (loc.weights m) coordinateWeightsBytes", "the frame's slots at openRingLoc's offsets"),
      ("Regions σ m S (loc.regions b point sHat m), ∀ r ∈ ringRodata, OffStack m S r ∧ apart from the regions", "regionsB, offStackB"),
      ("FragmentFrame σ pool wp cell T sc S loc.frameBytes (loc.regions … ++ ringRodata) m", "fragmentFrameB"),
      ("RegionsApart [(rspOf m, loc.frameBytes)] (loc.args … ++ ringRodata), loc.liveIn m", "regionsApartB, liveInB"),
      ("Mapped m.dmem tlsIndex 16, NoWrap tlsIndex 16, ∀ i < 16, ¬ σ.own (tlsIndex + i)", "tlsIndexB")]

/-- **C10.04, the batch and the basis** (`BatchAndBasis`): the ring switch's start (86, `m0`) and its end (1627, `m`); `RecPre` at the callee is the conclusion. -/
def c1004Batch : Row where
  id := "C10.04"
  thm := "DeploymentTargets.C10.BatchAndBasis"
  stops := [atD "ring" openCode 86, afterD "batch" openCode 1627 "ring"]
  premises := cutsPlaced "ring" ++ c10Model ++ [
    contract "RingPost rt S σ openRingLoc a.sponge a.point a.slices m0 m (m0 at 86, m at 1627: a relation of two states)"] ++
    stateBuffers "StateBuffers σ m a.ps samples.2 a.proof a.openings" ++
    needsAll "" [
      ("StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ))", "stackClaimsAtB"),
      ("VecKAt m.dmem a.stackVec a.stackBuf a.stack", "vecKAtB"),
      ("∀ d ∈ a.rest, Sliced a.μ d ∧ Window a.μ (pointOf a.μ d).offset (pointOf a.μ d).lowPoint.length", "stackClaimsAtB"),
      ("Window a.μ (a.layout.placement qkeccak).index a.point.length", "the model's layout")]

/-- The frame words and the lane rounds of the fragments at blocks 108 and 122: the text's equations, with the checks that a run can do. -/
def laneFrame (stop pre : String) : List Premise := [
  psWord stop pre,
  onStop stop s!"{pre}: loc.lanes m = off (rspOf m) 2176 (the lane rounds' 2176 + laneRoundsBytes mapped)" ["rsp"] fun s ↦
    mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 2176) 8]

/-- **C10.05, the lane fold** (`L0LaneFold`): block 122; the fold's result (block 132) is the conclusion. -/
def c1005Fold : Row where
  id := "C10.05"
  thm := "DeploymentTargets.C10.L0LaneFold"
  stops := [atBlock "b122" 122]
  premises := cutsPlaced "b122" ++ c10Model ++
    fragmentPre "b122" "FragmentPre rt S σ threads pool wp tb cell sc (loc.frame m) (loc.regions bufs m) m" ++
    laneFrame "b122" "L0LaneFold" ++ [
    onStop "b122" "L0LaneFold: rp = off (rspOf m) 2128 (the scalar r mapped there)" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 2128) 24] ++
    needsAll "L0LaneFold" [
      ("LaneRoundsAt m.dmem (loc.lanes m) lr terms", "laneRoundsAtB"),
      ("lr.rs.length < 6", "laneRoundsAtB (the rounds' count)"),
      ("ProverStateAt m.dmem (loc.ps m) sp proof openings bufs", "proverStateAtB"),
      ("EAt m.dmem rp r", "esAtB at rsp + 2128")]

/-- **C10.05:L0SixRounds** (`L0SixRounds`): block 108; block 343 is the conclusion's end. -/
def c1005Six : Row where
  id := "C10.05:L0SixRounds"
  thm := "DeploymentTargets.C10.L0SixRounds"
  stops := [atBlock "b108" 108]
  premises := cutsPlaced "b108" ++ c10Model ++
    fragmentPre "b108" "FragmentPre rt S σ threads pool wp tb cell sc (loc.frame m) (loc.regions bufs m) m" ++
    laneFrame "b108" "L0SixRounds" ++ [
    onStop "b108" "L0SixRounds: rsOut = off (rspOf m) 688 (the challenges' vector mapped there)" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 688) 24] ++
    needsAll "L0SixRounds" [
      ("LaneRoundsAt m.dmem (loc.lanes m) lr terms ∧ lr.rs = []", "laneRoundsAtB"),
      ("ProverStateAt m.dmem (loc.ps m) sp proof openings bufs", "proverStateAtB"),
      ("loc.rounds m = 6", "the rounds' word of the frame (RoundsLoc.rounds)"),
      ("0 < lr.nTerms, lr.a.size = 64 * lr.nTerms", "laneRoundsAtB"),
      ("lr.stack.size % lr.laneBlock = 0, 1 ≤ lr.stack.size / lr.laneBlock ≤ 64, lr.p.size = (lr.stack.size / lr.laneBlock) * lr.nTerms", "laneRoundsAtB"),
      ("KsAt m.dmem stackPtr lr.stack.toList", "ksAtB (stackPtr: the frame's word)")]

/-- **C10.06, the deeper folds and the commit** (`DeeperFoldAndCommit`): `FoldOnlyAt` at `fold_lsb`'s entry, and the two starts of the second part: block 343
(`level = 0`) and block 339 (`level > 0`). -/
def c1006Deeper : Row where
  id := "C10.06"
  thm := "DeploymentTargets.C10.DeeperFoldAndCommit"
  stops := [entryStop foldLsbCode, atBlock "b343" 343, atBlock "b339" 339]
  premises := cutsPlaced "b343" ++ c10Model ++
    placedAt "Placed WhirFoldLsb.code" foldLsbCode (symOf foldLsbCode) "entry" ++ [
    rtPreAt "entry" "FoldOnlyAt: RtPre rt S σ m",
    dfAt "entry" "FoldOnlyAt",
    rspModAt "entry" "FoldOnlyAt" 16 8,
    mappedAt "entry" "FoldOnlyAt" "rdi" 24,
    onStop "entry" "FoldOnlyAt: 0 < xs.length (rdx) ∧ xs.length % 2 = 0" ["rdx"] fun s ↦
      decide (0 < regNat s "rdx") && decide (regNat s "rdx" % 2 = 0),
    onStop "entry" "FoldOnlyAt: EsAt m.dmem rsi xs (the 24 bytes of each element mapped)" ["rsi", "rdx"] fun s ↦
      mappedAtB s (reg64 s "rsi") (24 * regNat s "rdx")] ++
    needsAll "FoldOnlyAt" [
      ("EsAt m.dmem (reg m .rsi) xs ∧ (reg m .rdx).toNat = xs.length", "esAtB"),
      ("EAt m.dmem (reg m .rcx) r", "esAtB at rcx"),
      ("Regions σ m S [(rdi, 24), (rsi, 24 * xs.length), (rcx, 24)]", "regionsB")] ++
    -- the second conjunct, at the two starts
    (["b343", "b339"].flatMap fun b ↦
      [rtPreAt b s!"{b}: RtPre rt S σ m", psWord b b] ++
      stateBuffers s!"{b}: StateBuffers σ m ps sp proof openings" ++
      needsAll b [
        ("CutTreeAt m.dmem oldTree oldNodes oldHeight oldCut oldWord", "cutTreeAtB"),
        ("(reg m .r9).toNat = level", "the r9 register: level (0 at block 343, positive at block 339)"),
        ("VecEOf m.dmem (off (rspOf m) 496) p.toList", "vecEOfB at rsp + 496"),
        ("EsAt m.dmem (word at rsp + 464) w.toList", "esAtB"),
        ("p.size = 2 ^ p.size.log2 ∧ w.size = p.size", "vecEOfB (the lengths)"),
        ("if level = 0 then next.fold ≤ p.size.log2 else current.fold + next.fold ≤ p.size.log2", "vecEOfB, the model's levels")]) ++ [
    onStop "b343" "b343: (reg m .r9).toNat = level = 0" ["r9"] fun s ↦ decide (regNat s "r9" = 0),
    onStop "b339" "b339: 0 < (reg m .r9).toNat = level" ["r9"] fun s ↦ decide (0 < regNat s "r9")]

/-- **C10.07, the grind and the query order** (`GrindAndQueryOrder`), for `terminal = false` (the first grind call) and `terminal = true` (the second). -/
def c1007Grind : Row where
  id := "C10.07"
  thm := "DeploymentTargets.C10.GrindAndQueryOrder"
  stops := [atD "grind0" recCode (callIdx recCode grindSym 0), atD "grind1" recCode (callIdx recCode grindSym 1)]
  premises := cutsPlaced "grind0" ++ c10Model ++ (["grind0", "grind1"].flatMap fun b ↦
    let pre := if b == "grind0" then "terminal = false" else "terminal = true"
    [rtPreAt b s!"{pre}: RtPre rt S σ m"] ++
    stateBuffers s!"{pre}: StateBuffers σ m ps sp proof openings" ++ [
    ⟨s!"{pre}: reg m .rdi = ps (the ProverState's pointer)", [b], fun c ↦ c.at b fun s ↦
      (verdictOf (mappedAtB s (reg64 s "rdi") 1) s!"rdi = {regNat s "rdi"}", "")⟩,
    (if b == "grind1" then
      onStop b s!"{pre}: (reg m .r13).toNat = 2 ^ height, 0 < height ≤ 63" ["r13"] fun s ↦
        decide (2 ≤ regNat s "r13") && isPow2 (regNat s "r13") && decide (regNat s "r13" ≤ 2 ^ 63)
     else wordPow b s!"{pre}: wordOf m.dmem (off (rspOf m) 656) 8 = 2 ^ height, 0 < height ≤ 63" 656)] ++
    needsAll pre [
      ("config = word at rsp + 2072; queryBase = (terminal: word at config + 48, else word at rsp + 2616); index = (terminal: word at rsp + 928 - 1, else word at rsp + 48); index < word at config + 56", "the frame's and the configuration's words"),
      ("UsizeAt m.dmem (off queryBase (8 * index)) count, 0 < count", "usizeAtB (count decoded from the word)")])

/-- **C10.08, the L0 authentication** (`AuthenticateL0`): the return of the first query-powers call. -/
def c1008AuthL0 : Row where
  id := "C10.08"
  thm := "DeploymentTargets.C10.AuthenticateL0"
  stops := [atD "powers" recCode (callIdx recCode queryPowersSym 0 + 1)]
  premises := cutsPlaced "powers" ++ c10Model ++ [
    rtPreAt "powers" "RtPre rt S σ m",
    psWord "powers" "AuthenticateL0",
    onStop "powers" "AuthenticateL0: wordOf m.dmem (off (rspOf m) 72) 8 ≠ 2 ^ 64 - 1" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 72) 8 && frameWordAt s 72 != 18446744073709551615,
    onStop "powers" "AuthenticateL0: qsPtr.toNat = wordOf m.dmem (off (rspOf m) 1864) 8 (qsPtr decoded from the word)" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 1864) 8] ++
    stateBuffers "StateBuffers σ m a.ps a.sponge a.proof a.openings" ++
    needsAll "AuthenticateL0" [
      ("ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack", "proverDataAtB"),
      ("wordOf m.dmem a.data 8 = 2 → VecKAt m.dmem a.stackVec a.stackBuf a.stack", "vecKAtB"),
      ("UsizesAt m.dmem qsPtr qs ∧ ∀ q ∈ qs, q < 2 ^ tree.height", "usizesAtB"),
      ("∀ block ∈ a.owned, block ∈ σ.live", "liveBlocksB (stop.live)")]

/-- **C10.09, the deeper authentication** (`AuthenticateDeeper`), for `terminal = false` (the first call of `LigeroWitness::open`) and `terminal = true` (the second). -/
def c1009AuthDeeper : Row where
  id := "C10.09"
  thm := "DeploymentTargets.C10.AuthenticateDeeper"
  stops := [atD "open0" recCode (callIdx recCode ligeroOpenSym 0), atD "open1" recCode (callIdx recCode ligeroOpenSym 1)]
  premises := cutsPlaced "open0" ++ c10Model ++ (["open0", "open1"].flatMap fun b ↦
    let pre := if b == "open0" then "terminal = false" else "terminal = true"
    [rtPreAt b s!"{pre}: RtPre rt S σ m",
     mappedAt b s!"{pre}: Mapped m.dmem rowsOut 48 (rowsOut = rdi)" "rdi" 48,
     onStop b s!"{pre}: (reg m .rcx).toNat = qs.length (qs read at rdx)" ["rcx", "rdx"] fun s ↦
       mappedAtB s (reg64 s "rdx") (8 * regNat s "rcx"),
     onStop b s!"{pre}: UsizeAt m.dmem (off codeword 160) (2 ^ (cols + rate)) (a power of two at rsi + 160)" ["rsi"] fun s ↦
       mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 160) 8 &&
         isPow2 (wordVal s (reg64 s "rsi" + BitVec.ofNat 64 160) 8),
     onStop b s!"{pre}: UsizeAt m.dmem (off codeword 168) (2 ^ k) (a power of two at rsi + 168)" ["rsi"] fun s ↦
       mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 168) 8 &&
         isPow2 (wordVal s (reg64 s "rsi" + BitVec.ofNat 64 168) 8)] ++
    needsAll pre [
      ("ExtBacking m codeword ntt treePtr b p cols k rate (the codeword, the NTT and the cut tree)", "extBackingB"),
      ("reg m .rsi = codeword, ntt = off codeword 72, treePtr = off codeword 120", "the registers' words (ghosts decoded)"),
      ("UsizesAt m.dmem qsPtr qs ∧ ∀ q ∈ qs, q < 2 ^ (cols + rate) (reg m .rdx = qsPtr)", "usizesAtB")])

/-- **C10.10, the induction** (`InduceAndRecurse`): block 712. The first conjunct, `R.glue … = …`, is of the model alone. -/
def c1010Induce : Row where
  id := "C10.10"
  thm := "DeploymentTargets.C10.InduceAndRecurse"
  stops := [atBlock "b712" 712]
  premises := cutsPlaced "b712" ++ c10Model ++ [
    model "0 < chunk → w.size = 2 ^ mu → eq.size = w.size → R.glue w claim [(eq, ood), (basis, enforced)] lam chunk = (newW, claim + lam * ood + lam² * enforced)" "the model alone: a theorem about glue, no machine state",
    rtPreAt "b712" "RtPre rt S σ m",
    onStop "b712" "rowsPtr.toNat = wordOf m.dmem (off (rspOf m) 224) 8 (rowsPtr decoded)" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 224) 8,
    onStop "b712" "qsPtr.toNat = wordOf m.dmem (off (rspOf m) 1864) 8 (qsPtr decoded)" ["rsp"] fun s ↦
      mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 1864) 8] ++
    needsAll "InduceAndRecurse" [
      ("EsAt m.dmem rowsPtr rows.toList ∧ UsizesAt m.dmem qsPtr qs", "esAtB, usizesAtB"),
      ("VecEOf m.dmem (off (rspOf m) 496) p.toList", "vecEOfB at rsp + 496"),
      ("EsAt m.dmem (word at rsp + 464) w.toList ∧ EsAt m.dmem eqPtr eq.toList", "esAtB"),
      ("EAt m.dmem (off (rspOf m) 2656) lam", "esAtB at rsp + 2656"),
      ("p.size = 2 ^ mu ∧ w.size = p.size ∧ eq.size = p.size ∧ next.fold ≤ mu", "vecEOfB (the lengths)"),
      ("rows.size = qs.length * widths ∧ rs.length = level.fold ∧ qs.length = level.queries", "esAtB, usizesAtB (the lengths), the model's level"),
      ("∀ q ∈ qs, q < 2 ^ (mu + level.logInvRate)", "usizesAtB"),
      ("ExtBacking m (off (rspOf m) 2688) (off (rspOf m) 2760) (off (rspOf m) 2808) b p cols next.fold next.logInvRate", "extBackingB")]

/-- **C10.11, the terminal level** (`TerminalBehavior`): block 1292. -/
def c1011Terminal : Row where
  id := "C10.11"
  thm := "DeploymentTargets.C10.TerminalBehavior"
  stops := [atBlock "b1292" 1292]
  premises := cutsPlaced "b1292" ++ c10Model ++ [
    rtPreAt "b1292" "RtPre rt S σ m",
    atHost "b1292" "WordAt m.dmem (off (rspOf m) 7816) 8 cuts.recursiveCall.next.toBitVec.toNat (the return address into open_batch_mixed_whir_stacked)"
      (fun h s ↦ letI : Host := h
        match @placeOf h openCode with
        | some k => wordAtB s (reg64 s "rsp" + BitVec.ofNat 64 7816) 8
            (Host.addrOf (k + callIdx openCode (symOf recCode) 0 + 1)).toBitVec.toNat
        | none => false)
      (fun _ s ↦ s!"rsp = {regNat s "rsp"}"),
    psWord "b1292" "TerminalBehavior"] ++
    stateBuffers "StateBuffers σ m ps sp proof openings" ++
    needsAll "TerminalBehavior" [
      ("codeword = off (rspOf m) 1680, ntt = off codeword 72, treePtr = off codeword 120", "the frame's offsets (the ghosts' definitions)"),
      ("VecEOf m.dmem (off (rspOf m) 496) p.toList", "vecEOfB at rsp + 496"),
      ("EsAt m.dmem (word at rsp + 464) w.toList", "esAtB"),
      ("ExtBacking m codeword ntt treePtr bufs oracleMsg cols terminal.fold terminal.logInvRate", "extBackingB"),
      ("cols ≤ Whir.residualMaxLog ∧ oracleMsg.size = 2 ^ (cols + terminal.fold) ∧ p.size = 2 ^ cols ∧ w.size = p.size", "vecEOfB, extBackingB (the lengths)"),
      ("0 < terminal.queries", "the model's level (the configuration's words)")]

/-- **C10.12, the opening's return** (`OpeningReturn`): `open_batch_mixed_whir_stacked`'s entry (`OpenPre`); `Accepts … →` is inside the conclusion. -/
def c1012Return : Row where
  id := "C10.12"
  thm := "DeploymentTargets.C10.OpeningReturn"
  stops := [entryStop openCode]
  premises := cutsPlaced "entry" ++ c10Model ++
    callHead "entry" "OpenPre" 8 ++
    calleesPre "entry" "OpenPre: CalleesPre S σ T pool wp tb cell openTables (a.regions ++ a.owned ++ a.psBufs.blocks ++ sc.regions T) m" ++
    needsAll "OpenPre" [
      ("VtablesAt m.dmem openVtables", "vtablesAtB"),
      ("reg m .rdi = a.ps ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs", "proverStateAtB"),
      ("(reg m .rsi).toNat = a.μ ∧ Whir.ladder a.μ a.ρ = some a.levels", "the registers' words (μ decoded), the model's ladder"),
      ("reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack", "vecKAtB"),
      ("a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64", "vecKAtB (the stack's length word)"),
      ("reg m .rcx = a.data ∧ ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack", "proverDataAtB"),
      ("reg m .r8 = a.config ∧ WhirConfigAt m.dmem a.config a.configBufs a.levels", "whirConfigAtB"),
      ("reg m .r9 = a.claims ∧ stackArg m 1 = a.rest.length", "the registers' and the stack's words (decoded)"),
      ("StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ)) ∧ ∀ d ∈ a.rest, Sliced a.μ d", "stackClaimsAtB"),
      ("stackArg m 2 = a.ring.toNat ∧ RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices", "ringOpenAtB"),
      ("a.point.length = (a.layout.placement qkeccak).variableCount ≤ a.μ ∧ a.slices.length = 64", "the model's layout"),
      ("a.layout.stackLog = a.μ ∧ a.layout.stackLanes = a.nLanes", "the model's layout"),
      ("Mapped m.dmem (off (rspOf m) 8) 16", "mappedAtB at rsp + 8"),
      ("∀ b ∈ a.owned, b ∈ σ.live; ∀ b ∈ a.taken m.dmem, b ∈ a.owned; ∀ b ∈ a.psBufs.blocks, b ∈ σ.live", "liveBlocksB (stop.live)"),
      ("Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks)", "regionsB"),
      ("ScratchPre T sc (a.regions ++ a.owned ++ a.psBufs.blocks ++ tableRegions (openTables ++ calleeTables))", "scratchPreB"),
      ("SharedApart σ S pool wp T cell sc (a.regions ++ a.owned ++ a.psBufs.blocks) m", "sharedApartB")] ++ [
    frameRangeAt "entry" "OpenPre" 8 16,
    model "Accepts a.program (some a.script) a.sponge a.trees → … (inside the conclusion)" "the model: C11.08 discharges Accepts; no machine state"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.W3
