module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit

/-!
# Wave 3, C10 on a record: the opening

The rows of `drafts/targets/C10.lean` (`DeploymentTargets.C10`), one definition each, with the premises of their statements by key (`run.py premises CONSTANT`). A block `N` is the label `.LWhirRecursiveProverWithPreparedBasis_N`, its directive the index of the label in the code (`labelIdx`); a call is the `n`-th direct call of the callee (`callIdx`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3

@[expose] public section

/-!
# C10.01

`DeploymentTargets.C10.AssembleActualClaims`. `pcs::open`'s entry: the claims' vectors that the wrapper assembles.

The variables, and how each is read from the record:

- `ty : Types`: a ghost: read from the record where a premise names its words, else chosen.
- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `l : Layout ty`: a ghost: read from the record where a premise names its words, else chosen.
- `bus : List ColumnClaim`: a ghost: read from the record where a premise names its words, else chosen.
- `tables : List TableClaims`: a ghost: read from the record where a premise names its words, else chosen.
- `rPi : E`: a ghost: read from the record where a premise names its words, else chosen.
- `pi : E × E`: a ghost: read from the record where a premise names its words, else chosen.
- `ood : StackClaim`: a ghost: read from the record where a premise names its words, else chosen.
- `ring : Opening`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `pointPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ringPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `pointPtrs : List (BitVec 64)`: a ghost: read from the record where a premise names its words, else chosen.
- `ringBufs : RingBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => (st.pc = label! openLabel ∧ reg st.data rdi = ps ∧ ∃ σ' ptrs rb, StateBuffers σ' st.data ps sp proof openings ∧ stackArg st.data 1 = (finishClaims l bus tables rPi pi ++ [ood]).length ∧ StackClaim
-/

def w3C1001 : Row := Row.gid {
  id := "C10.01"
  thm := "DeploymentTargets.C10.AssembleActualClaims"
  work := ["C10.01"]
  stops := [entryStop pcsOpenCode]
  premises := [
    codeAt (symOf pcsOpenCode) "entry",
    keyed (rtPreAt "entry" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    .notChecked "length" "needs the ghosts' values (read by their At-checks): ring.slices.length = 64",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost pointPtr is read from register rcx: it has no value to compare with",
    .notChecked "toNat" "needs a check of this clause: (reg m r8).toNat = (finishClaims l bus tables rPi pi).length",
    .notChecked "reg#3" "the ghost ringPtr is read from register r9: it has no value to compare with",
    .notChecked "eq_oodPtr" "needs a check of this clause: oodPtr = off (reg m rsi) 168",
    .notChecked "StackClaimsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap pointPtr (stackClaimBytes * (map stackPoint (finishClaims l bus tables rPi pi)).length)",
    .notChecked "StackClaimsAt.length" "needs the ghosts' values (read by their At-checks): pointPtrs.length = (map stackPoint (finishClaims l bus tables rPi pi)).length",
    .notChecked "StackClaimsAt.forall" "needs stackClaimsAtB: ∀ (i : ℕ) (h : i < (map stackPoint (finishClaims l bus tables rPi pi)).length) (h' : i < pointPtrs.length),…",
    .notChecked "exists" "needs stackClaimsAtB: ∃ ptr, StackClaimAt m.dmem oodPtr ptr (stackPoint ood)",
    .notChecked "RingOpenAt.VecAt" "needs vecAtB: VecAt m.dmem ringPtr ringBufs.claims 1",
    .notChecked "RingOpenAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off ringPtr 24) (l.window qkeccak).1",
    .notChecked "RingOpenAt.VecEAt" "needs esAtB: VecEAt m.dmem ringBufs.claims ringBufs.point ring.point",
    .notChecked "RingOpenAt.VecEAt#2" "needs esAtB: VecEAt m.dmem (off ringBufs.claims 24) ringBufs.slices ring.slices"] }

/-!
# C10.02

`DeploymentTargets.C10.OpeningEntry`. The call of `pcs::open` in `prove_execution` (directive 6456 in the pinned code; the draft's `proveCallIndex` says 6459). The premises are on the state at the call.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `commitStackVec : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `commitData : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `commitBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPoint : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `oodValue : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => (st.pc = label! openLabel ∧ ∃ σ' args, OpenPre rt S σ' threads pool wp tb cell sc args st.data ∧ args.ps = a.ps ∧ args.sponge = a.sponge ∧ args.proof = a.proof ∧ args.openings = a.openings ∧ args.
-/

def w3C1002 : Row := Row.gid {
  id := "C10.02"
  thm := "DeploymentTargets.C10.OpeningEntry"
  work := ["C10.02"]
  stops := [atD "call" proveCode (callIdx proveCode pcsOpenSym 0)]
  premises := [
    codeAt (symOf proveCode) "call",
    keyed (rtPreAt "call" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "PoolReady.PoolReadyCore" "needs poolReadyB: PoolReadyCore σ threads pool wp cell sc m.dmem",
    .notChecked "PoolReady.CellsGot" "needs the ghosts' values (read by their At-checks): CellsGot threads sc.tbs sc.off",
    .notChecked "PoolReady.LateOff" "needs the ghosts' values (read by their At-checks): LateOff σ pool wp threads sc.tbs cell",
    .notChecked "PoolReady.forall" "needs a check of this clause: 2 ≤ threads → ¬LateMem σ threads sc.tbs (sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧ (∀ (i : ℕ), 0 < i → i < thr…",
    .notChecked "reg" "the ghost a.ps is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost commitData is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost commitStackVec is read from register rdx: it has no value to compare with",
    .notChecked "reg#4" "the ghost a.claims is read from register rcx: it has no value to compare with",
    .notChecked "toNat" "the ghost a.rest.length is read from register r8: it has no value to compare with",
    .notChecked "reg#5" "the ghost a.ring is read from register r9: it has no value to compare with",
    .notChecked "eq_oodPtr" "the ghost is an address from another ghost: chosen",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): a.μ < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off commitData 224) (wordBytes a.μ.toUInt64)",
    .notChecked "UsizeAt#2.lt" "needs the ghosts' values (read by their At-checks): a.ρ < 2 ^ 64",
    .notChecked "UsizeAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem (off commitData 232) (wordBytes a.ρ.toUInt64)",
    .notChecked "VecKAt.VecAt" "needs vecAtB: VecAt m.dmem commitStackVec a.stackBuf a.stack.length",
    .notChecked "VecKAt.KsAt" "needs ksAtB: KsAt m.dmem a.stackBuf a.stack",
    .notChecked "ProverDataAt.CodewordAt" "needs extBackingB: CodewordAt m.dmem commitData (a.μ - 6 + a.ρ) a.ρ (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6))) (laneMsg a.s…",
    .notChecked "ProverDataAt.NttAt" "needs extBackingB: NttAt m.dmem (off commitData 72) commitBufs.ev commitBufs.tb (a.μ - 6 + a.ρ)",
    .notChecked "ProverDataAt.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem (off commitData 120) commitBufs.nodes (a.μ - 6 + a.ρ) (cutOf (a.μ - 6 + a.ρ)) (committedWo…",
    .notChecked "ProverDataAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off commitData 160) (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6)))",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m a.ps a.sponge a.proof a.openings",
    .notChecked "StackClaimsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap a.claims (stackClaimBytes * (map (pointOf a.μ) a.rest).length)",
    .notChecked "StackClaimsAt.length" "needs the ghosts' values (read by their At-checks): a.claimPtrs.length = (map (pointOf a.μ) a.rest).length",
    .notChecked "StackClaimsAt.forall" "needs stackClaimsAtB: ∀ (i : ℕ) (h : i < (map (pointOf a.μ) a.rest).length) (h' : i < a.claimPtrs.length), StackClaimAt m.dmem (o…",
    .notChecked "exists" "needs stackClaimsAtB: ∃ ptr, StackClaimAt m.dmem oodPtr ptr { offset := 0, lowPoint := oodPoint, value := oodValue }",
    .notChecked "length" "needs the ghosts' values (read by their At-checks): oodPoint.length = a.μ",
    .notChecked "RingOpenAt.VecAt" "needs vecAtB: VecAt m.dmem a.ring a.ringBufs.claims 1",
    .notChecked "RingOpenAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off a.ring 24) (a.layout.placement qkeccak).index",
    .notChecked "RingOpenAt.VecEAt" "needs esAtB: VecEAt m.dmem a.ringBufs.claims a.ringBufs.point a.point",
    .notChecked "RingOpenAt.VecEAt#2" "needs esAtB: VecEAt m.dmem (off a.ringBufs.claims 24) a.ringBufs.slices a.slices",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): minLogStack ≤ a.μ",
    .notChecked "le#2" "needs the ghosts' values (read by their At-checks): a.μ ≤ maxLogStack",
    atStop "call" "le#3" (fun s ↦ mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 && decide (1 ≤ wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8)) (fun s ↦ s!"rsi = {regNat s "rsi"}") "ρ := the word at rsi + 232",
    atStop "call" "le#4" (fun s ↦ mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 && decide (wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 ≤ 4)) (fun s ↦ s!"rsi = {regNat s "rsi"}") "ρ := the word at rsi + 232",
    .notChecked "length#2" "needs the ghosts' values (read by their At-checks): a.stack.length = a.nLanes * 2 ^ (a.μ - 6)",
    .notChecked "le#5" "needs the ghosts' values (read by their At-checks): 1 ≤ a.nLanes",
    .notChecked "le#6" "needs the ghosts' values (read by their At-checks): a.nLanes ≤ 64",
    .notChecked "stackLog" "needs the ghosts' values (read by their At-checks): a.layout.stackLog = a.μ",
    .notChecked "stackLanes" "needs the ghosts' values (read by their At-checks): a.layout.stackLanes = a.nLanes",
    .notChecked "length#3" "needs the ghosts' values (read by their At-checks): a.point.length = (a.layout.placement qkeccak).variableCount",
    .notChecked "length#4" "needs the ghosts' values (read by their At-checks): a.slices.length = 64",
    .notChecked "Window.le" "needs the ghosts' values (read by their At-checks): a.point.length ≤ a.μ",
    .notChecked "Window.dvd" "needs the ghosts' values (read by their At-checks): 2 ^ a.point.length ∣ (a.layout.placement qkeccak).index",
    .notChecked "Window.le#2" "needs the ghosts' values (read by their At-checks): (a.layout.placement qkeccak).index + 2 ^ a.point.length ≤ 2 ^ a.μ",
    .notChecked "forall" "needs the ghosts' values (read by their At-checks): ∀ d ∈ a.rest, Sliced a.μ d ∧ Window a.μ (pointOf a.μ d).offset (pointOf a.μ d).lowPoint.length",
    .notChecked "le#7" "needs the ghosts' values (read by their At-checks): a.rest.length + 2 ≤ maxStackedClaims"] }

/-!
# C10.03

`DeploymentTargets.C10.PreparedRingSwitch`. The ring switch of `open_batch_mixed_whir_stacked`, from directive 86.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tlsIndex : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = addrOf (cuts.openBase + 1627) ∧ (fun m m' => RingPost rt S σ openRingLoc a.sponge a.point a.slices m m' ∧ ProverStateAt m'.dmem a.ps (sampledN a.sponge 16).2 a.proof a.openings a.psBufs) m
-/

def w3C1003 : Row := Row.gid {
  id := "C10.03"
  thm := "DeploymentTargets.C10.PreparedRingSwitch"
  work := ["C10.03"]
  stops := [atD "ring" openCode 86]
  premises := [
    codeAt (symOf openCode) "ring",
    .notChecked "ps" "needs a check of this clause: ps m = a.ps",
    .notChecked "ring" "needs a check of this clause: ring m = a.ring",
    .notChecked "ProverStateAt.StateAt" "needs a check of this clause: StateAt m.dmem a.ps a.sponge",
    .notChecked "ProverStateAt.VecBytesAt" "needs vecAtB: VecBytesAt m.dmem (off a.ps 240) a.psBufs.proof.1 a.psBufs.proof.2 a.proof",
    .notChecked "ProverStateAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off a.ps 264) a.psBufs.openings.2",
    .notChecked "ProverStateAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off a.ps 272) a.psBufs.openings.1.toNat",
    .notChecked "ProverStateAt.UsizeAt#3" "needs usizeAtB: UsizeAt m.dmem (off a.ps 280) a.openings.length",
    .notChecked "ProverStateAt.le" "needs the ghosts' values (read by their At-checks): a.openings.length ≤ a.psBufs.openings.2",
    .notChecked "ProverStateAt.lt" "needs the ghosts' values (read by their At-checks): a.psBufs.openings.2 < 2 ^ 63",
    .notChecked "ProverStateAt.Ne" "needs the ghosts' values (read by their At-checks): a.psBufs.openings.1 ≠ 0",
    .notChecked "ProverStateAt.eq_hMod" "needs the ghosts' values (read by their At-checks): a.psBufs.openings.1.toNat % 8 = 0",
    .notChecked "ProverStateAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap a.psBufs.openings.1 (24 * a.openings.length)",
    .notChecked "ProverStateAt.length" "needs the ghosts' values (read by their At-checks): a.psBufs.each.length = a.openings.length",
    .notChecked "ProverStateAt.forall" "needs vecAtB: ∀ (i : ℕ) (h : i < a.openings.length) (h' : i < a.psBufs.each.length), VecBytesAt m.dmem (off a.psBufs.open…",
    keyed (rtPreAt "ring" "") "RingPre.RtPre",
    keyed (rspModAt "ring" "" 16 0) "RingPre.eq_hMod",
    keyed (dfAt "ring" "") "RingPre.df",
    .notChecked "RingPre.RcAt" "needs rcAtB: RcAt m.dmem",
    .notChecked "RingPre.TablesAt" "needs tablesAtB: TablesAt m S openTables",
    .notChecked "RingPre.RodataSafe" "needs rodataSafeB: RodataSafe σ pool wp threads m.dmem ringRodata",
    .notChecked "RingPre.StateAt" "needs a check of this clause: StateAt m.dmem (ps m) a.sponge",
    .notChecked "RingPre.RingOpenAt" "needs ringOpenAtB: RingOpenAt m.dmem (ring m) a.ringBufs (a.layout.placement qkeccak).index a.point a.slices",
    .notChecked "RingPre.length" "needs the ghosts' values (read by their At-checks): a.slices.length = 64",
    .notChecked "RingPre.Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (states m) 24",
    .notChecked "RingPre.Mapped#2" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem (weights m) coordinateWeightsBytes",
    .notChecked "RingPre.Regions" "needs regionsB: Regions σ m S (regions a.ringBufs a.point a.slices m)",
    .notChecked "RingPre.forall" "needs a check of this clause: ∀ r ∈ ringRodata, OffStack m S r.1 r.2 ∧ ∀ r' ∈ regions a.ringBufs a.point a.slices m, Apart r.1 r.2 r'.1 r'.2",
    .notChecked "RingPre.FragmentFrame" "needs framePreB: FragmentFrame σ pool wp cell threads sc S frameBytes (regions a.ringBufs a.point a.slices m ++ ringRodata) m",
    .notChecked "RingPre.RegionsApart" "needs regionsB: RegionsApart [(rspOf m, frameBytes)] (args a.ringBufs a.point a.slices m ++ ringRodata)",
    .notChecked "RingPre.liveIn" "needs liveInB: liveIn m",
    .notChecked "RingPre.Mapped#3" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem tlsIndex 16",
    .notChecked "RingPre.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap tlsIndex 16",
    .notChecked "RingPre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ i < 16, ¬σ.own (tlsIndex + ofNat 64 i)"] }

/-!
# C10.04

`DeploymentTargets.C10.BatchAndBasis`. From the end of the ring switch (directive 1627 of `open_batch_mixed_whir_stacked`, `m`; its start at 86 is `m0`) to `recursive_prover_with_prepared_basis`.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m0 : MachineData`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => (st.pc = label! recursiveLabel ∧ ∃ σ' args, RecPre rt S σ' threads pool wp tb cell sc args st.data ∧ args.B = initialBasis a.stack.toArray a.μ (a.μ - 6) (map (fun d => have c := pointOf a.μ d; { o
-/

def w3C1004 : Row := Row.gid {
  id := "C10.04"
  thm := "DeploymentTargets.C10.BatchAndBasis"
  work := ["C10.04"]
  stops := [atD "ring" openCode 86,
    afterD "batch" openCode 1627 "ring"]
  premises := [
    codeAt (symOf openCode) "batch",
    .notChecked "RingPost" "needs a relation of two states: RingPost rt S σ openRingLoc a.sponge a.point a.slices m0 m",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m a.ps (sampledN a.sponge 16).2 a.proof a.openings",
    .notChecked "StackClaimsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap a.claims (stackClaimBytes * (map (pointOf a.μ) a.rest).length)",
    .notChecked "StackClaimsAt.length" "needs the ghosts' values (read by their At-checks): a.claimPtrs.length = (map (pointOf a.μ) a.rest).length",
    .notChecked "StackClaimsAt.forall" "needs stackClaimsAtB: ∀ (i : ℕ) (h : i < (map (pointOf a.μ) a.rest).length) (h' : i < a.claimPtrs.length), StackClaimAt m.dmem (o…",
    .notChecked "VecKAt.VecAt" "needs vecAtB: VecAt m.dmem a.stackVec a.stackBuf a.stack.length",
    .notChecked "VecKAt.KsAt" "needs ksAtB: KsAt m.dmem a.stackBuf a.stack",
    .notChecked "forall" "needs the ghosts' values (read by their At-checks): ∀ d ∈ a.rest, Sliced a.μ d ∧ Window a.μ (pointOf a.μ d).offset (pointOf a.μ d).lowPoint.length",
    .notChecked "Window.le" "needs the ghosts' values (read by their At-checks): a.point.length ≤ a.μ",
    .notChecked "Window.dvd" "needs the ghosts' values (read by their At-checks): 2 ^ a.point.length ∣ (a.layout.placement qkeccak).index",
    .notChecked "Window.le#2" "needs the ghosts' values (read by their At-checks): (a.layout.placement qkeccak).index + 2 ^ a.point.length ≤ 2 ^ a.μ"] }

/-!
# C10.05

`DeploymentTargets.C10.L0LaneFold`. One lane fold, from block 122 of `recursive_prover_with_prepared_basis`.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `loc : RoundsLoc`: a ghost: read from the record where a premise names its words, else chosen.
- `lr : LaneRounds`: a ghost: read from the record where a premise names its words, else chosen.
- `terms : Terms`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rp : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : PsBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_132" ∧ (fun m m' => ∃ σ', have oldVecs := [off (loc.lanes m) 160, off (loc.lanes m) 184, off (loc.lanes m) 208]; have blocks := filter (fun b
-/

def w3C1005 : Row := Row.gid {
  id := "C10.05"
  thm := "DeploymentTargets.C10.L0LaneFold"
  work := ["C10.05"]
  stops := [atBlock "b122" 122]
  premises := [
    codeAt (symOf recCode) "b122",
    keyed (rtPreAt "b122" "") "FragmentPre.RtPre",
    .notChecked "FragmentPre.PoolReady" "needs poolReadyB: PoolReady σ threads pool wp cell sc m.dmem",
    keyed (rspModAt "b122" "" 16 0) "FragmentPre.eq_hMod",
    keyed (dfAt "b122" "") "FragmentPre.df",
    .notChecked "FragmentPre.CalleesPre" "needs calleesPreB: CalleesPre S σ threads pool wp tb cell openTables (loc.regions bufs m ++ loc.frame m ++ sc.regions threads) m",
    .notChecked "FragmentPre.Regions" "needs regionsB: Regions σ m S (loc.regions bufs m)",
    .notChecked "FragmentPre.FramePre" "needs framePreB: FramePre (loc.frame m) (loc.regions bufs m) m",
    .notChecked "FragmentPre.ScratchPre" "needs scratchPreB: ScratchPre threads sc (loc.regions bufs m ++ loc.frame m ++ tableRegions (openTables ++ calleeTables))",
    .notChecked "FragmentPre.SharedApart" "needs sharedApartB: SharedApart σ S pool wp threads cell sc (loc.regions bufs m ++ loc.frame m) m",
    .notChecked "lanes" "needs a check of this clause: loc.lanes m = off (rspOf m) 2176",
    .notChecked "toNat" "needs a check of this clause: (loc.ps m).toNat = wordOf m.dmem (off (rspOf m) 7824) 8",
    .notChecked "eq_rp" "the ghost rp is the address rsp + 2128: chosen",
    .notChecked "LaneRoundsAt.exists" "needs vecAtB: ∃ ptr, VecKAt m.dmem (loc.lanes m) ptr lr.stack.toList",
    .notChecked "LaneRoundsAt.TermsAt" "needs laneRoundsAtB: TermsAt m.dmem (off (loc.lanes m) 24) terms",
    .notChecked "LaneRoundsAt.VecEOf" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 160) lr.a.toList",
    .notChecked "LaneRoundsAt.VecEOf#2" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 184) lr.p.toList",
    .notChecked "LaneRoundsAt.VecEOf#3" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 208) lr.rs",
    .notChecked "LaneRoundsAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (loc.lanes m) 232) lr.laneBlock",
    .notChecked "LaneRoundsAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (loc.lanes m) 240) lr.nTerms",
    .notChecked "LaneRoundsAt.nTerms" "needs the ghosts' values (read by their At-checks): lr.nTerms = terms.nTerms",
    .notChecked "LaneRoundsAt.laneBlock" "needs the ghosts' values (read by their At-checks): lr.laneBlock = 2 ^ terms.laneVars",
    .notChecked "lt" "needs the ghosts' values (read by their At-checks): lr.rs.length < 6",
    .notChecked "ProverStateAt.StateAt" "needs a check of this clause: StateAt m.dmem (loc.ps m) sp",
    .notChecked "ProverStateAt.VecBytesAt" "needs vecAtB: VecBytesAt m.dmem (off (loc.ps m) 240) bufs.proof.1 bufs.proof.2 proof",
    .notChecked "ProverStateAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 264) bufs.openings.2",
    .notChecked "ProverStateAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 272) bufs.openings.1.toNat",
    .notChecked "ProverStateAt.UsizeAt#3" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 280) openings.length",
    .notChecked "ProverStateAt.le" "needs the ghosts' values (read by their At-checks): openings.length ≤ bufs.openings.2",
    .notChecked "ProverStateAt.lt" "needs the ghosts' values (read by their At-checks): bufs.openings.2 < 2 ^ 63",
    .notChecked "ProverStateAt.Ne" "needs the ghosts' values (read by their At-checks): bufs.openings.1 ≠ 0",
    .notChecked "ProverStateAt.eq_hMod" "needs the ghosts' values (read by their At-checks): bufs.openings.1.toNat % 8 = 0",
    .notChecked "ProverStateAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap bufs.openings.1 (24 * openings.length)",
    .notChecked "ProverStateAt.length" "needs the ghosts' values (read by their At-checks): bufs.each.length = openings.length",
    .notChecked "ProverStateAt.forall" "needs vecAtB: ∀ (i : ℕ) (h : i < openings.length) (h' : i < bufs.each.length), VecBytesAt m.dmem (off bufs.openings.1 (24…",
    .notChecked "EAt" "needs esAtB: EAt m.dmem rp r"] }

/-!
# C10.05:L0SixRounds

`DeploymentTargets.C10.L0SixRounds`. The six lane rounds, from block 108 to block 343.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `loc : RoundsLoc`: a ghost: read from the record where a premise names its words, else chosen.
- `lr : LaneRounds`: a ghost: read from the record where a premise names its words, else chosen.
- `terms : Terms`: a ghost: read from the record where a premise names its words, else chosen.
- `target : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `stackPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `data : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : PsBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_343" ∧ (fun m m' => ∃ lr' claim rs sp' proof' σ', driveSS (level0Loop (laneDriver terms) 6 lr target []) sp proof = some ((lr', claim, rs), s
-/

def w3C1005Six : Row := Row.gid {
  id := "C10.05:L0SixRounds"
  thm := "DeploymentTargets.C10.L0SixRounds"
  work := ["C10.05"]
  stops := [atBlock "b108" 108]
  premises := [
    codeAt (symOf recCode) "b108",
    keyed (rtPreAt "b108" "") "FragmentPre.RtPre",
    .notChecked "FragmentPre.PoolReady" "needs poolReadyB: PoolReady σ threads pool wp cell sc m.dmem",
    keyed (rspModAt "b108" "" 16 0) "FragmentPre.eq_hMod",
    keyed (dfAt "b108" "") "FragmentPre.df",
    .notChecked "FragmentPre.CalleesPre" "needs calleesPreB: CalleesPre S σ threads pool wp tb cell openTables (loc.regions bufs m ++ loc.frame m ++ sc.regions threads) m",
    .notChecked "FragmentPre.Regions" "needs regionsB: Regions σ m S (loc.regions bufs m)",
    .notChecked "FragmentPre.FramePre" "needs framePreB: FramePre (loc.frame m) (loc.regions bufs m) m",
    .notChecked "FragmentPre.ScratchPre" "needs scratchPreB: ScratchPre threads sc (loc.regions bufs m ++ loc.frame m ++ tableRegions (openTables ++ calleeTables))",
    .notChecked "FragmentPre.SharedApart" "needs sharedApartB: SharedApart σ S pool wp threads cell sc (loc.regions bufs m ++ loc.frame m) m",
    .notChecked "LaneRoundsAt.exists" "needs vecAtB: ∃ ptr, VecKAt m.dmem (loc.lanes m) ptr lr.stack.toList",
    .notChecked "LaneRoundsAt.TermsAt" "needs laneRoundsAtB: TermsAt m.dmem (off (loc.lanes m) 24) terms",
    .notChecked "LaneRoundsAt.VecEOf" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 160) lr.a.toList",
    .notChecked "LaneRoundsAt.VecEOf#2" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 184) lr.p.toList",
    .notChecked "LaneRoundsAt.VecEOf#3" "needs vecAtB: VecEOf m.dmem (off (loc.lanes m) 208) lr.rs",
    .notChecked "LaneRoundsAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (loc.lanes m) 232) lr.laneBlock",
    .notChecked "LaneRoundsAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (loc.lanes m) 240) lr.nTerms",
    .notChecked "LaneRoundsAt.nTerms" "needs the ghosts' values (read by their At-checks): lr.nTerms = terms.nTerms",
    .notChecked "LaneRoundsAt.laneBlock" "needs the ghosts' values (read by their At-checks): lr.laneBlock = 2 ^ terms.laneVars",
    .notChecked "rs" "needs the ghosts' values (read by their At-checks): lr.rs = []",
    .notChecked "ProverStateAt.StateAt" "needs a check of this clause: StateAt m.dmem (loc.ps m) sp",
    .notChecked "ProverStateAt.VecBytesAt" "needs vecAtB: VecBytesAt m.dmem (off (loc.ps m) 240) bufs.proof.1 bufs.proof.2 proof",
    .notChecked "ProverStateAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 264) bufs.openings.2",
    .notChecked "ProverStateAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 272) bufs.openings.1.toNat",
    .notChecked "ProverStateAt.UsizeAt#3" "needs usizeAtB: UsizeAt m.dmem (off (loc.ps m) 280) openings.length",
    .notChecked "ProverStateAt.le" "needs the ghosts' values (read by their At-checks): openings.length ≤ bufs.openings.2",
    .notChecked "ProverStateAt.lt" "needs the ghosts' values (read by their At-checks): bufs.openings.2 < 2 ^ 63",
    .notChecked "ProverStateAt.Ne" "needs the ghosts' values (read by their At-checks): bufs.openings.1 ≠ 0",
    .notChecked "ProverStateAt.eq_hMod" "needs the ghosts' values (read by their At-checks): bufs.openings.1.toNat % 8 = 0",
    .notChecked "ProverStateAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap bufs.openings.1 (24 * openings.length)",
    .notChecked "ProverStateAt.length" "needs the ghosts' values (read by their At-checks): bufs.each.length = openings.length",
    .notChecked "ProverStateAt.forall" "needs vecAtB: ∀ (i : ℕ) (h : i < openings.length) (h' : i < bufs.each.length), VecBytesAt m.dmem (off bufs.openings.1 (24…",
    .notChecked "lanes" "needs a check of this clause: loc.lanes m = off (rspOf m) 2176",
    .notChecked "toNat" "needs a check of this clause: (loc.ps m).toNat = wordOf m.dmem (off (rspOf m) 7824) 8",
    .notChecked "eq_rsOut" "the ghost rsOut is the address rsp + 688: chosen",
    .notChecked "rounds" "needs a check of this clause: loc.rounds m = 6",
    .notChecked "lt" "needs the ghosts' values (read by their At-checks): 0 < lr.nTerms",
    .notChecked "size" "needs the ghosts' values (read by their At-checks): lr.a.size = 64 * lr.nTerms",
    .notChecked "eq_hMod" "needs the ghosts' values (read by their At-checks): lr.stack.size % lr.laneBlock = 0",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): 1 ≤ lr.stack.size / lr.laneBlock",
    .notChecked "le#2" "needs the ghosts' values (read by their At-checks): lr.stack.size / lr.laneBlock ≤ 64",
    .notChecked "size#2" "needs the ghosts' values (read by their At-checks): lr.p.size = lr.stack.size / lr.laneBlock * lr.nTerms",
    .notChecked "KsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap stackPtr (8 * lr.stack.toList.length)",
    .notChecked "KsAt.BytesAt" "needs ksAtB: BytesAt m.dmem stackPtr (flatMap toBytes lr.stack.toList)"] }

/-!
# C10.06

`DeploymentTargets.C10.DeeperFoldAndCommit`. `FoldOnlyAt` at `fold_lsb`'s entry (`c1`) and the deeper fold from block 343 (`level = 0`, `c2`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `current : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldTree : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldNodes : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `newBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oldHeight : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldCut : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldWord : Word`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `xs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c2:Eventually (step1 exe) (fun st => (st.pc = cuts.nonterminalGrind.pc ∧ reg st.data rdi = ps ∧ ∃ p' w' rs claim' sp' proof' σ' spOut, driveSS (if level = 0 then ret (p, w, [], claim) else foldRounds p w claim current.fold) sp pro
-/

def w3C1006 : Row := Row.gid {
  id := "C10.06"
  thm := "DeploymentTargets.C10.DeeperFoldAndCommit"
  work := ["C10.06"]
  stops := [entryStop foldLsbCode,
    atBlock "b343" 343]
  premises := [
    codeAt (symOf recCode) "b343",
    codeAt (symOf foldLsbCode) "entry",
    keyed (rtPreAt "entry" "") "c1:pre.RtPre.StackOk & c1:pre.RtPre.LiveApart & c1:pre.RtPre.forall & c1:pre.RtPre.GotSlots & c1:pre.RtPre.GotOffStack",
    .notChecked "c1:pre.RtPre.Inv" "a free predicate",
    keyed (dfAt "entry" "") "c1:pre.df",
    keyed (rspModAt "entry" "" 16 8) "c1:pre.eq_hMod",
    .notChecked "c1:pre.EsAt.NoWrap" "needs ksAtB: NoWrap (reg m rsi) (24 * xs.length)",
    .notChecked "c1:pre.EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (reg m rsi) (flatMap toBytes xs)",
    .notChecked "c1:pre.toNat" "the ghost xs.length is read from register rdx: it has no value to compare with",
    .notChecked "c1:pre.EAt" "needs esAtB: EAt m.dmem (reg m rcx) r",
    .notChecked "c1:pre.lt" "needs the ghosts' values (read by their At-checks): 0 < xs.length",
    .notChecked "c1:pre.eq_hMod#2" "needs the ghosts' values (read by their At-checks): xs.length % 2 = 0",
    keyed (mappedAt "entry" "" "rdi" 24) "c1:pre.Mapped",
    .notChecked "c1:pre.Regions.forall" "needs regionsB: ∀ r ∈ [(reg m rdi, 24), (reg m rsi, 24 * xs.length), (reg m rcx, 24)], OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬…",
    .notChecked "c1:pre.Regions.Pairwise" "needs regionsB: Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) [(reg m rdi, 24), (reg m rsi, 24 * xs.length), (reg m rcx, 24)]",
    keyed (rtPreAt "b343" "") "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack",
    .notChecked "c2:RtPre.Inv" "a free predicate",
    .notChecked "c2:StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    .notChecked "c2:CutTreeAt.VecAt" "needs vecAtB: VecAt m.dmem oldTree oldNodes (cutNodes oldHeight oldCut oldWord).length",
    .notChecked "c2:CutTreeAt.DigestsAt" "needs cutTreeAtB: DigestsAt m.dmem oldNodes (cutNodes oldHeight oldCut oldWord)",
    .notChecked "c2:CutTreeAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off oldTree 24) oldCut",
    .notChecked "c2:CutTreeAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off oldTree 32) (2 ^ oldHeight)",
    keyed (frameRangeAt "b343" "" 7824 8) "c2:toNat",
    .notChecked "c2:toNat#2" "the ghost level is read from register r9: it has no value to compare with",
    .notChecked "c2:VecEOf" "needs vecAtB: VecEOf m.dmem (off (rspOf m) 496) p.toList",
    .notChecked "c2:EsAt.NoWrap" "needs ksAtB: NoWrap (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (24 * w.toList.length)",
    .notChecked "c2:EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (flatMap toBytes w.toList)",
    .notChecked "c2:size" "needs the ghosts' values (read by their At-checks): p.size = 2 ^ p.size.log2",
    .notChecked "c2:size#2" "needs the ghosts' values (read by their At-checks): w.size = p.size",
    .notChecked "c2:ite" "needs the ghosts' values (read by their At-checks): if level = 0 then next.fold ≤ p.size.log2 else current.fold + next.fold ≤ p.size.log2"] }

/-!
# C10.06:later

`DeploymentTargets.C10.DeeperFoldAndCommit`. As C10.06 for `level > 0`: the deeper fold from block 339 (`c2`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `current : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldTree : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldNodes : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `newBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oldHeight : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldCut : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldWord : Word`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `xs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c2:Eventually (step1 exe) (fun st => (st.pc = cuts.nonterminalGrind.pc ∧ reg st.data rdi = ps ∧ ∃ p' w' rs claim' sp' proof' σ' spOut, driveSS (if level = 0 then ret (p, w, [], claim) else foldRounds p w claim current.fold) sp pro
-/

def w3C1006Later : Row := Row.gid {
  id := "C10.06:later"
  thm := "DeploymentTargets.C10.DeeperFoldAndCommit"
  work := ["C10.06"]
  stops := [entryStop foldLsbCode,
    atBlock "b339" 339]
  premises := [
    codeAt (symOf recCode) "b339",
    codeAt (symOf foldLsbCode) "entry",
    keyed (rtPreAt "entry" "") "c1:pre.RtPre.StackOk & c1:pre.RtPre.LiveApart & c1:pre.RtPre.forall & c1:pre.RtPre.GotSlots & c1:pre.RtPre.GotOffStack",
    .notChecked "c1:pre.RtPre.Inv" "a free predicate",
    keyed (dfAt "entry" "") "c1:pre.df",
    keyed (rspModAt "entry" "" 16 8) "c1:pre.eq_hMod",
    .notChecked "c1:pre.EsAt.NoWrap" "needs ksAtB: NoWrap (reg m rsi) (24 * xs.length)",
    .notChecked "c1:pre.EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (reg m rsi) (flatMap toBytes xs)",
    .notChecked "c1:pre.toNat" "the ghost xs.length is read from register rdx: it has no value to compare with",
    .notChecked "c1:pre.EAt" "needs esAtB: EAt m.dmem (reg m rcx) r",
    .notChecked "c1:pre.lt" "needs the ghosts' values (read by their At-checks): 0 < xs.length",
    .notChecked "c1:pre.eq_hMod#2" "needs the ghosts' values (read by their At-checks): xs.length % 2 = 0",
    keyed (mappedAt "entry" "" "rdi" 24) "c1:pre.Mapped",
    .notChecked "c1:pre.Regions.forall" "needs regionsB: ∀ r ∈ [(reg m rdi, 24), (reg m rsi, 24 * xs.length), (reg m rcx, 24)], OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬…",
    .notChecked "c1:pre.Regions.Pairwise" "needs regionsB: Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) [(reg m rdi, 24), (reg m rsi, 24 * xs.length), (reg m rcx, 24)]",
    keyed (rtPreAt "b339" "") "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack",
    .notChecked "c2:RtPre.Inv" "a free predicate",
    .notChecked "c2:StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    .notChecked "c2:CutTreeAt.VecAt" "needs vecAtB: VecAt m.dmem oldTree oldNodes (cutNodes oldHeight oldCut oldWord).length",
    .notChecked "c2:CutTreeAt.DigestsAt" "needs cutTreeAtB: DigestsAt m.dmem oldNodes (cutNodes oldHeight oldCut oldWord)",
    .notChecked "c2:CutTreeAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off oldTree 24) oldCut",
    .notChecked "c2:CutTreeAt.UsizeAt#2" "needs usizeAtB: UsizeAt m.dmem (off oldTree 32) (2 ^ oldHeight)",
    keyed (frameRangeAt "b339" "" 7824 8) "c2:toNat",
    .notChecked "c2:toNat#2" "the ghost level is read from register r9: it has no value to compare with",
    .notChecked "c2:VecEOf" "needs vecAtB: VecEOf m.dmem (off (rspOf m) 496) p.toList",
    .notChecked "c2:EsAt.NoWrap" "needs ksAtB: NoWrap (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (24 * w.toList.length)",
    .notChecked "c2:EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (flatMap toBytes w.toList)",
    .notChecked "c2:size" "needs the ghosts' values (read by their At-checks): p.size = 2 ^ p.size.log2",
    .notChecked "c2:size#2" "needs the ghosts' values (read by their At-checks): w.size = p.size",
    .notChecked "c2:ite" "needs the ghosts' values (read by their At-checks): if level = 0 then next.fold ≤ p.size.log2 else current.fold + next.fold ≤ p.size.log2"] }

/-!
# C10.07

`DeploymentTargets.C10.GrindAndQueryOrder`. The first query grind (`terminal = false`): the premises are on the state at the call of `grind` (the first call in `recursive_prover_with_prepared_basis`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `height : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `count : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => match grind keccakF1600 (transcriptState sp proof openings) queryGrindingBits with | none => (st.pc = if terminal = true then label! ".LWhirRecursiveProverWithPreparedBasis_1380" else label! ".LWh
-/

def w3C1007 : Row := Row.gid {
  id := "C10.07"
  thm := "DeploymentTargets.C10.GrindAndQueryOrder"
  work := ["C10.07"]
  stops := [atD "grind" recCode (callIdx recCode grindSym 0)]
  premises := [
    codeAt (symOf recCode) "grind",
    keyed (rtPreAt "grind" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    atStop "grind" "ite" (fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 656) 8 && decide (2 ≤ frameWordAt s 656) && isPow2 (frameWordAt s 656) && decide (frameWordAt s 656 ≤ 2 ^ 63)) (fun s ↦ s!"word at rsp + 656 = {frameWordAt s 656}") "height := log2 of the word",
    .notChecked "lt" "needs a check of this clause: (if terminal = true then wordOf m.dmem (off (rspOf m) 928) 8 - 1 else wordOf m.dmem (off (rspOf m) 48) 8) <…",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): count < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off (ofNat 64 (if terminal = true then wordOf m.dmem (off (ofNat 64 (wordOf m.dmem (off (rs…",
    .notChecked "lt#2" "needs the ghosts' values (read by their At-checks): 0 < height",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): height ≤ 63",
    .notChecked "lt#3" "needs the ghosts' values (read by their At-checks): 0 < count"] }

/-!
# C10.07:terminal

`DeploymentTargets.C10.GrindAndQueryOrder`. The second query grind (`terminal = true`): the premises are on the state at the second call of `grind`.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `height : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `count : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => match grind keccakF1600 (transcriptState sp proof openings) queryGrindingBits with | none => (st.pc = if terminal = true then label! ".LWhirRecursiveProverWithPreparedBasis_1380" else label! ".LWh
-/

def w3C1007Terminal : Row := Row.gid {
  id := "C10.07:terminal"
  thm := "DeploymentTargets.C10.GrindAndQueryOrder"
  work := ["C10.07"]
  stops := [atD "grind" recCode (callIdx recCode grindSym 1)]
  premises := [
    codeAt (symOf recCode) "grind",
    keyed (rtPreAt "grind" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    atStop "grind" "ite" (fun s ↦ decide (2 ≤ regNat s "r13") && isPow2 (regNat s "r13") && decide (regNat s "r13" ≤ 2 ^ 63)) (fun s ↦ s!"r13 = {regNat s "r13"}") "height := log2 of r13",
    .notChecked "lt" "needs a check of this clause: (if terminal = true then wordOf m.dmem (off (rspOf m) 928) 8 - 1 else wordOf m.dmem (off (rspOf m) 48) 8) <…",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): count < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off (ofNat 64 (if terminal = true then wordOf m.dmem (off (ofNat 64 (wordOf m.dmem (off (rs…",
    .notChecked "lt#2" "needs the ghosts' values (read by their At-checks): 0 < height",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): height ≤ 63",
    .notChecked "lt#3" "needs the ghosts' values (read by their At-checks): 0 < count"] }

/-!
# C10.08

`DeploymentTargets.C10.AuthenticateL0`. The L0 authentication from the return of the first query-powers call (`cuts.queryPowers.next`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun fetched => fetched.pc = cuts.l0Rows.next ∧ (∃ ptr, VecKAt fetched.data.dmem (off (rspOf m) 256) ptr (flatMap (stackTree a.μ a.ρ a.stack).word (fetchedPositions (cutOf (stackTree a.μ a.ρ a.stack) …
-/

def w3C1008 : Row := Row.gid {
  id := "C10.08"
  thm := "DeploymentTargets.C10.AuthenticateL0"
  work := ["C10.08"]
  stops := [atD "powers" recCode (callIdx recCode queryPowersSym 0 + 1)]
  premises := [
    codeAt (symOf recCode) "powers",
    keyed (rtPreAt "powers" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m a.ps a.sponge a.proof a.openings",
    .notChecked "toNat" "needs a check of this clause: a.ps.toNat = wordOf m.dmem (off (rspOf m) 7824) 8",
    atStop "powers" "Ne" (fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 72) 8 && frameWordAt s 72 != 18446744073709551615) (fun s ↦ s!"rsp = {regNat s "rsp"}"),
    keyed (frameRangeAt "powers" "" 1864 8) "toNat#2",
    .notChecked "ProverDataAt.CodewordAt" "needs extBackingB: CodewordAt m.dmem a.data (a.μ - 6 + a.ρ) a.ρ (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6))) (laneMsg a.stack…",
    .notChecked "ProverDataAt.NttAt" "needs extBackingB: NttAt m.dmem (off a.data 72) a.dataBufs.ev a.dataBufs.tb (a.μ - 6 + a.ρ)",
    .notChecked "ProverDataAt.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem (off a.data 120) a.dataBufs.nodes (a.μ - 6 + a.ρ) (cutOf (a.μ - 6 + a.ρ)) (committedWord a…",
    .notChecked "ProverDataAt.UsizeAt" "needs usizeAtB: UsizeAt m.dmem (off a.data 160) (rowWordsOf (a.stack.length / 2 ^ (a.μ - 6)))",
    .notChecked "forall" "needs vecAtB: wordOf m.dmem a.data 8 = 2 → VecKAt m.dmem a.stackVec a.stackBuf a.stack",
    .notChecked "UsizesAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap qsPtr (8 * qs.length)",
    .notChecked "UsizesAt.forall" "needs usizeAtB: ∀ (i : ℕ) (h : i < qs.length), UsizeAt m.dmem (off qsPtr (8 * i)) qs[i]",
    .notChecked "forall#2" "needs the ghosts' values (read by their At-checks): ∀ q ∈ qs, q < 2 ^ (stackTree a.μ a.ρ a.stack).height",
    .notChecked "forall#3" "needs the ghosts' values (read by their At-checks): ∀ block ∈ a.owned, block ∈ σ.live"] }

/-!
# C10.09

`DeploymentTargets.C10.AuthenticateDeeper`. The first call of `LigeroWitness::open` (`terminal = false`): the premises are on the state at the call.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `cols : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `rate : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun entered => entered.pc = addrOf cuts.ligeroBase ∧ (retOf entered.data = if terminal = true then cuts.terminalOpen.next else cuts.nonterminalOpen.next) ∧ Eventually (step1 exe) (fun fetched => fetched.pc 
-/

def w3C1009 : Row := Row.gid {
  id := "C10.09"
  thm := "DeploymentTargets.C10.AuthenticateDeeper"
  work := ["C10.09"]
  stops := [atD "open" recCode (callIdx recCode ligeroOpenSym 0)]
  premises := [
    codeAt (symOf recCode) "open",
    keyed (rtPreAt "open" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "ExtBacking.lt" "needs a check of this clause: wordOf m.dmem codeword 8 < 2",
    .notChecked "ExtBacking.CodewordAt" "needs extBackingB: CodewordAt m.dmem codeword (cols + rate) rate (3 * 2 ^ k) (fun c => map (fun x => wordAt p (x * (3 * 2 ^ k)…",
    .notChecked "ExtBacking.NttAt" "needs extBackingB: NttAt m.dmem ntt b.ev b.tb (cols + rate)",
    .notChecked "ExtBacking.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem treePtr b.nodes (cols + rate) (cutOf (cols + rate)) (ligeroCommitExt p cols k rate)",
    .notChecked "reg" "the ghost rowsOut is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost codeword is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost qsPtr is read from register rdx: it has no value to compare with",
    .notChecked "toNat" "the ghost qs.length is read from register rcx: it has no value to compare with",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): 2 ^ (cols + rate) < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off codeword 160) (wordBytes (2 ^ (cols + rate)).toUInt64)",
    .notChecked "UsizeAt#2.lt" "needs the ghosts' values (read by their At-checks): 2 ^ k < 2 ^ 64",
    .notChecked "UsizeAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem (off codeword 168) (wordBytes (2 ^ k).toUInt64)",
    .notChecked "UsizesAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap qsPtr (8 * qs.length)",
    .notChecked "UsizesAt.forall" "needs usizeAtB: ∀ (i : ℕ) (h : i < qs.length), UsizeAt m.dmem (off qsPtr (8 * i)) qs[i]",
    .notChecked "forall" "needs the ghosts' values (read by their At-checks): ∀ q ∈ qs, q < 2 ^ (cols + rate)",
    .notChecked "Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem rowsOut 48"] }

/-!
# C10.09:terminal

`DeploymentTargets.C10.AuthenticateDeeper`. The second call of `LigeroWitness::open` (`terminal = true`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `cols : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `rate : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun entered => entered.pc = addrOf cuts.ligeroBase ∧ (retOf entered.data = if terminal = true then cuts.terminalOpen.next else cuts.nonterminalOpen.next) ∧ Eventually (step1 exe) (fun fetched => fetched.pc 
-/

def w3C1009Terminal : Row := Row.gid {
  id := "C10.09:terminal"
  thm := "DeploymentTargets.C10.AuthenticateDeeper"
  work := ["C10.09"]
  stops := [atD "open" recCode (callIdx recCode ligeroOpenSym 1)]
  premises := [
    codeAt (symOf recCode) "open",
    keyed (rtPreAt "open" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "ExtBacking.lt" "needs a check of this clause: wordOf m.dmem codeword 8 < 2",
    .notChecked "ExtBacking.CodewordAt" "needs extBackingB: CodewordAt m.dmem codeword (cols + rate) rate (3 * 2 ^ k) (fun c => map (fun x => wordAt p (x * (3 * 2 ^ k)…",
    .notChecked "ExtBacking.NttAt" "needs extBackingB: NttAt m.dmem ntt b.ev b.tb (cols + rate)",
    .notChecked "ExtBacking.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem treePtr b.nodes (cols + rate) (cutOf (cols + rate)) (ligeroCommitExt p cols k rate)",
    .notChecked "reg" "the ghost rowsOut is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost codeword is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost qsPtr is read from register rdx: it has no value to compare with",
    .notChecked "toNat" "the ghost qs.length is read from register rcx: it has no value to compare with",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    .notChecked "UsizeAt.lt" "needs the ghosts' values (read by their At-checks): 2 ^ (cols + rate) < 2 ^ 64",
    .notChecked "UsizeAt.BytesAt" "needs ksAtB: BytesAt m.dmem (off codeword 160) (wordBytes (2 ^ (cols + rate)).toUInt64)",
    .notChecked "UsizeAt#2.lt" "needs the ghosts' values (read by their At-checks): 2 ^ k < 2 ^ 64",
    .notChecked "UsizeAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem (off codeword 168) (wordBytes (2 ^ k).toUInt64)",
    .notChecked "UsizesAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap qsPtr (8 * qs.length)",
    .notChecked "UsizesAt.forall" "needs usizeAtB: ∀ (i : ℕ) (h : i < qs.length), UsizeAt m.dmem (off qsPtr (8 * i)) qs[i]",
    .notChecked "forall" "needs the ghosts' values (read by their At-checks): ∀ q ∈ qs, q < 2 ^ (cols + rate)",
    .notChecked "Mapped" "needs mappedAtB (exists: with the ghost address): Mapped m.dmem rowsOut 48"] }

/-!
# C10.10

`DeploymentTargets.C10.InduceAndRecurse`. The induction from block 712 to block 339.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `eq : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `rows : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ood : E`: a ghost: read from the record where a premise names its words, else chosen.
- `lam : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `eqPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `chunk : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c1:glue w claim [(eq, ood), (queryTableA p.size.log2 qs (powers lam qs.length), foldl (fun s x => match x with | (i, wt) => s + wt * foldRow (rows.extract (i * 2 ^ level.fold) ((i + 1) * 2 ^ level.fold)).toList rs) 0 ((range qs.le
- c2:Eventually (step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_339" ∧ (fun m m' => VecEOf m'.dmem (off (rspOf m) 496) p.toList ∧ EsAt m'.dmem (ofNat 64 (wordOf m'.dmem (off (rspOf m) 464) 8)) (zipWit …
-/

def w3C1010 : Row := Row.gid {
  id := "C10.10"
  thm := "DeploymentTargets.C10.InduceAndRecurse"
  work := ["C10.10"]
  stops := [atBlock "b712" 712]
  premises := [
    codeAt (symOf recCode) "b712",
    .notChecked "c1:lt" "needs the ghosts' values (read by their At-checks): 0 < chunk",
    .notChecked "c1:size" "needs the ghosts' values (read by their At-checks): w.size = 2 ^ p.size.log2",
    .notChecked "c1:size#2" "needs the ghosts' values (read by their At-checks): eq.size = w.size",
    keyed (rtPreAt "b712" "") "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack",
    .notChecked "c2:RtPre.Inv" "a free predicate",
    keyed (frameRangeAt "b712" "" 224 8) "c2:toNat",
    keyed (frameRangeAt "b712" "" 1864 8) "c2:toNat#2",
    .notChecked "c2:EsAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap rowsPtr (24 * rows.toList.length)",
    .notChecked "c2:EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem rowsPtr (flatMap toBytes rows.toList)",
    .notChecked "c2:UsizesAt.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap qsPtr (8 * qs.length)",
    .notChecked "c2:UsizesAt.forall" "needs usizeAtB: ∀ (i : ℕ) (h : i < qs.length), UsizeAt m.dmem (off qsPtr (8 * i)) qs[i]",
    .notChecked "c2:VecEOf" "needs vecAtB: VecEOf m.dmem (off (rspOf m) 496) p.toList",
    .notChecked "c2:EsAt#2.NoWrap" "needs ksAtB: NoWrap (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (24 * w.toList.length)",
    .notChecked "c2:EsAt#2.BytesAt" "needs ksAtB: BytesAt m.dmem (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (flatMap toBytes w.toList)",
    .notChecked "c2:EsAt#3.NoWrap" "needs the ghosts' values (read by their At-checks): NoWrap eqPtr (24 * eq.toList.length)",
    .notChecked "c2:EsAt#3.BytesAt" "needs ksAtB: BytesAt m.dmem eqPtr (flatMap toBytes eq.toList)",
    .notChecked "c2:EAt" "needs esAtB: EAt m.dmem (off (rspOf m) 2656) lam",
    .notChecked "c2:size" "needs the ghosts' values (read by their At-checks): p.size = 2 ^ p.size.log2",
    .notChecked "c2:size#2" "needs the ghosts' values (read by their At-checks): w.size = p.size",
    .notChecked "c2:size#3" "needs the ghosts' values (read by their At-checks): eq.size = p.size",
    .notChecked "c2:le" "needs the ghosts' values (read by their At-checks): next.fold ≤ p.size.log2",
    .notChecked "c2:size#4" "needs the ghosts' values (read by their At-checks): rows.size = qs.length * 2 ^ level.fold",
    .notChecked "c2:length" "needs the ghosts' values (read by their At-checks): rs.length = level.fold",
    .notChecked "c2:length#2" "needs the ghosts' values (read by their At-checks): qs.length = level.queries",
    .notChecked "c2:forall" "needs the ghosts' values (read by their At-checks): ∀ q ∈ qs, q < 2 ^ (p.size.log2 + level.logInvRate)",
    .notChecked "c2:ExtBacking.lt" "needs a check of this clause: wordOf m.dmem (off (rspOf m) 2688) 8 < 2",
    .notChecked "c2:ExtBacking.CodewordAt" "needs extBackingB: CodewordAt m.dmem (off (rspOf m) 2688) (p.size.log2 - next.fold + next.logInvRate) next.logInvRate (3 * 2 ^…",
    .notChecked "c2:ExtBacking.NttAt" "needs extBackingB: NttAt m.dmem (off (rspOf m) 2760) b.ev b.tb (p.size.log2 - next.fold + next.logInvRate)",
    .notChecked "c2:ExtBacking.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem (off (rspOf m) 2808) b.nodes (p.size.log2 - next.fold + next.logInvRate) (cutOf (p.size.lo…"] }

/-!
# C10.11

`DeploymentTargets.C10.TerminalBehavior`. The terminal level, from block 1292.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `terminal : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oracleMsg : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => (st.pc = cuts.recursiveCall.next ∧ rspOf st.data = rspOf m + 7824#64 ∧ match grind keccakF1600 (addScalars keccakF1600 (transcriptState sp proof openings) p.toList) queryGrin …
-/

def w3C1011 : Row := Row.gid {
  id := "C10.11"
  thm := "DeploymentTargets.C10.TerminalBehavior"
  work := ["C10.11"]
  stops := [atBlock "b1292" 1292]
  premises := [
    codeAt (symOf recCode) "b1292",
    keyed (rtPreAt "b1292" "") "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack",
    .notChecked "RtPre.Inv" "a free predicate",
    .notChecked "StateBuffers" "needs proverStateAtB: StateBuffers σ m ps sp proof openings",
    keyed (frameRangeAt "b1292" "" 7816 8) "WordAt.Mapped",
    atHost "b1292" "WordAt.wordOf" (fun h s ↦ letI : Host := h
      match @placeOf h openCode with
      | some k => wordAtB s (reg64 s "rsp" + BitVec.ofNat 64 7816) 8 (Host.addrOf (k + callIdx openCode (symOf recCode) 0 + 1)).toBitVec.toNat
      | none => false) (fun _ s ↦ s!"rsp = {regNat s "rsp"}"),
    keyed (frameRangeAt "b1292" "" 7824 8) "toNat",
    .notChecked "eq_codeword" "the ghost codeword is the address rsp + 1680: chosen",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    .notChecked "VecEOf" "needs vecAtB: VecEOf m.dmem (off (rspOf m) 496) p.toList",
    .notChecked "EsAt.NoWrap" "needs ksAtB: NoWrap (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (24 * w.toList.length)",
    .notChecked "EsAt.BytesAt" "needs ksAtB: BytesAt m.dmem (ofNat 64 (wordOf m.dmem (off (rspOf m) 464) 8)) (flatMap toBytes w.toList)",
    .notChecked "ExtBacking.lt" "needs a check of this clause: wordOf m.dmem codeword 8 < 2",
    .notChecked "ExtBacking.CodewordAt" "needs extBackingB: CodewordAt m.dmem codeword (p.size.log2 + terminal.logInvRate) terminal.logInvRate (3 * 2 ^ terminal.fold) …",
    .notChecked "ExtBacking.NttAt" "needs extBackingB: NttAt m.dmem ntt bufs.ev bufs.tb (p.size.log2 + terminal.logInvRate)",
    .notChecked "ExtBacking.CutTreeAt" "needs cutTreeAtB: CutTreeAt m.dmem treePtr bufs.nodes (p.size.log2 + terminal.logInvRate) (cutOf (p.size.log2 + terminal.logI…",
    .notChecked "le" "needs the ghosts' values (read by their At-checks): p.size.log2 ≤ residualMaxLog",
    .notChecked "size" "needs the ghosts' values (read by their At-checks): oracleMsg.size = 2 ^ (p.size.log2 + terminal.fold)",
    .notChecked "size#2" "needs the ghosts' values (read by their At-checks): p.size = 2 ^ p.size.log2",
    .notChecked "size#3" "needs the ghosts' values (read by their At-checks): w.size = p.size",
    .notChecked "lt" "needs the ghosts' values (read by their At-checks): 0 < terminal.queries"] }

/-!
# C10.12

`DeploymentTargets.C10.OpeningReturn`. `open_batch_mixed_whir_stacked`'s entry (`OpenPre`) to its return.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (step1 exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ OpenPost rt S σ threads pool wp cell tb sc a m st.data ∧ (Accepts a.program (some a.script) a.sponge a.trees → match proveFrom keccakF1600 a.prog
-/

def w3C1012 : Row := Row.gid {
  id := "C10.12"
  thm := "DeploymentTargets.C10.OpeningReturn"
  work := ["C10.12"]
  stops := [entryStop openCode]
  premises := [
    codeAt (symOf openCode) "entry",
    keyed (rtPreAt "entry" "") "OpenPre.RtPre",
    .notChecked "OpenPre.PoolReady" "needs poolReadyB: PoolReady σ threads pool wp cell sc m.dmem",
    keyed (rspModAt "entry" "" 16 8) "OpenPre.eq_hMod",
    keyed (dfAt "entry" "") "OpenPre.df",
    .notChecked "OpenPre.CalleesPre" "needs calleesPreB: CalleesPre S σ threads pool wp tb cell openTables (a.regions ++ a.owned ++ a.psBufs.blocks ++ sc.regions th…",
    .notChecked "OpenPre.VtablesAt" "needs vtablesAtB: VtablesAt m.dmem openVtables",
    .notChecked "OpenPre.reg" "the ghost a.ps is read from register rdi: it has no value to compare with",
    .notChecked "OpenPre.ProverStateAt" "needs proverStateAtB: ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs",
    .notChecked "OpenPre.toNat" "the ghost a.μ is read from register rsi: it has no value to compare with",
    .notChecked "OpenPre.ladder" "needs the ghosts' values (read by their At-checks): ladder a.μ a.ρ = some a.levels",
    .notChecked "OpenPre.reg#2" "the ghost a.stackVec is read from register rdx: it has no value to compare with",
    .notChecked "OpenPre.VecKAt" "needs vecAtB: VecKAt m.dmem a.stackVec a.stackBuf a.stack",
    .notChecked "OpenPre.length" "needs the ghosts' values (read by their At-checks): a.stack.length = a.nLanes * 2 ^ (a.μ - 6)",
    .notChecked "OpenPre.le" "needs the ghosts' values (read by their At-checks): 1 ≤ a.nLanes",
    .notChecked "OpenPre.le#2" "needs the ghosts' values (read by their At-checks): a.nLanes ≤ 64",
    .notChecked "OpenPre.reg#3" "the ghost a.data is read from register rcx: it has no value to compare with",
    .notChecked "OpenPre.ProverDataAt" "needs proverDataAtB: ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack",
    .notChecked "OpenPre.reg#4" "the ghost a.config is read from register r8: it has no value to compare with",
    .notChecked "OpenPre.WhirConfigAt" "needs whirConfigAtB: WhirConfigAt m.dmem a.config a.configBufs a.levels",
    .notChecked "OpenPre.reg#5" "the ghost a.claims is read from register r9: it has no value to compare with",
    .notChecked "OpenPre.stackArg" "needs a check of this clause: stackArg m 1 = a.rest.length",
    .notChecked "OpenPre.StackClaimsAt" "needs stackClaimsAtB: StackClaimsAt m.dmem a.claims a.claimPtrs (map (pointOf a.μ) a.rest)",
    .notChecked "OpenPre.forall" "needs the ghosts' values (read by their At-checks): ∀ d ∈ a.rest, Sliced a.μ d",
    .notChecked "OpenPre.stackArg#2" "needs a check of this clause: stackArg m 2 = a.ring.toNat",
    .notChecked "OpenPre.RingOpenAt" "needs ringOpenAtB: RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices",
    .notChecked "OpenPre.length#2" "needs the ghosts' values (read by their At-checks): a.point.length = (a.layout.placement qkeccak).variableCount",
    .notChecked "OpenPre.le#3" "needs the ghosts' values (read by their At-checks): (a.layout.placement qkeccak).variableCount ≤ a.μ",
    .notChecked "OpenPre.length#3" "needs the ghosts' values (read by their At-checks): a.slices.length = 64",
    .notChecked "OpenPre.stackLog" "needs the ghosts' values (read by their At-checks): a.layout.stackLog = a.μ",
    .notChecked "OpenPre.stackLanes" "needs the ghosts' values (read by their At-checks): a.layout.stackLanes = a.nLanes",
    keyed (frameRangeAt "entry" "" 8 16) "OpenPre.Mapped",
    .notChecked "OpenPre.forall#2" "needs the ghosts' values (read by their At-checks): ∀ b ∈ a.owned, b ∈ σ.live",
    .notChecked "OpenPre.forall#3" "needs a check of this clause: ∀ b ∈ a.taken m.dmem, b ∈ a.owned",
    .notChecked "OpenPre.forall#4" "needs the ghosts' values (read by their At-checks): ∀ b ∈ a.psBufs.blocks, b ∈ σ.live",
    .notChecked "OpenPre.Regions" "needs regionsB: Regions σ m S (a.regions ++ a.owned ++ a.psBufs.blocks)",
    .notChecked "OpenPre.ScratchPre" "needs the ghosts' values (read by their At-checks): ScratchPre threads sc (a.regions ++ a.owned ++ a.psBufs.blocks ++ tableRegions (openTables ++ calleeTables))",
    .notChecked "OpenPre.SharedApart" "needs sharedApartB: SharedApart σ S pool wp threads cell sc (a.regions ++ a.owned ++ a.psBufs.blocks) m"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
