module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenSlotWeights
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
public import ProverX64V3Clmul.BitFold.Spec

/-!
# C9.09d on a record: the weight scan, `BitFold::new` and `slot_weights`

`ProverFv.Draft.C9.WeightScanAndBitTables` (draft `C9Kernels.lean`, text only): three statements.

- `c1`: `Witness::prove` at its entry (`c.m0`, the stop `entry`) and the cut at directive 267 (`st`, the stop `cut267`): the scan's precondition `Entry c` and the hypothesis `At2 … c267`. The row checks the parts of `Entry` that the registers, the stack and the memory decide at the entry; the others are OPEN:
  they need the call record `c`'s words, the pool, the dispatch's tables and the cut's ghosts (`g`).
- `c2`: `BitFold::new` at its entry (`b2`): `NewPre`; the stack `newStack S` with `S` chosen `0`; `ws` is the words at RSI (a ghost read from memory).
- `c3`: `slot_weights` at its entry (`b3`): the registers and constants of `SwPre`; `S`, `Sc` chosen; the shape's `nLog` and `depth` are RSI and RDX, `first` and `count` R8 and R9. What is about the dispatch's tables (`X`, `lines`, `Shared`, `W`) and the claim's value (`c`) is OPEN.

What the theorem claims besides (not premises; no run decides it): the scan reaches the cut at 702 or a stop; `BitFold::new` and `slot_weights` return with their posts.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.SlotWeights ProverX64V3Clmul.BitFold

@[expose] public section

def c909w (key : String) (l : Label) (n v : Nat) : Premise :=
  { name := key, stops := ["b3"]
    check := fun c ↦ c.at "b3" fun s ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (wordAtB s (Kraken.label! l).toBitVec n v) s!"{l}", "") }

def rowD9_09 : Row where
  id := "C9.09d"
  thm := "ProverFv.Draft.C9.WeightScanAndBitTables"
  work := ["C9.09d"]
  stops := [
    entryStop ProverX64V3Clmul.KeccakGkr.WitnessProve.code,
    afterD "cut267" ProverX64V3Clmul.KeccakGkr.WitnessProve.code 267 "entry",
    { id := "b2", sym := some (symOf ProverX64V3Clmul.Field.BitFoldNew.code), directive := some 0 },
    { id := "b3", sym := some (symOf ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code), directive := some 0 }]
  premises := [
    placedP "c1:Placed" ProverX64V3Clmul.KeccakGkr.WitnessProve.code,
    placedP "c2:Placed" ProverX64V3Clmul.Field.BitFoldNew.code,
    placedP "c3:Placed" ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code,
    .notChecked "c1:Entry.rt" "needs the check of: RtPre c.rt (c.S + proveFrame) c.σ c.m0",
    .notChecked "c1:Entry.big" "needs the check of: 8 ≤ c.S",
    dfAt "entry" "" |> fun p ↦ C9C11.keyed p "c1:Entry.df",
    C9C11.keyed (rspModAt "entry" "" 16 8) "c1:Entry.rsp16",
    .notChecked "c1:Entry.got" "needs the check of: GotAt c.m0 (c.S + proveFrame) [] gotSyms",
    .notChecked "c1:Entry.shape" "needs the check of: c.w.shape.Valid",
    .notChecked "c1:Entry.inst" "needs the check of: c.output.instance.length = c.w.shape.nLog",
    .notChecked "c1:Entry.bws" "needs the check of: c.output.blockWeights.size = 64 * 2 ^ log2Ceil (25 * (24 / c.w.shape.depth))",
    .notChecked "c1:Entry.block" "needs the check of: c.committed.size = 2 ^ (c.w.shape.nLog + log2Ceil (25 * (24 / c.w.shape.depth)))",
    .notChecked "c1:Entry.ps" "needs the check of: ProverStateAt c.σ c.m0.dmem (reg c.m0 rdx) c.sp c.pf c.os c.h",
    .notChecked "c1:Entry.witness" "needs the check of: WitnessMAt c.Rd c.m0.dmem (reg c.m0 rsi) c.w",
    .notChecked "c1:Entry.committed" "needs the check of: (reg c.m0 r8).toNat = c.committed.size ∧ SliceAt 8 8 (KAt c.Rd) c.m0.dmem (reg c.m0 rcx).toNat c.committed.toList",
    .notChecked "c1:Entry.output" "needs the check of: OutputClaimAt c.Rd c.m0.dmem (reg c.m0 r9) c.output.instance c.output.weights c.output.blockWeights.toList c.output.value",
    .notChecked "c1:Entry.objs" "needs the check of: ∀ q ∈ [(reg c.m0 rsi, 88), (reg c.m0 r9, 96)], NoWrap q.1 q.2 ∧ ∀ i < q.2, c.Rd (q.1 + ofNat 64 i) ∧ (get? c.m0.dmem (q.1 + ofNat 64 i)).isSome = true",
    C9C11.keyed (mappedAt "entry" "" "rdi" 48) "c1:Entry.outMap",
    C9C11.keyed (onStop "entry" "" ["rdx"] fun s ↦ mappedAtB s (reg64 s "rdx") ProverAsm.Statement.TranscriptTier.psSize) "c1:Entry.psMap",
    { name := "c1:Entry.gotApart", stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦ c.onHost fun h ↦ (verdictOf (gotApartL (labelsOnce h) (reg64 s "rdi") 48 && gotApartL (labelsOnce h) (reg64 s "rdx") ProverAsm.Statement.TranscriptTier.psSize) s!"rdi = {regNat s "rdi"}, rdx = {regNat s "rdx"}", "") },
    .notChecked "c1:Entry.rc" "needs the check of: RcAt c.m0.dmem",
    .notChecked "c1:Entry.apart" "needs the check of: Disjoint (stackRegion c.m0 (c.S + proveFrame) :: (reg c.m0 rdi, 48) :: (rcAddr, rcSize) :: (reg c.m0 rdx, ProverAsm.Statement.TranscriptTier.psSize) :: c.h.blocks)",
    .notChecked "c1:Entry.outOwn" "needs the check of: ∀ (p : BitVec 64), InRange (reg c.m0 rdi) 48 p ∨ InRange rcAddr rcSize p ∨ InRange (reg c.m0 rdx) ProverAsm.Statement.TranscriptTier.psSize p → ¬c.σ.own p",
    .notChecked "c1:Entry.rd" "needs the check of: ∀ (p : BitVec 64), c.Rd p → ¬c.σ.own p ∧ ¬scratchRet c.m0 (c.S + proveFrame) p ∧ ¬InRange (reg c.m0 rdi) 48 p ∧ ¬InRange (reg c.m0 rdx) ProverAsm.Statement.TranscriptTier.psSize p ∧ ¬In",
    .notChecked "c1:Entry.rdMap" "needs the check of: ∀ (p : BitVec 64), c.Rd p → (get? c.m0.dmem p).isSome = true",
    .notChecked "c1:Entry.pool" "needs the check of: 2 ≤ c.X.T → ∃ p wp, PoolAt p wp c.X.T c.m0.dmem",
    .notChecked "c1:Entry.disp" "needs the check of: DispAt c.X c.σ c.lines c.m0.dmem",
    .notChecked "c1:Entry.stackX" "needs the check of: ∀ (q : BitVec 64), scratchRet c.m0 (c.S + proveFrame) q → ¬c.X.Shared c.lines c.m0.dmem q",
    .notChecked "c1:Entry.there" "needs the check of: 2 ≤ c.X.T → c.X.There c.σ c.lines c.m0.dmem",
    .notChecked "c1:Entry.objX" "needs the check of: ∀ (q : BitVec 64), InRange (reg c.m0 rdi) 48 q ∨ InRange rcAddr rcSize q ∨ InRange (reg c.m0 rdx) ProverAsm.Statement.TranscriptTier.psSize q ∨ InRegions c.h.blocks q → ¬c.X.Shared c.li",
    .notChecked "c1:Entry.rdX" "needs the check of: ∀ (q : BitVec 64), c.Rd q → ¬c.X.Shared c.lines c.m0.dmem q ∧ GotApart q 1",
    .notChecked "c1:Entry.one" "needs the check of: ConstAt c.Rd c.m0.dmem ProverX64V3Clmul.Mle.FillDbl.oneConst 16 1",
    .notChecked "c1:Entry.s32" "needs the check of: ConstAt c.Rd c.m0.dmem ProverX64V3Clmul.Mle.FillDbl.spill32 32 ProverX64V3Clmul.Mle.FillDbl.spill32Word ∧ (addrOf spill32).toNat % 32 = 0",
    .notChecked "c1:Entry.s16" "needs the check of: ConstAt c.Rd c.m0.dmem ProverX64V3Clmul.Mle.FillDbl.spill16 16 ProverX64V3Clmul.Mle.EqEval.spillWord ∧ (addrOf spill16).toNat % 16 = 0",
    .notChecked "c1:Entry.table" "needs the check of: ConstAt c.Rd c.m0.dmem tableLabel 16 ProverX64V3Clmul.Mle.EqEval.spillWord ∧ (addrOf tableLabel).toNat % 16 = 0",
    .notChecked "c1:Entry.eqStack" "needs the check of: frameBytes + frameSize + stackFor c.w.shape.nLog c.Sc ≤ c.S",
    .notChecked "c1:Entry.hSc" "needs the check of: 160 ≤ c.Sc",
    .notChecked "c1:Entry.nLog59" "needs the check of: c.w.shape.nLog < 59",
    .notChecked "c1:Entry.t220" "needs the check of: ConstAt c.Rd c.m0.dmem redLabel 16 ProverX64V3Clmul.Mle.EqEval.spillWord ∧ (addrOf redLabel).toNat % 16 = 0",
    .notChecked "c1:Entry.perm" "needs the check of: ConstAt c.Rd c.m0.dmem permLabel 512 permValue",
    .notChecked "c1:Entry.masks" "needs the check of: ∀ N ∈ chunkCounts, ConstAt c.Rd c.m0.dmem (maskLabel N) 1 15",
    .notChecked "c1:Entry.vt" "needs the check of: ProveVt c.Rd c.m0.dmem foldsVt foldsTramp",
    .notChecked "c1:Entry.vtS" "needs the check of: ProveVt c.Rd c.m0.dmem sumsVt sumsTramp",
    .notChecked "c1:Entry.vtV" "needs the check of: ProveVt c.Rd c.m0.dmem vVt vTramp",
    contract "c1:ScanH.MallocSpec",
    contract "c1:ScanH.ReallocSpec",
    contract "c1:ScanH.GrowOneSpecFor",
    .notChecked "c1:At2.pc" "needs the check of: st.pc = addrOf (k + i)",
    .notChecked "c1:At2.fixed" "needs the check of: Fixed c.m0 2008 g",
    .notChecked "c1:At2.wf" "needs the check of: (envAt k g st.data).WFRo",
    .notChecked "c1:At2.m" "needs the check of: Match (envAt k g st.data) S st.data",
    .notChecked "c1:At2.kept" "needs the check of: KeptRel (rtRel (RelC c)) c.m0.dmem st.data.dmem",
    .notChecked "c1:At2.frame" "needs the check of: SameOutside c.m0.dmem st.data.dmem fun a => InLim (envAt k g st.data) dirty a ∨ NoH g a ∨ Out c a ∨ Unm c.m0 a",
    .notChecked "c1:At2.outer" "needs the check of: ∀ (r : ℕ) (b : BitVec 64) (n : ℕ), (regions g)[r]? = some (b, n) → r ∉ born → ∀ i < n, ¬Out c (b + ofNat 64 i)",
    .notChecked "c1:At2.born" "needs the check of: ∀ r ∈ born, ∀ (b : BitVec 64) (n : ℕ), (regions g)[r]? = some (b, n) → ∀ i < n, Out c (b + ofNat 64 i) ∨ get? c.m0.dmem (b + ofNat 64 i) = none",
    .notChecked "c1:At2.p" "needs the check of: P267 c g st.data",
    contract "c2:MallocSpec",
    contract "c2:MemsetSpec",
    contract "c2:MemcpySpec",
    C9C11.rtPreN "b2" "c2:pre.NewPre.RtPre" (newStack 0),
    C9C11.keyed (dfAt "b2" "") "c2:pre.NewPre.df",
    C9C11.keyed (rspModAt "b2" "" 16 8) "c2:pre.NewPre.eq_hMod",
    onStop "b2" "c2:pre.NewPre.toNat" ["rdx"] fun _ ↦ true,
    onStop "b2" "c2:pre.NewPre.BytesAt" ["rsi", "rdx"] fun s ↦ mappedAtB s (reg64 s "rsi") (24 * regNat s "rdx"),
    onStop "b2" "c2:pre.NewPre.OffStack" ["rsi", "rdx"] fun s ↦ offStackRangeB s (newStack 0) (reg64 s "rsi") (24 * regNat s "rdx"),
    onStop "b2" "c2:pre.NewPre.Mapped" ["rdi"] fun s ↦ mappedAtB s (reg64 s "rdi") outBytes,
    onStop "b2" "c2:pre.NewPre.OffStack#2" ["rdi"] fun s ↦ offStackRangeB s (newStack 0) (reg64 s "rdi") outBytes,
    C9C11.keyed (gotApartAt "b2" "" "rdi" outBytes) "c2:pre.NewPre.GotApart",
    onStop "b2" "c2:pre.NewPre.Apart" ["rdi", "rsi", "rdx"] fun s ↦ apartB (reg64 s "rdi") outBytes (reg64 s "rsi") (24 * regNat s "rdx"),
    contract "c3:EqTableSpec",
    contract "c3:MallocSpec",
    contract "c3:FreeSpec",
    onStop "b3" "c3:pc" [] fun _ ↦ true,
    C9C11.rtPreN "b3" "c3:SwPre.rt" (frameBytes),
    C9C11.keyed (dfAt "b3" "") "c3:SwPre.df",
    C9C11.keyed (rspModAt "b3" "" 16 8) "c3:SwPre.rsp16",
    onStop "b3" "c3:SwPre.nLog" ["rsi"] fun _ ↦ true,
    onStop "b3" "c3:SwPre.depth" ["rdx"] fun _ ↦ true,
    onStop "b3" "c3:SwPre.depth0" ["rdx"] fun s ↦ decide (0 < regNat s "rdx"),
    onStop "b3" "c3:SwPre.depthLt" ["rdx"] fun s ↦ decide (regNat s "rdx" < 2 ^ 64),
    onStop "b3" "c3:SwPre.nLogLt" ["rsi"] fun s ↦ decide (regNat s "rsi" < 2 ^ 64),
    .notChecked "c3:SwPre.eqLen" "needs the check of: c.point.length - sh.packVars < 59",
    onStop "b3" "c3:SwPre.firstR" ["r8"] fun _ ↦ true,
    onStop "b3" "c3:SwPre.countR" ["r9"] fun _ ↦ true,
    onStop "b3" "c3:SwPre.small" ["r8", "r9"] fun s ↦ decide (regNat s "r8" + regNat s "r9" < 2 ^ 40),
    .notChecked "c3:SwPre.claim" "needs the check of: ClaimAt st.data.dmem (reg st.data rcx) pp wp c",
    C9C11.areaAt "b3" "c3:SwPre.claimA" frameBytes "rcx" 48,
    .notChecked "c3:SwPre.pointA" "needs the check of: Area S σ (W lines st.data.dmem) st.data pp (24 * c.point.length)",
    .notChecked "c3:SwPre.weightsA" "needs the check of: Area S σ (W lines st.data.dmem) st.data wp (24 * c.weights.length)",
    C9C11.areaAt "b3" "c3:SwPre.out" frameBytes "rdi" 24,
    .notChecked "c3:SwPre.outS" "needs the check of: ∀ i < 24, ¬Shared lines st.data.dmem (reg st.data rdi + ofNat 64 i)",
    c909w "c3:SwPre.table" tableLabel 16 ProverX64V3Clmul.Mle.EqEval.spillWord,
    C9C11.labelModAt "b3" "c3:SwPre.table16" tableLabel 16,
    .notChecked "c3:SwPre.tableA" "needs the check of: Area S σ (W lines st.data.dmem) st.data (addrOf tableLabel) 16",
    .notChecked "c3:SwPre.apart" "needs the check of: Pairwise (fun a b => Apart a.1 a.2 b.1 b.2 ∨ a.2 = 0 ∨ b.2 = 0) [(reg st.data rdi, 24), (reg st.data rcx, 48), (pp, 24 * c.point.length), (wp, 24 * c.",
    .notChecked "c3:SwPre.dNotStack" "needs the check of: ∀ (p : BitVec 64), W lines st.data.dmem p → ¬scratchRet st.data (S + frameBytes) p",
    .notChecked "c3:SwPre.dNotGot" "needs the check of: ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W lines st.data.dmem (gotAddr l + ofNat 64 i)",
    .notChecked "c3:SwPre.eqStack" "free: S, Sc, c: the model's stacks and the claim (chosen)",
    .notChecked "c3:SwPre.hSc" "free: Sc, the model's stack of the equality table (chosen)",
    .notChecked "c3:SwPre.pointS" "needs the check of: ∀ i < 24 * c.point.length, ¬Shared lines st.data.dmem (pp + ofNat 64 i)",
    c909w "c3:SwPre.one" ProverX64V3Clmul.Mle.FillDbl.oneConst 16 1,
    .notChecked "c3:SwPre.oneA" "needs the check of: AreaX S σ X lines (W lines st.data.dmem) st.data (addrOf ProverX64V3Clmul.Mle.FillDbl.oneConst) 16",
    c909w "c3:SwPre.s32" ProverX64V3Clmul.Mle.FillDbl.spill32 32 ProverX64V3Clmul.Mle.FillDbl.spill32Word,
    C9C11.labelModAt "b3" "c3:SwPre.s32Al" ProverX64V3Clmul.Mle.FillDbl.spill32 32,
    .notChecked "c3:SwPre.s32A" "needs the check of: AreaX S σ X lines (W lines st.data.dmem) st.data (addrOf spill32) 32",
    c909w "c3:SwPre.s16" ProverX64V3Clmul.Mle.FillDbl.spill16 16 ProverX64V3Clmul.Mle.EqEval.spillWord,
    C9C11.labelModAt "b3" "c3:SwPre.s16Al" ProverX64V3Clmul.Mle.FillDbl.spill16 16,
    .notChecked "c3:SwPre.s16A" "needs the check of: AreaX S σ X lines (W lines st.data.dmem) st.data (addrOf spill16) 16",
    .notChecked "c3:SwPre.disp" "needs the check of: DispAt X σ lines st.data.dmem",
    .notChecked "c3:SwPre.stackX" "needs the check of: ∀ (q : BitVec 64), scratchRet st.data (S + frameBytes) q → ¬Shared lines st.data.dmem q",
    .notChecked "c3:SwPre.there" "needs the check of: 2 ≤ T → There σ lines st.data.dmem",
    .notChecked "c3:SwPre.dW" "needs the check of: ∀ (q : BitVec 64), W lines st.data.dmem q → W lines st.data.dmem q"
    ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
