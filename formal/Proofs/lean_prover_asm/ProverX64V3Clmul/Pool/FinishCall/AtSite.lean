module

public import ProverX64V3Clmul.Pool.FinishCall.AppParts
public import ProverX64V3Clmul.Runtime.PoolSite
public import ProverX64V3Clmul.Runtime.PoolSiteSlots

/-!
# `finish`'s precondition from its call site's facts (x86-64)

`finishPre_of` assembles `FinishPre` (what `finish_spec` takes at `L567`) from what the call site
holds, sorted by where each fact comes from:

- the cut's facts (`HeadPre`, `FixOuts`: `segments::run`'s `AtCut`);
- the dispatching thread's pool environment (`PoolSite`);
- the runtime's state (`RtAt`);
- the frame's place and the stack's bytes (`FrameSite`);
- `steps`' block (`StepsSite`: live, mapped, its bytes `B0`);
- the frame's words `finish` reads at `272`, `984`, `104`, `120` and `992`, the run's counts' `Vec`
  (`rs + 24`), and `steps`' header;
- the rest, by dispatch: `FixRest` (the fixups' dispatch's facts `FixSite` adds to those),
  `CntRest` (the count pass's, beyond `FixSite`'s), `FinRest` (`FinishPre`'s own).

`L < 2 ^ 55` (`FinishPre.L55`, the pair mask's bound) follows from `FixOuts.outLow`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (InLive)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The frame at `R` and its stack of `S` bytes for the calls** (`stk R S`): the frame's place
(`FrameFit`, 16-byte aligned; the fixups' job's chain, the frame's `[704, 1048)`, below `2 ^ 63`,
`FixupsInv.low`); the stack data memory the runtime does not own, apart from its GOT slots and from
every live block. -/
structure FrameSite (S : Nat) (R : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  frame : FrameFit S R
  align : R.toNat % 16 = 0
  frameLow : R.toNat + 1048 ≤ 2 ^ 63
  lowOk : ∀ q, stk R S q → (d.get? q).isSome ∧ ¬ σ.own q
  got : GotApart (R - BitVec.ofNat 64 (S + 8)) (S + 2456)
  stkLive : ∀ q, stk R S q → ¬ InLive σ q

/-- `n` bytes of memory `d` from `a`, as a list (`0` where unmapped). -/
def stepsBytes (d : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0

omit [Kraken.Labels] in
theorem stepsBytes_length (d : DataMem) (a : BitVec 64) (n : Nat) :
    (stepsBytes d a n).length = n := by
  simp [stepsBytes]

omit [Kraken.Labels] in
private theorem some_getD {o : Option UInt8} (h : o.isSome) : o = some (o.getD 0) := by
  cases o with
  | none => cases h
  | some v => rfl

omit [Kraken.Labels] in
/-- Mapped bytes are their list. -/
theorem bytesAt_stepsBytes {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) :
    BytesAt d a (stepsBytes d a n) := by
  intro i hi
  have hi' : i < n := by rwa [stepsBytes_length] at hi
  simp only [stepsBytes, List.getElem_map, List.getElem_range]
  exact some_getD (hm i hi')

/-- **`steps`' block** (`Vec<Lanes>`, 200-byte elements, header `h0`, length `len0`), the runtime at
`σ`: below `2 ^ 63` bytes, holding `B0` (`200 len0` bytes), live, mapped, not wrapping, nonempty. -/
structure StepsSite (σ : RtState) (d : DataMem) (h0 : VecHdr) (len0 : Nat) (B0 : List UInt8) :
    Prop where
  cap63 : 200 * h0.cap.toNat < 2 ^ 63
  bytes : BytesAt d h0.ptr B0
  B0len : B0.length = 200 * len0
  blk : BlocksLive σ d (h0.block 200)
  blkPos : ∀ b ∈ h0.block 200, 0 < b.2

/-- **`steps`' header and block apart from each other and from the outputs** (the header's 24 bytes
at `sv`, the block `h0.block 200`, the `L` outputs' `584 L` bytes at `base`): the header not
wrapping, off the GOT slots and off the block; the outputs off both. -/
structure StepsApart (sv : BitVec 64) (h0 : VecHdr) (base : BitVec 64) (L : Nat) : Prop where
  svNw : NoWrap sv 24
  svGot : GotApart sv 24
  svBlk : ∀ q, InRange sv 24 q → ¬ InRegions (h0.block 200) q
  outSteps : ∀ q, InRange base (584 * L) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q

/-- **The outputs' steps' `Vec`s** (output `j < L` at `outA base j`): its pointer `ln j` at `568`,
its length `nl j` at `576` (`OutAt.lanes`); the `200 (nl j)` bytes from `ln j` (the sources) not
wrapping, off `steps`' header (24 bytes at `sv`) and block. -/
structure OutsSite (base : BitVec 64) (L : Nat) (ln : Nat → BitVec 64) (nl : Nat → Nat)
    (sv : BitVec 64) (h0 : VecHdr) (d : DataMem) : Prop where
  outLn : ∀ j < L, WordAt d (outA base j + 568#64) 8 (ln j).toNat
  outNl : ∀ j < L, WordAt d (outA base j + 576#64) 8 (nl j)
  srcNw : ∀ j < L, NoWrap (ln j) (200 * nl j)
  srcSteps : ∀ j < L, ∀ q, InRange (ln j) (200 * nl j) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q

/-- **The part of `Quiet` a byte has from the call's own state** (the frame at `R` with `S` bytes of
stack, `T` workers' lines `lines`, the runtime at `σ`): data memory, none of the runtime's, none of
its GOT slots, in no line, off the stack. -/
structure QuietBase (R : BitVec 64) (S T : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (d : DataMem) (q : BitVec 64) : Prop where
  m : (d.get? q).isSome
  noOwn : ¬ σ.own q
  got : GotApart q 1
  noLine : ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q
  noStk : ¬ stk R S q

/-- **The rest of `Quiet`**: off the workers' `SCRATCH` cells, `IN_TASK`'s byte and the pool's
memory, in no segment's fixup region and no count slot. -/
structure QuietRest (it : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat)
    (d : DataMem) (q : BitVec 64) : Prop where
  cell : ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q
  it : ¬ InRange it 1 q
  pool : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ¬ PoolMem p wp T d q
  segs : ∀ k < L, ¬ segReg fx k q
  slots : ∀ j < P, ¬ slotReg tot seg L j q

/-- `Quiet` from its two parts. -/
theorem quiet_of {R : BitVec 64} {S : Nat} {it : BitVec 64} {T : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {tot : BitVec 64} {seg : Nat → BitVec 64} {P : Nat}
    {d : DataMem} {q : BitVec 64} (hb : QuietBase R S T σ lines d q)
    (hr : QuietRest it T tbs off fx L tot seg P d q) : Quiet R S it T σ tbs off lines fx L tot seg P d q where
  m := hb.m
  off := ⟨hb.noOwn, hb.got, fun i hi hs ↦ hs.elim (hr.cell i hi) (hb.noLine i hi)⟩
  stk := hb.noStk
  it := hr.it
  pool := hr.pool
  segs := hr.segs
  slots := hr.slots

/-- **`finish`'s read-only objects at the site**, the frame at `R` with `S` bytes of stack: the
`call` words of the fixups' and the count pass's jobs' vtables (holding their trampolines, not
wrapping, off the stack; the count pass's none of the runtime's and off its GOT slots) and the
fixups' jump table (`JTEntryAt`, below `2 ^ 63`). -/
structure FinishRoSite (S : Nat) (R : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  fvt : WordAt d (fixVtA + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! finishFixupsTrampoline).toBitVec.toNat
  fvtNw : NoWrap fixVtA (vtableCall + 8)
  fvtStk : ∀ i < 8, ¬ stk R S (fixVtA + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  cvt : WordAt d cntVtSlot 8 (Kraken.label! finishCountsTrampoline).toBitVec.toNat
  cvtNw : NoWrap (vtA cntVt) (vtableCall + 8)
  cvtStk : ∀ i < 8, ¬ stk R S (cntVtSlot + BitVec.ofNat 64 i)
  cvtOwn : ∀ i < 8, ¬ σ.own (cntVtSlot + BitVec.ofNat 64 i)
  cvtGot : ∀ i < 8, GotApart (cntVtSlot + BitVec.ofNat 64 i) 1
  jt : ∀ i < 6, JTEntryAt d i
  jtLow : ∀ q, InRange (addrOf fixupsJT) 24 q → q.toNat < 2 ^ 63

/-- **The fixups' dispatch's facts beyond the cut, the thread, the runtime, the frame and the
read-only objects** (`FixSite` but `head`, `pub`, `rt`, `outs`, `tls`, `statOff`, `FrameSite`'s and
`FinishRoSite`'s; its `pool` the separations of the site's bytes from a pool `PoolPre` gives): the
futex wake's and `drain`'s stacks, the statics, the cell and `IN_TASK` off the stack, the jump table
no count, the job's bytes (the vtables' slots off `IN_TASK` from `TlsLayout`). -/
structure FixRest (S Sw Sd : Nat) (R it cell base : BitVec 64) (L T : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop) (d : DataMem) : Prop where
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  statLow : ∀ q, ProverX64V3Clmul.Runtime.Statics q → ¬ stk R S q
  cellLow : ∀ i < 8, ¬ stk R S (cell + BitVec.ofNat 64 i)
  itLow : ¬ stk R S it
  jtSeg : ∀ q, InRange (addrOf fixupsJT) 24 q → ∀ k < L, ¬ segReg fx k q
  frameSeg : ∀ q, stk R S q → ∀ k < L, ¬ segReg fx k q
  far : ∀ q, FixFar fx base L sb q → ¬ stk R S q ∧ ¬ InRange it 1 q
  rtOff : ∀ q, stk R S q ∨ InRange it 1 q ∨ FixFar fx base L sb q → OffRt σ T tbs off lines q
  statSeg : ∀ q, ProverX64V3Clmul.Runtime.Statics q → ∀ k < L, ¬ segReg fx k q
  poolSep : 2 ≤ T → ∀ p wp, PoolPre p wp T it cell σ d →
    (∀ q, PoolMem p wp T d q → ¬ stk R S q) ∧
    (∀ i < 8, ¬ PoolMem p wp T d (vtA fixVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)) ∧
    ∀ q, FixFar fx base L sb q → ¬ PoolMem p wp T d q

/-- **The count pass's facts beyond the fixups' dispatch's, the cut, the thread and the runtime**
(`CntSite` but what `FixSite`, `HeadPre`, `FixOuts`, `PoolSite` and `RtAt` give): the allocation's
stack, the count pass's vtable slot, the run's state's counts' words not wrapping, the segments'
count arrays (`seg`), the counts, the job's bytes; its `pool` the separations of the site's bytes
from a pool `PoolPre` gives. -/
structure CntRest (S Sa : Nat) (R it base rs tot : BitVec 64) (seg : Nat → BitVec 64) (L P T : Nat)
    (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (cell : BitVec 64)
    (d : DataMem) : Prop where
  sa : Sa ≤ S
  rsNw : NoWrap (rs + 32#64) 16
  segW : ∀ k < L, WordAt d (outW base k) 8 (seg k).toNat
  cnt : CountsApart tot seg L P cell
  cntM : ∀ j < P, ∀ q < L + 1, Mapped d (countAddr tot seg j q) 4
  cntNw : ∀ j < P, ∀ q < L + 1, (countAddr tot seg j q).toNat + 4 ≤ 2 ^ 64
  totNw : tot.toNat + 4 * P < 2 ^ 64
  far : ∀ q, CntFar base rs tot seg L P q → ¬ stk R S q ∧ ¬ InRange it 1 q ∧
    ¬ ProverX64V3Clmul.Runtime.Statics q
  frameCnt : ∀ q, stk R S q → ∀ j < P, ¬ slotReg tot seg L j q
  farCnt : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q → ∀ j < P, ¬ slotReg tot seg L j q
  rtOff : ∀ q, stk R S q ∨ InRange it 1 q ∨ CntFar base rs tot seg L P q → OffRt σ T tbs off lines q
  statCnt : ∀ q, ProverX64V3Clmul.Runtime.Statics q → ∀ j < P, ¬ slotReg tot seg L j q
  poolSep : 2 ≤ T → ∀ p wp, PoolPre p wp T it cell σ d →
    (∀ q, PoolMem p wp T d q → ¬ stk R S q) ∧
    (∀ i < 8, ¬ PoolMem p wp T d (vtA cntVt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)) ∧
    ∀ q, CntFar base rs tot seg L P q → ¬ PoolMem p wp T d q

/-- **`FinishPre`'s own facts beyond the frame's words, `steps`' header, the thread, the frame and
the cut** (`FinishPre` but `fix`, `cnt`, `cellOff`, `statM`, `L55`, `wSv`, `wMask`, `wRows`, `hdr`,
`stkLive`, `vtOff`'s scratch part (`cntVtScr` from `TlsLayout`, `TlsScratch` and `SlotsOffLive`),
`StepsSite`'s, `StepsApart`'s and `OutsSite`'s, `blkLine`, `steps`' block no worker's line, and
`quiet`'s `QuietBase` part, and `app`'s `AppRowSet` part, `AppRest` holding the rest). -/
structure FinRest (S Sw Sd Sr Sm Sap Sf : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (sv : BitVec 64) (h0 : VecHdr)
    (len0 : Nat) (ln : Nat → BitVec 64) (nl : Nat → Nat) (tbk rows : BitVec 64)
    (Bs0 : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  apart : FixupsApart fx L cell
  cntSeg : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ ProverX64V3Clmul.Runtime.Statics q ∨
    InRange cell 8 q ∨ InRange cntVtSlot 8 q → ∀ k < L, ¬ segReg fx k q
  sr : Sr ≤ S
  sm : Sm ≤ S
  sap : Sap + 232 ≤ S
  sf : Sf + 8 ≤ S
  quietRest : ∀ q, InRange sv 24 q ∨ InRegions (h0.block 200) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) →
    QuietRest it T tbs off fx L tot seg P d q
  app : ∃ A : ASrc, A.Bs = Bs0 ∧
    AppRest A R S it cell base T σ tbs off lines fx L tot seg P d sv h0 rows tbk Sap Sw Sd

/-- **`PoolBlks` at a dispatch site**, for blocks `Bl` holding no byte of the pool's memory
(`hoff`): with two threads or more, each byte of the pool's memory is in one of the pool's blocks,
live (`PoolSite.poolLive`, for the pool `PoolAt` fixes: `poolAt_unique`); a started worker's parker
word in its thread's block (`inRange_parker`). -/
theorem PoolBlks.of_site {T w0 : Nat} {it cell : BitVec 64} {σ : RtState} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {Bl : List (BitVec 64 × Nat)} {d : DataMem}
    (PS : PoolSite T it cell w0 σ tbs off lines d)
    (hoff : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ b ∈ Bl, ∀ q, InRange b.1 b.2 q →
      ¬ PoolMem p wp T d q) :
    PoolBlks T σ Bl d where
  live := fun hT p wp hpa q hq ↦ by
    obtain ⟨p0, wp0, hpa0, hp, hw, ht⟩ := PS.poolLive hT
    obtain ⟨rfl, rfl⟩ := poolAt_unique hpa hpa0
    rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
    · exact ⟨_, hp, hq⟩
    · exact ⟨_, hw, hq⟩
    · exact ⟨_, (ht i hi ho).1, inRange_parker hq⟩
  off := hoff

omit [Kraken.Labels] in
/-- `L < 2 ^ 55` from the outputs below `2 ^ 63`. -/
theorem FixOuts.L55 {fx : Nat → List (BitVec 64 × Nat)} {base : BitVec 64} {L : Nat}
    {sb : BitVec 64 → Prop} {d : DataMem} (h : FixOuts fx base L sb d) : L < 2 ^ 55 := by
  have := h.outLow
  omega

/-- **`FinishPre` from its call site's facts**: the cut's (`HeadPre`, `FixOuts`), the thread's
(`PoolSite`), the runtime's state (`RtAt`), the frame (`FrameSite`), the frame's words `finish`
reads (`steps` at `272`, the pair mask `2 ^ 55 - 2` at `984`, the outputs' end at `104`, the run's
state `rs` at `120`, the `RowSet` at `992`), the run's counts (`P` of them at `tot`, the words at
`rs + 32` and `rs + 40`), `steps`' header, block (`StepsSite`) and their place (`StepsApart`), the
outputs' steps' `Vec`s (`OutsSite`), `steps`' block no worker's line (`blkLine`), the vtables' slots
(`TlsLayout`; in no live block, `SlotsOffLive`), and the rest by dispatch (`FixRest`, `CntRest`,
`FinRest`). -/
theorem finishPre_of {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {sv : BitVec 64} {h0 : VecHdr} {len0 : Nat} {B0 : List UInt8} {ln : Nat → BitVec 64}
    {nl : Nat → Nat} {tbk rows : BitVec 64} {d : DataMem}
    (hh : HeadPre R it base L T d) (ho : FixOuts fx base L sb d)
    (PS : PoolSite T it cell w0 σ tbs off lines d) (hrt : RtAt rt σ d) (Fr : FrameSite S R σ d)
    (Ro : FinishRoSite S R σ d) (Ar : AppRo d) (Fx : AppFixed σ it cell T tbs off rows) (hL : TlsLayout T it cell tbs off) (hsl : SlotsOffLive σ)
    (wSv : WordAt d (R + 272#64) 8 sv.toNat) (wMask : WordAt d (R + 984#64) 8 (2 ^ 55 - 2))
    (wRs : WordAt d (R + 120#64) 8 rs.toNat)
    (wEnd : WordAt d (R + 104#64) 8 (base + BitVec.ofNat 64 (584 * L)).toNat)
    (rsTot : WordAt d (rs + 32#64) 8 tot.toNat) (rsP : WordAt d (rs + 40#64) 8 P)
    (wRows : WordAt d (R + BitVec.ofNat 64 992) 8 rows.toNat) (hdr : VecHdrAt d sv h0 len0)
    (F : FixRest S Sw Sd R it cell base L T σ tbs off lines fx sb d)
    (C : CntRest S Sa R it base rs tot seg L P T σ tbs off lines cell d)
    (St : StepsSite σ d h0 len0 B0) (Ap : StepsApart sv h0 base L) (O : OutsSite base L ln nl sv h0 d)
    (hblk : ∀ b ∈ h0.block 200, ∀ i < T, b ≠ lineBlock (lines i))
    (Qb : ∀ q, InRange sv 24 q ∨ InRegions (h0.block 200) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) →
      QuietBase R S T σ lines d q)
    (hrs : ∀ A : ASrc, RsWords A d rows → AppRowSet A) (hrnw : NoWrap rows 192)
    (hsfb : ∀ A : ASrc, RsWords A d rows → AppSfBlks A σ h0 T lines)
    {Bs0 : List (BitVec 64 × Nat)} (hbs : ∀ A : ASrc, A.Bs = Bs0 → RsWords A d rows → AppBs A σ h0 T lines base L)
    (hvb : ∀ A : ASrc, A.Bs = Bs0 → OutWords A d base L → AppVecs A base L)
    (hof : ∀ A : ASrc, A.Bs = Bs0 →
      AppRest A R S it cell base T σ tbs off lines fx L tot seg P d sv h0 rows tbk Sap Sw Sd → AppOffs A base L)
    (hpb : ∀ A : ASrc, A.Bs = Bs0 → RsWords A d rows → 2 ≤ T → ∀ p wp, PoolAt p wp T d →
      ∀ q, PoolMem p wp T d q → ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ A.sfBlks ++ A.Bs)
    (N : FinRest S Sw Sd Sr Sm Sap Sf R it cell base rs tot seg L P T σ tbs off lines fx sv h0 len0 ln nl
      tbk rows Bs0 d) :
    FinishPre rt S Sw Sd Sa Sr Sm Sap Sf R it cell base rs tot seg L P T w0 σ tbs off lines fx sb sv h0
      len0 B0 ln nl tbk rows d where
  fix :=
    { head := hh, pub := PS.pub, frame := Fr.frame, align := Fr.align, frameLow := Fr.frameLow
      sw := F.sw, sd := F.sd, lowOk := Fr.lowOk, got := Fr.got, rt := hrt, statLow := F.statLow
      cellLow := F.cellLow, itLow := F.itLow, vt := Ro.fvt, vtNw := Ro.fvtNw
      vtOff := fun i hi ↦ ⟨Ro.fvtStk i hi, hL.fixVtIt i hi⟩
      outs := ho, jt := Ro.jt, jtLow := fun q hq ↦ ⟨Ro.jtLow q hq, F.jtSeg q hq⟩
      frameSeg := F.frameSeg, far := F.far, tls := PS.tls
      rtOff := F.rtOff, statOff := PS.statOff, statSeg := F.statSeg
      pool := fun hT ↦ by
        obtain ⟨p, wp, hpp, hoff⟩ := PS.pool hT
        obtain ⟨hlow, hvt, hfar⟩ := F.poolSep hT p wp hpp
        exact ⟨p, wp, ⟨hpp, hlow, hvt⟩, hoff, hfar⟩ }
  cnt :=
    { frame := Fr.frame, align := Fr.align, sw := F.sw, sd := F.sd, sa := C.sa, lowOk := Fr.lowOk
      got := Fr.got, rt := hrt, topo := PS.pub.topo, topoNw := PS.pub.topoNw, poolNw := PS.pub.poolNw
      panicNw := PS.pub.panicNw
      tlt := by have := hh.T32; omega
      cellW := PS.pub.cellW, w0 := PS.pub.w0, itm := hh.itW.1, itNw := hh.itNw
      itStatics := PS.pub.itStatics, itCell := PS.pub.itCell, itOwn := PS.pub.itOwn
      itGot := PS.pub.itGot, statLow := F.statLow, cellLow := F.cellLow
      cellOwn := fun i hi ↦ (PS.cellOff i hi).1
      itLow := F.itLow, vt := Ro.cvt, vtNw := Ro.cvtNw
      vtOff := fun i hi ↦ ⟨Ro.cvtStk i hi, hL.cntVtIt i hi, Ro.cvtOwn i hi⟩, wL := hh.wL, wBase := hh.wBase
      wEnd := wEnd, wIt := hh.wIt, wRs := wRs, rsTot := rsTot, rsP := rsP, rsNw := C.rsNw
      outs := ho.outs
      outNw := by have := ho.outLow; omega
      o64 := by have := ho.outLow; omega
      segW := C.segW, cnt := C.cnt, cntM := C.cntM, cntNw := C.cntNw, totNw := C.totNw
      far := C.far, frameCnt := C.frameCnt, farCnt := C.farCnt, tls := PS.tls, rtOff := C.rtOff
      statOff := PS.statOff, statCnt := C.statCnt
      pool := fun hT ↦ by
        obtain ⟨p, wp, hpp, hoff⟩ := PS.pool hT
        obtain ⟨hlow, hvt, hfar⟩ := C.poolSep hT p wp hpp
        exact ⟨p, wp, ⟨hpp, hlow, hvt⟩, hoff, hfar⟩ }
  apart := N.apart
  cntSeg := N.cntSeg
  cellOff := PS.cellOff
  vtOff := fun i hi ↦ ⟨Ro.cvtOwn i hi, Ro.cvtGot i hi, cntVtScr hL PS.tls hsl i hi⟩
  statM := PS.statM
  sr := N.sr
  sm := N.sm
  sap := N.sap
  sf := N.sf
  L55 := ho.L55
  wSv := wSv
  wMask := wMask
  wRows := wRows
  hdr := hdr
  cap63 := St.cap63
  bytes := St.bytes
  B0len := St.B0len
  blk := St.blk
  blkLine := fun b hb ↦ ⟨St.blkPos b hb, hblk b hb⟩
  outLn := O.outLn
  outNl := O.outNl
  srcNw := O.srcNw
  quiet := fun q hq ↦ quiet_of (Qb q hq) (N.quietRest q hq)
  svNw := Ap.svNw
  svGot := Ap.svGot
  svBlk := Ap.svBlk
  outSteps := Ap.outSteps
  srcSteps := O.srcSteps
  stkLive := Fr.stkLive
  app := by
    obtain ⟨A, hB, hA⟩ := N.app
    exact ⟨A, appSite_of (hrs A hA.words) hrnw (hsfb A hA.words) (hbs A hB hA.words)
      (hvb A hB hA.owords) (hof A hB hA) Ar Fx (hpb A hB hA.words) hA⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall
