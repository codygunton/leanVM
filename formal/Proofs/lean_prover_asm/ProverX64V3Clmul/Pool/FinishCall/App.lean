module

public import ProverX64V3Clmul.Pool.FinishCall.CntRest
public import ProverX64V3Clmul.Pool.FinishCall.Rest

/-!
# `finish`'s precondition and `RowSet::append`'s at its call (x86-64)

`FinishPre` is what the trace's caller holds at `finish`'s first block (`L567`), memory `d`. Its
`app` (`AppSite`) is `RowSet::append`'s precondition in the caller's terms at `L567`: the caller's
values `A` (`ASrc`: the `RowSet`'s chunks, the outputs' sources), their words, their blocks, and the
bytes `RowSet::append` reads (`ASrc.Reads`) `Calm`: no byte `finish` writes before the call (`Quiet`,
and neither `steps`' block's nor its header's).

`app_call` derives `AppCall` at the call site from it: the `Calm` bytes hold as at `L567`, the parts'
array is the parts' (`PMem`), the runtime's state the loop's (`SMem`), the pool and the workers'
scratches as at `L731`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (Tbl CallG AppendCallPre InLive Parts PartsBytes SrcBytes SrcRow centry
  chunksOf xorIt AppW)

@[expose] public section

/-- The steps loop's context at `L731`, memory `d0`, the runtime at `σ0`. -/
def finC (R sv base : BitVec 64) (L : Nat) (ln : Nat → BitVec 64) (nl : Nat → Nat) (σ0 : RtState)
    (h0 : VecHdr) (d0 : DataMem) (len0 : Nat) (B0 : List UInt8) (S Sr Sm : Nat) : SCtx :=
  ⟨R, sv, base, L, ln, nl, σ0, h0, d0, len0, B0, S, Sr, Sm⟩

section
variable [Kraken.Labels]

/-- **A byte only the fixups and the count pass write until `L731`**, from `L567`'s memory `d`:
mapped, off the runtime's state, off the stack, `IN_TASK` and the pool's memory. -/
structure Still (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) :
    Prop where
  m : (d.get? q).isSome
  off : OffRt σ T tbs off lines q
  stk : ¬ stk R S q
  it : ¬ InRange it 1 q
  pool : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ¬ PoolMem p wp T d q

/-- **Memory at `L731`** (`m2`), from `L567`'s `d`, on the bytes only `finish`'s two passes write
(`Still`): through `L608`'s `m1`, where each segment's words are as its fixups leave them, every pc's
counts are serial from `m1`'s, and the other bytes are kept. -/
def Passed (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (L : Nat)
    (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat) (d m2 : DataMem) : Prop :=
  ∃ m1, (∀ q, Still R S it T σ tbs off lines d q →
      (∀ k < L, segReg fx k q → m1.get? q = (segFix fx k d).get? q) ∧
      ((∀ k < L, ¬ segReg fx k q) → m1.get? q = d.get? q) ∧
      ((∀ j < P, ¬ slotReg tot seg L j q) → m2.get? q = m1.get? q)) ∧
    ∀ j < P, ∀ q < L + 1, WordAt m2 (countAddr tot seg j q) 4 ((slotNew tot seg L j m1).getD q 0 % 2 ^ 32)

/-- **A byte `finish` leaves alone until `L731`**, from `L567`'s memory `d`: mapped, off the
runtime's state, off the stack, `IN_TASK` and the pool's memory, and no segment's and no count's. -/
structure Quiet (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat)
    (d : DataMem) (q : BitVec 64) : Prop where
  m : (d.get? q).isSome
  off : OffRt σ T tbs off lines q
  stk : ¬ stk R S q
  it : ¬ InRange it 1 q
  pool : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ¬ PoolMem p wp T d q
  segs : ∀ k < L, ¬ segReg fx k q
  slots : ∀ j < P, ¬ slotReg tot seg L j q

/-- **A byte `RowSet::append` may read at its call as at `L567`** (memory `d`): `Quiet`, and neither
`steps`' block's nor its header's (the steps loop writes both). -/
def Calm (R : BitVec 64) (S : Nat) (it : BitVec 64) (T : Nat) (σ : RtState) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (L : Nat)
    (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat) (d : DataMem) (sv : BitVec 64) (h0 : VecHdr)
    (q : BitVec 64) : Prop :=
  Quiet R S it T σ tbs off lines fx L tot seg P d q ∧ ¬ InRegions (h0.block 200) q ∧ ¬ InRange sv 24 q

end

/-- **The caller's values `RowSet::append` reads that `finish` leaves alone**: per table `tb`, the
`RowSet`'s length `start tb` and chunks' `Vec` `hc0 tb` holding `c0 tb` chunks, chunk `c` at
`cp0 tb c`; output `j`'s offsets at `op j`, `ol j` of them (its words at `32` and `40`); output `j`'s
`RowSet` (at `48`): `nc tb j` chunk `Vec`s at `cp tb j`, chunk `c` of `cl tb j c` rows at
`src tb j c`, the rows' bytes `bytes tb`; the live blocks the outputs and their sources lie in `Bs`. -/
structure ASrc where
  start : Tbl → Nat
  hc0 : Tbl → VecHdr
  c0 : Tbl → Nat
  cp0 : Tbl → Nat → BitVec 64
  op : Nat → BitVec 64
  ol : Nat → Nat
  cp : Tbl → Nat → BitVec 64
  nc : Tbl → Nat → Nat
  cl : Tbl → Nat → Nat → Nat
  src : Tbl → Nat → Nat → BitVec 64
  bytes : Tbl → Nat → Nat → UInt8
  Bs : List (BitVec 64 × Nat)

namespace ASrc

variable (A : ASrc)

/-- Table `tb`'s parts, the parts' array at `pp`: output `j`'s `RowSet` at `48`. -/
def Q (base : BitVec 64) (L : Nat) (pp : BitVec 64) (tb : Tbl) : Parts :=
  ⟨pp, L, fun j ↦ outA base j + 48#64, A.op, A.ol, A.cp tb, A.nc tb, A.cl tb⟩

/-- Table `tb`'s blocks: its chunks' buffer and its chunks. -/
def sfBlk (tb : Tbl) : List (BitVec 64 × Nat) :=
  (A.hc0 tb).block 24 ++ (List.range (A.c0 tb)).map fun c ↦ (A.cp0 tb c, tb.tab.cb)

/-- The `RowSet`'s blocks. -/
def sfBlks : List (BitVec 64 × Nat) := Tbl.all.flatMap A.sfBlk

/-- The parts' blocks: the parts' array (`24 L` bytes at `pp`, none for no output) and `Bs`. -/
def Bp (pp : BitVec 64) (L : Nat) : List (BitVec 64 × Nat) :=
  (if L = 0 then [] else [(pp, 24 * L)]) ++ A.Bs

/-- **The caller's values at `RowSet::append`'s call** (`CallG`): the runtime at `σ`, the frame `R`
(the call's RSP `R - 8`), the `RowSet` `rows`, the parts at `pp`, one per output. -/
abbrev G (σ : RtState) (R rows pp base : BitVec 64) (L : Nat) (tbk cell : BitVec 64) (T w0 : Nat)
    (p wp : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) : CallG where
  σ := σ
  F := R - 224#64
  sf := rows
  pp := pp
  P := L
  rs j := outA base j + 48#64
  op := A.op
  ol := A.ol
  start := A.start
  hc0 := A.hc0
  c0 := A.c0
  cp0 := A.cp0
  cp := A.cp
  nc := A.nc
  cl := A.cl
  src := A.src
  bytes := A.bytes
  Bp := A.Bp pp L
  tbk := tbk
  cell := cell
  T := T
  w0 := w0
  p := p
  wp := wp
  tbs := tbs
  off := off
  lines := lines

/-- **The bytes `RowSet::append` reads that are no part's entry** (its footprint, `CallG.FP`, but
the parts' entries and the outputs): the `RowSet`'s 192 bytes, its chunks' pointers, the vtables'
`call` slots, `IN_TASK`'s TLS descriptor, the statics, `WORKER_ID`, the sources' `Vec`s. The sources'
rows and offsets are not here (`SrcReads`): `finish` writes them before the call. -/
def Reads [Kraken.Labels] (rows base : BitVec 64) (L : Nat) (cell q : BitVec 64) : Prop :=
  InRange rows 192 q ∨ (∃ tb : Tbl, ∃ c < A.c0 tb, InRange (centry (A.hc0 tb).ptr c + 8#64) 8 q) ∨
    (∃ tb : Tbl, InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ InRange (addrOf inTaskTlsld) 16 q ∨
    Statics q ∨ InRange cell 8 q ∨
    (∃ tb : Tbl, ∃ j < L, ∃ c < A.nc tb j, InRange ((A.Q base L 0 tb).vec j c + 8#64) 16 q) ∨
    ∃ tb : Tbl, ∃ j < L, ∃ c < A.nc tb j, InRange ((A.Q base L 0 tb).vec j c + 16#64) 8 q

/-- **The sources' bytes `finish` writes before `RowSet::append` reads them**: the outputs' rows (the
fixups add to their counts) and their offsets (the counts, which the count pass makes serial), of the
outputs with a chunk of rows. -/
def SrcReads (L : Nat) (q : BitVec 64) : Prop :=
  ∃ tb : Tbl, ∃ j < L, ∃ c < A.nc tb j,
    InRange (A.src tb j c) (tb.kind.size * A.cl tb j c) q ∨ InRange (A.op j) (4 * A.ol j) q

end ASrc

section
variable [Kraken.Labels]

/-- **`RowSet::append`'s precondition at `L567`** (memory `d`, the runtime at `σ`), for the caller's
values `A`:
- `IN_TASK` the thread's at `tbk`; `RowSet::append`'s futex wake and `drain` within its stack `Sap`;
- the `RowSet` at `rows` (`AppendCallPre`'s words), the outputs' offsets and `RowSet`s' words, the
  sources' words and rows, the counts that fit;
- the blocks: the `RowSet`'s and `Bs` live and nonempty, none `steps`' or holding a byte of a
  scratch's line, two tables' apart, a table's chunks distinct and not its buffer, `Bs` none of the
  `RowSet`'s; each output's `RowSet` words, chunk `Vec`s and rows in a block of `Bs`, its offsets
  too for a table of a chunk or more (`offsB`; an empty `Vec`'s pointer is in no block), a table's
  chunks' `Vec`s ending below `2 ^ 64` for one of a chunk or more (`vecNw`);
- the rows `RowSet::append` reads as they are at `L731` (`srcRows`, in any memory the two passes leave,
  `Passed`), their bytes and the offsets' `Still` and neither `steps`' block's nor its header's
  (`srcStill`);
- `Reads` `Calm`; the `RowSet`'s words, the vtables' slots, the statics, `IN_TASK`, `WORKER_ID`,
  `IN_TASK`'s TLS descriptor and the workers' cells in no live block; the cells
  no GOT slot's; the `RowSet`'s words apart from the other fixed bytes; the vtables' slots and the
  TLS descriptor's offset word; each byte of the pool's memory in a live block none of the
  `RowSet`'s or `Bs` (`poolBlk`: the pool's own heap blocks). -/
structure AppSite (A : ASrc) (R : BitVec 64) (S : Nat) (it cell base : BitVec 64) (T : Nat)
    (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat)
    (d : DataMem) (sv : BitVec 64) (h0 : VecHdr) (rows tbk : BitVec 64) (Sap Sw Sd : Nat) : Prop where
  itTbk : it = xorIt tbk
  sw : Sw ≤ Sap
  sd : Sd + drainFrame ≤ Sap
  -- the `RowSet`
  sfNw : NoWrap rows 192
  vec : ∀ tb : Tbl, RawVecAt d (rows + BitVec.ofNat 64 tb.H) (A.hc0 tb)
  clen : ∀ tb : Tbl, WordAt d (rows + BitVec.ofNat 64 tb.H + 16#64) 8 (A.c0 tb)
  len : ∀ tb : Tbl, WordAt d (rows + BitVec.ofNat 64 (tb.H + 24)) 8 (A.start tb)
  c0cap : ∀ tb, A.c0 tb ≤ (A.hc0 tb).cap.toNat
  cap63 : ∀ tb, 24 * (A.hc0 tb).cap.toNat < 2 ^ 63
  c0le : ∀ tb, A.c0 tb ≤ chunksOf (A.start tb)
  ptrs : ∀ tb, ∀ c < A.c0 tb, WordAt d (centry (A.hc0 tb).ptr c + 8#64) 8 (A.cp0 tb c).toNat
  -- the outputs and the sources
  op : ∀ j < L, WordAt d (outA base j + 32#64) 8 (A.op j).toNat
  ol : ∀ j < L, WordAt d (outA base j + 40#64) 8 (A.ol j)
  cp : ∀ tb : Tbl, ∀ j < L, WordAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 8 (A.cp tb j).toNat
  nc : ∀ tb : Tbl, ∀ j < L, WordAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 (A.nc tb j)
  cl : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, WordAt d ((A.Q base L 0 tb).vec j c + 16#64) 8 (A.cl tb j c)
  rsNw : ∀ tb : Tbl, ∀ j < L, NoWrap (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
  vecNw : ∀ tb : Tbl, ∀ j < L, 0 < A.nc tb j → (A.cp tb j).toNat + 24 * A.nc tb j < 2 ^ 64
  tasks : ∀ tb : Tbl, 32 * (A.Q base L 0 tb).chunksBefore L < 2 ^ 62
  rowsLt : ∀ tb : Tbl, A.start tb + (A.Q base L 0 tb).rowsBefore L 0 < 2 ^ 62
  srcW : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j,
    WordAt d ((A.Q base L 0 tb).vec j c + 8#64) 8 (A.src tb j c).toNat
  srcRows : ∀ m2, Passed R S it T σ tbs off lines fx L tot seg P d m2 →
    ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∀ i < A.cl tb j c,
      SrcRow tb.kind (A.Q base L 0 tb) (A.start tb) (A.src tb) (A.bytes tb) m2 j c i
  srcStill : ∀ q, A.SrcReads L q → Still R S it T σ tbs off lines d q ∧ ¬ InRegions (h0.block 200) q ∧
    ¬ InRange sv 24 q
  -- the blocks
  live : ∀ b ∈ A.sfBlks ++ A.Bs, b ∈ σ.live ∧ 0 < b.2
  blkSteps : ∀ b ∈ A.sfBlks ++ A.Bs, b ∉ h0.block 200
  blkLines : ∀ b ∈ A.sfBlks ++ A.Bs, ∀ i < T, ∀ q, InRange b.1 b.2 q →
    ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q
  sfApart : ∀ tb t, tb ≠ t → ∀ b ∈ A.sfBlk tb, b ∉ A.sfBlk t
  chunkNe : ∀ tb, ∀ c < A.c0 tb, (A.cp0 tb c, tb.tab.cb) ≠ ((A.hc0 tb).ptr, 24 * (A.hc0 tb).cap.toNat)
  chunkInj : ∀ tb c c', c < A.c0 tb → c' < A.c0 tb → c ≠ c' → A.cp0 tb c ≠ A.cp0 tb c'
  bsOther : ∀ b ∈ A.Bs, b ∉ A.sfBlks
  rsB : ∀ tb : Tbl, ∀ j < L, ∃ b ∈ A.Bs, InBlock b (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
  vecB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs, InBlock b ((A.Q base L 0 tb).vec j c + 8#64) 16
  srcB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs,
    InBlock b (A.src tb j c) (tb.kind.size * A.cl tb j c)
  offsB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs, InBlock b (A.op j) (4 * A.ol j)
  -- the bytes in no live block
  calm : ∀ q, A.Reads rows base L cell q → Calm R S it T σ tbs off lines fx L tot seg P d sv h0 q
  noLive : ∀ q, (∃ tb : Tbl, InRange (rows + BitVec.ofNat 64 tb.H) 32 q ∨
      InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
    InRange (addrOf inTaskTlsld) 16 q ∨
    (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) → ¬ InLive σ q
  poolBlk : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, PoolMem p wp T d q →
    ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ A.sfBlks ++ A.Bs
  cellGot : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → GotApart q 1
  hdrApart : ∀ (tb : Tbl) q, InRange (rows + BitVec.ofNat 64 tb.H) 32 q →
    ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧ ¬ Statics q ∧ ¬ InRange cell 8 q ∧
      ¬ InRange (addrOf inTaskTlsld) 16 q
  vt : ∀ tb : Tbl, WordAt d (tb.vt + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! tb.kind.trampoline).toBitVec.toNat
  vtNw : ∀ tb : Tbl, NoWrap tb.vt (vtableCall + 8)
  xtlsNw : NoWrap (addrOf inTaskTlsld) 16
  xtlsOff : WordAt d (addrOf inTaskTlsld + 8#64) 8 0

/-- **What the trace's caller holds at `finish`'s first block** (`L567`), memory `d`, RSP `R`:
- `fix`, `cnt`: the fixups' dispatch's precondition and the count pass's;
- `apart`, `cntSeg`: the segments' words apart (`FixupsApart`), none of them a byte the count pass
  reads (the outputs, the run's state's two words, the statics, `WORKER_ID`, its vtable slot);
- `cellOff`, `vtOff`, `statM`: `WORKER_ID` and the count pass's vtable slot off the runtime's state,
  the statics mapped;
- the stacks: the reserve's `Sr`, `memcpy`'s `Sm`, `RowSet::append`'s `Sap` (and its 232-byte frame),
  `free`'s `Sf` within `S`; `L < 2^55`;
- the frame's words: `steps` at `272`, the pair mask `2^55 - 2` at `984`, the `RowSet` at `992`;
- `steps` at `sv`: its header (`VecHdrAt`, capacity `h0.cap`, length `len0`), its block live (no
  scratch's line, nonempty) holding `B0` (`200 · len0` bytes), below `2^63` bytes;
- output `j`'s lanes at `ln j`, `nl j` of them (its words at `568` and `576`), not wrapping;
- `steps`' header, block and the lanes `Quiet`, apart from each other and from the outputs; the
  header apart from the runtime's GOT slots;
- `stkLive`: the stack in no live block;
- `app`: `RowSet::append`'s precondition for some caller's values (`AppSite`). -/
structure FinishPre (rt : Runtime) (S Sw Sd Sa Sr Sm Sap Sf : Nat) (R it cell base rs tot : BitVec 64)
    (seg : Nat → BitVec 64) (L P T w0 : Nat) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (fx : Nat → List (BitVec 64 × Nat)) (sb : BitVec 64 → Prop)
    (sv : BitVec 64) (h0 : VecHdr) (len0 : Nat) (B0 : List UInt8) (ln : Nat → BitVec 64)
    (nl : Nat → Nat) (tbk rows : BitVec 64) (d : DataMem) : Prop where
  fix : FixSite rt S Sw Sd R it cell base L T w0 σ tbs off lines fx sb d
  cnt : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d
  apart : FixupsApart fx L cell
  cntSeg : ∀ q, InRange base (584 * L) q ∨ InRange (rs + 32#64) 16 q ∨ Statics q ∨ InRange cell 8 q ∨
    InRange cntVtSlot 8 q → ∀ k < L, ¬ segReg fx k q
  cellOff : ∀ i < 8, OffRt σ T tbs off lines (cell + BitVec.ofNat 64 i)
  vtOff : ∀ i < 8, OffRt σ T tbs off lines (cntVtSlot + BitVec.ofNat 64 i)
  statM : ∀ q, Statics q → (d.get? q).isSome
  sr : Sr ≤ S
  sm : Sm ≤ S
  sap : Sap + 232 ≤ S
  sf : Sf + 8 ≤ S
  L55 : L < 2 ^ 55
  wSv : WordAt d (R + 272#64) 8 sv.toNat
  wMask : WordAt d (R + 984#64) 8 (2 ^ 55 - 2)
  wRows : WordAt d (R + BitVec.ofNat 64 992) 8 rows.toNat
  hdr : VecHdrAt d sv h0 len0
  cap63 : 200 * h0.cap.toNat < 2 ^ 63
  bytes : BytesAt d h0.ptr B0
  B0len : B0.length = 200 * len0
  blk : BlocksLive σ d (h0.block 200)
  blkLine : ∀ b ∈ h0.block 200, 0 < b.2 ∧ ∀ i < T, b ≠ lineBlock (lines i)
  outLn : ∀ j < L, WordAt d (outA base j + 568#64) 8 (ln j).toNat
  outNl : ∀ j < L, WordAt d (outA base j + 576#64) 8 (nl j)
  srcNw : ∀ j < L, NoWrap (ln j) (200 * nl j)
  quiet : ∀ q, InRange sv 24 q ∨ InRegions (h0.block 200) q ∨ (∃ j < L, InRange (ln j) (200 * nl j) q) →
    Quiet R S it T σ tbs off lines fx L tot seg P d q
  svNw : NoWrap sv 24
  svGot : GotApart sv 24
  svBlk : ∀ q, InRange sv 24 q → ¬ InRegions (h0.block 200) q
  outSteps : ∀ q, InRange base (584 * L) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q
  srcSteps : ∀ j < L, ∀ q, InRange (ln j) (200 * nl j) q → ¬ InRange sv 24 q ∧ ¬ InRegions (h0.block 200) q
  stkLive : ∀ q, stk R S q → ¬ InLive σ q
  app : ∃ A : ASrc, AppSite A R S it cell base T σ tbs off lines fx L tot seg P d sv h0 rows tbk Sap Sw Sd

end

end

public section

/-! ## The bytes `finish` leaves alone -/

section
variable [Kraken.Labels] {R : BitVec 64} {S : Nat} {it : BitVec 64} {T : Nat} {σ σ1 σ2 : RtState}
  {tbs : Nat → BitVec 64} {off : Nat} {lines l1 l2 : Nat → BitVec 64 × Nat}
  {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {tot : BitVec 64} {seg : Nat → BitVec 64} {P : Nat}
  {d m1 m2 : DataMem}

theorem Quiet.still {q : BitVec 64} (hq : Quiet R S it T σ tbs off lines fx L tot seg P d q) :
    Still R S it T σ tbs off lines d q := ⟨hq.m, hq.off, hq.stk, hq.it, hq.pool⟩

/-- A `Still` byte is off what the fixups leave unstated. -/
theorem Still.not_fixG {q : BitVec 64} (hq : Still R S it T σ tbs off lines d q) :
    ¬ FixG R S it T σ lines d q := by
  rintro (h | h | ⟨hT, p, wp, hpa, hpm⟩ | h)
  · exact hq.stk h
  · exact hq.it h
  · exact hq.pool hT p wp hpa hpm
  · exact not_rtMem hq.off hq.m h

/-- **A `Still` byte across the count pass**: kept, where it is no count's. -/
theorem still_keep {q : BitVec 64} (hq : Still R S it T σ tbs off lines d q)
    (hpool : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (rr1 : RtReach T σ lines d σ1 l1 m1)
    (hs2 : SameOutside m1 m2 (fun q ↦ FixG R S it T σ1 l1 m1 q ∨ ∃ j < P, slotReg tot seg L j q))
    (hslots : ∀ j < P, ¬ slotReg tot seg L j q) : m2.get? q = m1.get? q := by
  refine hs2 q ?_
  rintro ((h | h | ⟨hT, p, wp, hpa, hpm⟩ | h) | ⟨j, hj, hr⟩)
  · exact hq.stk h
  · exact hq.it h
  · obtain ⟨p0, wp0, hpa0, hpa1, harr⟩ := hpool hT
    obtain ⟨rfl, rfl⟩ := poolAt_unique hpa1 hpa
    exact hq.pool hT p0 wp0 hpa0 ((poolMem_congr harr q).mp hpm)
  · exact not_rtMem hq.off hq.m (rr1.rtMem h)
  · exact hslots j hj hr

/-- **`Passed` at `L731`** from the fixups' end and the count pass's. -/
theorem passed_of (hpool : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (rr1 : RtReach T σ lines d σ1 l1 m1) (hfb : FixupsBytes fx L (FixG R S it T σ lines d) d m1)
    (hs2 : SameOutside m1 m2 (fun q ↦ FixG R S it T σ1 l1 m1 q ∨ ∃ j < P, slotReg tot seg L j q))
    (hw : ∀ j < P, ∀ q < L + 1,
      WordAt m2 (countAddr tot seg j q) 4 ((slotNew tot seg L j m1).getD q 0 % 2 ^ 32)) :
    Passed R S it T σ tbs off lines fx L tot seg P d m2 :=
  ⟨m1, fun q hq ↦ ⟨(hfb q hq.not_fixG).1, (hfb q hq.not_fixG).2, still_keep hq hpool rr1 hs2⟩, hw⟩

/-- **A `Quiet` byte at `L731`** is as at `L567`: the fixups leave it (it is no segment's and off
`FixG`), and so does the count pass (off `FixG` at `L608`, the pool there `L567`'s, and no count's). -/
theorem quiet_keep {q : BitVec 64} (hq : Quiet R S it T σ tbs off lines fx L tot seg P d q)
    (hpool : 2 ≤ T → ∃ p wp, PoolAt p wp T d ∧ PoolAt p wp T m1 ∧
      ∀ q, InRange wp (workerBytes * T) q → m1.get? q = d.get? q)
    (rr1 : RtReach T σ lines d σ1 l1 m1) (hfb : FixupsBytes fx L (FixG R S it T σ lines d) d m1)
    (hs2 : SameOutside m1 m2 (fun q ↦ FixG R S it T σ1 l1 m1 q ∨ ∃ j < P, slotReg tot seg L j q)) :
    m2.get? q = d.get? q :=
  (still_keep hq.still hpool rr1 hs2 hq.slots).trans ((hfb q hq.still.not_fixG).2 hq.segs)

omit [Kraken.Labels] in
theorem inRange_self1 (a : BitVec 64) : InRange a 1 a := by
  unfold InRange; simp

end

section
variable [Host] {k : Nat}

/-- **The outputs are `Quiet`.** -/
theorem out_quiet {rt : Runtime} {S Sw Sd Sa : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {d : DataMem}
    (hc : CntSite rt S Sw Sd Sa R it cell base rs tot seg L P T w0 σ tbs off lines d)
    (hseg : ∀ q, InRange base (584 * L) q → ∀ k < L, ¬ segReg fx k q) {q : BitVec 64}
    (hq : InRange base (584 * L) q) : Quiet R S it T σ tbs off lines fx L tot seg P d q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  refine ⟨hc.outs i hi, hc.rtOff _ (.inr (.inr (.inl hq))), (hc.far _ (.inl hq)).1,
    (hc.far _ (.inl hq)).2.1, fun hT p wp hpa hpm ↦ ?_, hseg _ hq, hc.farCnt _ (.inl hq)⟩
  obtain ⟨p', wp', hpp, -, hfar⟩ := hc.pool hT
  obtain ⟨rfl, rfl⟩ := poolAt_unique hpa hpp.pre.pool
  exact hfar _ (.inl hq) hpm

end

/-! ## `RowSet::append`'s precondition at its call -/

/-- A `RowSet` word is one of the `RowSet`'s 192 bytes. -/
theorem hdr_rows {rows : BitVec 64} (hnw : NoWrap rows 192) (tb : Tbl) {q : BitVec 64}
    (hq : InRange (rows + BitVec.ofNat 64 tb.H) 32 q) : InRange rows 192 q := by
  unfold NoWrap at hnw
  have hH := Trace.Append.Tbl.H_eq tb
  have hi := Trace.Append.Tbl.idx_le tb
  have e : (rows + BitVec.ofNat 64 tb.H).toNat = rows.toNat + tb.H := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tb.H < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- A word of a 192-byte run, at offset `o`. -/
theorem inRange_word {a : BitVec 64} {N o i : Nat} (hN : N < 2 ^ 64) (h : o + i < N) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_ofNat]; exact inRange_add hN h

/-- Two offsets into output `j`. -/
theorem out_in {base : BitVec 64} {L j o : Nat} (hL : 584 * L < 2 ^ 64) (hj : j < L) (ho : o < 584) :
    InRange base (584 * L) (outA base j + BitVec.ofNat 64 o) := by
  rw [outA, add_ofNat_add_ofNat]
  exact inRange_add hL (by
    have : 584 * j + 584 ≤ 584 * L := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    omega)

theorem out_in3 {base : BitVec 64} {L j o k i : Nat} (hL : 584 * L < 2 ^ 64) (hj : j < L)
    (h : o + k + i < 584) :
    InRange base (584 * L) (outA base j + BitVec.ofNat 64 o + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  exact out_in hL hj (by omega)

theorem linePos {l : BitVec 64 × Nat} (h : 0 < (lineBlock l).2) : 0 < l.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [lineBlock, h0] at h

/-- `RowSet::append`'s stack below its frame (`R - 224`) is the frame's stack. -/
theorem got_frame {R x : BitVec 64} {S Sap : Nat} (hsap : Sap + 232 ≤ S) (hlo : S + 8 ≤ R.toNat)
    (hhi : R.toNat + 2448 ≤ 2 ^ 64) (h : InRange (R - 224#64 - BitVec.ofNat 64 (Sap + 8)) (Sap + 184) x) :
    InRange (R - BitVec.ofNat 64 (S + 8)) (S + 2456) x := by
  have eF : (R - 224#64).toNat = R.toNat - 224 := KeccakGkr.toNat_sub_of_le (S := 224) (by omega)
  have e1 : (R - 224#64 - BitVec.ofNat 64 (Sap + 8)).toNat = R.toNat - 224 - (Sap + 8) := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [eF]; omega), eF]
  have e2 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := KeccakGkr.toNat_sub_of_le hlo
  have := x.isLt
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub, e1] at h
  rw [BitVec.toNat_sub, e2]
  omega

theorem inBlock_size {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat} (h : InBlock b a n) : n ≤ b.2 := by
  unfold InBlock at h; omega

/-- A block's byte, a live block of `σ`'s. -/
theorem mem_pp {A : ASrc} {pp : BitVec 64} {L : Nat} {b : BitVec 64 × Nat}
    (hb : b ∈ A.sfBlks ++ A.Bp pp L) : b ∈ A.sfBlks ++ A.Bs ∨ (L ≠ 0 ∧ b = (pp, 24 * L)) := by
  unfold ASrc.Bp at hb
  rcases List.mem_append.mp hb with h | h
  · exact .inl (List.mem_append_left _ h)
  · rcases List.mem_append.mp h with h | h
    · by_cases hL : L = 0
      · simp [hL] at h
      · simp only [hL, ↓reduceIte, List.mem_singleton] at h
        exact .inr ⟨hL, h⟩
    · exact .inl (List.mem_append_right _ h)

theorem mem_sfBlks {A : ASrc} {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ A.sfBlk tb) :
    b ∈ A.sfBlks ++ A.Bs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨tb, by cases tb <;> simp [Trace.Append.Tbl.all], hb⟩)

theorem buf_sfBlks {A : ASrc} {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ (A.hc0 tb).block 24) :
    b ∈ A.sfBlks ++ A.Bs :=
  mem_sfBlks (tb := tb) (by unfold ASrc.sfBlk; exact List.mem_append_left _ hb)

theorem chunk_sfBlks {A : ASrc} {tb : Tbl} {c : Nat} (hc : c < A.c0 tb) :
    (A.cp0 tb c, tb.tab.cb) ∈ A.sfBlks ++ A.Bs :=
  mem_sfBlks (tb := tb) (by
    unfold ASrc.sfBlk; exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))

section
variable [Host]

/-- **`RowSet::append`'s precondition at its call** (`AppCall`): from `FinishPre`'s `app` at `L567`
(memory `d`), the runtime reached at `L731` (`R2`, memory `m2`, the runtime at `σ2` with the
scratches' lines `l2`, the pool and the counts' buffer `b`), and the loop's and the parts' memory at
the call site `m` (`SMem`, `PMem`). The bytes `RowSet::append` reads are `Calm`, so as at `L567`, but
the sources' rows and offsets, which are as at `L731` (`hpass`); the parts' array is new; the runtime's
state is the loop's. -/
theorem app_call {rt : Runtime} {S Sw Sd Sa Sr Sm Sap Sf : Nat} {R it cell base rs tot : BitVec 64}
    {seg : Nat → BitVec 64} {L P T w0 : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop}
    {sv : BitVec 64} {h0 : VecHdr} {len0 : Nat} {B0 : List UInt8} {ln : Nat → BitVec 64}
    {nl : Nat → Nat} {tbk rows : BitVec 64} {d : DataMem}
    (h : FinishPre rt S Sw Sd Sa Sr Sm Sap Sf R it cell base rs tot seg L P T w0 σ tbs off lines fx sb
      sv h0 len0 B0 ln nl tbk rows d)
    {m2 : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {b : BitVec 64}
    (R2 : RtReach T σ lines d σ2 l2 m2)
    (keep : ∀ q, Quiet R S it T σ tbs off lines fx L tot seg P d q → m2.get? q = d.get? q)
    (hpass : Passed R S it T σ tbs off lines fx L tot seg P d m2)
    (hrt2 : RtAt rt σ2 m2) (htls2 : TlsScratch σ2 T tbs off l2 m2)
    (hpool2 : 2 ≤ T → ∀ p wp, PPool cntVt S R it cell p wp T σ d → PoolAt p wp T m2 ∧
      (∀ q, InRange wp (workerBytes * T) q → m2.get? q = d.get? q) ∧
      ∃ v, entryClosed ≤ v ∧ WordAt m2 (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hbl : L ≠ 0 → (b, 8 * L) ∈ σ2.live ∧ ∀ i < 8 * L, RtMem σ T lines d (b + BitVec.ofNat 64 i))
    (hbline : L ≠ 0 → ∀ i < T, (b, 8 * L) ≠ lineBlock (l2 i))
    {d1 : DataMem} (hk1 : Kept m2 d1) (hs1 : SameOutside m2 d1 (InRange it 1)) (hz1 : WordAt d1 it 1 0)
    (hfix1 : SFix rt ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1))
    {σ' : RtState} {hh : VecHdr} {pp : BitVec 64} {m : MachineData}
    (hs : SMem rt ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1)
      ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1).lenE
      ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1).BE σ' hh m.dmem)
    (hpm : L ≠ 0 → PMem rt ((finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1) σ' hh pp L m.dmem)
    (hp8 : L = 0 → pp = BitVec.ofNat 64 8) (hrsp : reg m .rsp = R) (_hrbx : reg m .rbx = pp)
    (hsl : ∀ q, stk R S q → ¬ InLive σ' q) :
    AppCall rt S Sap Sw Sd tbk cell off R rows pp b σ' L L (8 * L) m := by
  obtain ⟨A, ha⟩ := h.app
  have hf := h.fix
  have hc := h.cnt
  have hF := hf.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hLA : LiveApart σ d := hf.rt.2.1
  have hsap := h.sap
  have hL55 := h.L55
  have ho64 := hc.o64
  set C1 := (finC R sv base L ln nl σ2 h0 m2 len0 B0 S Sr Sm).at d1 with hC1
  have eL : C1.L = L := rfl
  have eS : C1.S = S := rfl
  intro m1 hrsp1 hrdi1 hrsi1 hrdx1 hdf1 hkm1 hsom1
  have hrspm1 : rspOf m1 = R - 8#64 := hrsp1
  -- A byte neither the runtime's at `L567`, nor `steps`', nor the stack's, is no `Born` byte and,
  -- but for `IN_TASK`, as at `L731`.
  have hd1 : ∀ {q}, (d.get? q).isSome → (d1.get? q).isSome := fun hq ↦ hk1 _ (R2.kept _ hq)
  have nb : ∀ {q}, (d.get? q).isSome → ¬ RtMem σ T lines d q → ¬ InRegions (h0.block 200) q →
      ¬ C1.Born q := fun {q} hm hr hst hb ↦ by
    rcases hb with ho | hu | hb
    · exact hr (R2.own _ ho)
    · have := hd1 hm
      have hu' : (d1.get? q).isNone := hu
      rw [Option.isNone_iff_eq_none] at hu'
      rw [hu'] at this
      exact absurd this (by simp)
    · exact hst hb
  have retStk : ∀ {q}, InRange (R - 8#64) 8 q → stk R S q := fun hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact hF.frame_stk (by omega)
  have scrStk : ∀ {q}, scratchRet m1 (Sap + 224) q → stk R S q := fun hq ↦ by
    unfold scratchRet at hq
    rw [hrspm1] at hq
    exact wakeSt_stk hF (by omega) hq
  have unch : ∀ {q}, (d.get? q).isSome → ¬ RtMem σ T lines d q → ¬ InRegions (h0.block 200) q →
      ¬ InRange sv 24 q → ¬ stk R S q → m1.dmem.get? q = d1.get? q := fun hm hr hst hsv hstk ↦ by
    rw [hsom1 _ fun h' ↦ hstk (retStk h')]
    exact hs.same _ fun h' ↦ by
      rcases h' with hb | hb | hb
      · exact nb hm hr hst hb
      · exact hsv hb
      · exact hstk (wakeSt_stk hF le_rfl hb)
  have hkm : Kept d m1.dmem := fun q hq ↦ hkm1 _ (hs.kept _ (hd1 hq))
  have hk21 : Kept m2 m1.dmem := fun q hq ↦ hkm1 _ (hs.kept _ (hk1 _ hq))
  have notOwn' : ∀ {q}, ¬ C1.Born q → ¬ σ'.own q := fun hb ho ↦ hb (hs.own _ ho)
  have notLive' : ∀ {q}, ¬ RtMem σ T lines d q → ¬ InLive σ q → ¬ C1.Born q → ¬ InLive σ' q := by
    rintro q hr hl hb ⟨bb, hbb, hin⟩
    rcases hs.liveIn bb hbb with h2 | hborn
    · by_cases h0' : bb ∈ σ.live
      · exact hl ⟨bb, h0', hin⟩
      · exact hr (R2.newLive bb h2 h0' q hin)
    · have := hborn _ hin
      rw [addr_of_sub'] at this
      exact hb this
  -- The `Calm` bytes.
  have rd : ∀ {q}, A.Reads rows base L cell q → Calm R S it T σ tbs off lines fx L tot seg P d sv h0 q :=
    fun hq ↦ ha.calm _ hq
  have calm1 : ∀ {q}, Calm R S it T σ tbs off lines fx L tot seg P d sv h0 q → m1.dmem.get? q = d.get? q :=
    fun hq ↦ by
      rw [unch hq.1.m (not_rtMem hq.1.off hq.1.m) hq.2.1 hq.2.2 hq.1.stk, hs1 _ hq.1.it]
      exact keep _ hq.1
  have wk : ∀ {a : BitVec 64} {n v : Nat},
      (∀ i < n, Calm R S it T σ tbs off lines fx L tot seg P d sv h0 (a + BitVec.ofNat 64 i)) →
      WordAt d a n v → WordAt m1.dmem a n v := fun hq hw ↦ hw.of_agree fun i hi ↦ calm1 (hq i hi)
  have outC : ∀ {q}, InRange base (584 * L) q → Calm R S it T σ tbs off lines fx L tot seg P d sv h0 q :=
    fun hq ↦ ⟨out_quiet hc (fun q hq ↦ h.cntSeg q (.inl hq)) hq, (h.outSteps _ hq).2, (h.outSteps _ hq).1⟩
  have rowsW : ∀ {o n v : Nat}, o + n ≤ 192 → WordAt d (rows + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (rows + BitVec.ofNat 64 o) n v := fun hon hw ↦
    wk (fun i hi ↦ rd (.inl (inRange_word (by decide) (by omega)))) hw
  have hH : ∀ tb : Tbl, tb.H ≤ 160 := fun tb ↦ by
    have := Trace.Append.Tbl.H_eq tb; have := Trace.Append.Tbl.idx_le tb; omega
  have outW : ∀ {j o k n v : Nat}, j < L → o + k + n ≤ 584 →
      WordAt d (outA base j + BitVec.ofNat 64 o + BitVec.ofNat 64 k) n v →
      WordAt m1.dmem (outA base j + BitVec.ofNat 64 o + BitVec.ofNat 64 k) n v := fun hj hon hw ↦
    wk (fun i hi ↦ outC (by rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]; exact out_in ho64 hj (by omega))) hw
  have outD1 : ∀ {j o n v : Nat}, j < L → o + n ≤ 584 → WordAt d (outA base j + BitVec.ofNat 64 o) n v →
      WordAt d1 (outA base j + BitVec.ofNat 64 o) n v := fun {j o n v} hj hon hw ↦ hw.of_agree fun i hi ↦ by
    have hq := (outC (q := outA base j + BitVec.ofNat 64 o + BitVec.ofNat 64 i) (by
      rw [add_ofNat_add_ofNat]; exact out_in ho64 hj (by omega))).1
    rw [hs1 _ hq.it]; exact keep _ hq
  -- The blocks of `A`.
  have blkNotRt : ∀ bb ∈ A.sfBlks ++ A.Bs, ∀ q, InRange bb.1 bb.2 q → ¬ RtMem σ T lines d q := by
    rintro bb hb q hin (ho | hu | ⟨i, hi, hline⟩)
    · exact Trace.Append.not_own_of_live hLA (ha.live bb hb).1 hin ho
    · have := (hLA.2.2 bb (ha.live bb hb).1).1 _ hin
      rw [addr_of_sub', Option.isNone_iff_eq_none.mp hu] at this
      exact absurd this (by simp)
    · exact ha.blkLines bb hb i hi q hin hline
  have hstepsL : ∀ sb ∈ h0.block 200, sb ∈ σ.live := fun sb hsb ↦ (h.blk sb hsb).1
  have blkMapped : ∀ bb ∈ A.sfBlks ++ A.Bs, ∀ {q}, InRange bb.1 bb.2 q → (d.get? q).isSome :=
    fun bb hb q hin ↦ by
      have := (hLA.2.2 bb (ha.live bb hb).1).1 _ hin
      rwa [addr_of_sub'] at this
  have blkNotSteps : ∀ bb ∈ A.sfBlks ++ A.Bs, ∀ {q}, InRange bb.1 bb.2 q → ¬ InRegions (h0.block 200) q :=
    fun bb hb q hin ⟨sb, hsb, hin'⟩ ↦
      Trace.Append.inRange_live_apart hLA (ha.live bb hb).1 (hstepsL sb hsb)
        (fun e ↦ ha.blkSteps bb hb (e ▸ hsb)) hin hin'
  have blkNotBorn : ∀ bb ∈ A.sfBlks ++ A.Bs, ∀ {q}, InRange bb.1 bb.2 q → ¬ C1.Born q :=
    fun bb hb q hin ↦ nb (blkMapped bb hb hin) (blkNotRt bb hb q hin) (blkNotSteps bb hb hin)
  have blkLive : ∀ bb ∈ A.sfBlks ++ A.Bs, bb ∈ σ'.live := fun bb hb ↦ by
    obtain ⟨hl, hpos⟩ := ha.live bb hb
    have hnl : ∀ i < T, bb ≠ lineBlock (lines i) := fun i hi e ↦
      ha.blkLines bb hb i hi bb.1 (inRange_first hpos) (by rw [← e]; exact inRange_first hpos)
    exact hs.live bb (R2.keep bb hl hpos hnl) (ha.blkSteps bb hb)
  -- The parts' array.
  have ppBorn : L ≠ 0 → C1.Born pp := fun hL ↦ by
    have := (hpm hL).born 0 (by rw [eL]; omega)
    rwa [BitVec.add_zero] at this
  have ppNot : L ≠ 0 → ∀ bb ∈ A.sfBlks ++ A.Bs, bb ≠ (pp, 24 * L) := fun hL bb hb e ↦
    blkNotBorn bb hb (q := pp) (by rw [e]; exact inRange_first (b := (pp, 24 * L)) (by omega)) (ppBorn hL)
  have ppM1 : L ≠ 0 → ∀ {o n v : Nat}, o + n ≤ 24 * L → WordAt m.dmem (pp + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (pp + BitVec.ofNat 64 o) n v := fun hL o n v hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    refine hsom1 _ fun hr ↦ hfix1.lowOk _ (retStk hr) ((hpm hL).born _ (by rw [eL]; omega))
  -- The steps' block and the lines at the call.
  have stepsQ : ∀ {q}, InRegions (h0.block 200) q → Quiet R S it T σ tbs off lines fx L tot seg P d q :=
    fun hq ↦ h.quiet _ (.inr (.inl hq))
  have svQ : ∀ {q}, InRange sv 24 q → Quiet R S it T σ tbs off lines fx L tot seg P d q :=
    fun hq ↦ h.quiet _ (.inl hq)
  have lineNotSteps : ∀ i < T, 0 < (l2 i).2 → lineBlock (l2 i) ∉ h0.block 200 := fun i hi hpos hmem ↦ by
    have hp : 0 < (lineBlock (l2 i)).2 := (h.blkLine _ hmem).1
    have hq := stepsQ ⟨_, hmem, inRange_first hp⟩
    exact not_rtMem hq.off hq.m (R2.newLines i hi _ (inRange_first hp))
  -- The parts' array is no scratch's line at `L731`: a line holds no `Born` byte, the array's do.
  have ppNoLine : L ≠ 0 → ∀ i < T, (pp, 24 * L) ≠ lineBlock (l2 i) := fun hL i hi e ↦ by
    have hpos : 0 < (lineBlock (l2 i)).2 := by rw [← e]; show 0 < 24 * L; omega
    have hl2 : lineBlock (l2 i) ∈ σ2.live := (htls2 i hi).2.1 (linePos hpos)
    have hpp0 : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 pp := by
      rw [← e]; exact inRange_first (b := (pp, 24 * L)) (by omega)
    rcases ppBorn hL with ho | hu | hst
    · exact Trace.Append.not_own_of_live hrt2.2.1 hl2 hpp0 ho
    · have hu' : (d1.get? pp).isNone := hu
      have := (hrt2.2.1.2.2 _ hl2).1 _ hpp0
      rw [addr_of_sub'] at this
      have := hk1 _ this
      rw [Option.isNone_iff_eq_none.mp hu'] at this
      exact absurd this (by simp)
    · obtain ⟨sb, hsb, hin⟩ := hst
      have hsbP := h.blkLine sb hsb
      have hsb2 : sb ∈ σ2.live := R2.keep sb (hstepsL sb hsb) hsbP.1 hsbP.2
      exact Trace.Append.inRange_live_apart hrt2.2.1 hl2 hsb2
        (fun e' ↦ lineNotSteps i hi (linePos hpos) (by rw [e']; exact hsb)) hpp0 hin
  -- The pool.
  have hpw : ∃ p wp, 2 ≤ T → PPool cntVt S R it cell p wp T σ d ∧
      (∀ q, PoolMem p wp T d q → OffRt σ T tbs off lines q) ∧
      ∀ q, CntFar base rs tot seg L P q → ¬ PoolMem p wp T d q := by
    by_cases hT : 2 ≤ T
    · obtain ⟨p, wp, hx⟩ := hc.pool hT
      exact ⟨p, wp, fun _ ↦ hx⟩
    · exact ⟨0, 0, fun h' ↦ absurd h' hT⟩
  obtain ⟨p, wp, hpp⟩ := hpw
  have poolSt : 2 ≤ T → ∀ q, PoolMem p wp T d q → (d.get? q).isSome ∧ OffRt σ T tbs off lines q ∧
      ¬ InRegions (h0.block 200) q ∧ ¬ InRange sv 24 q ∧ ¬ stk R S q ∧ ¬ InRange it 1 q :=
    fun hT q hq ↦ ⟨PoolAt.memMapped (hpp hT).1.pre.pool hq, (hpp hT).2.1 q hq,
      fun hb ↦ (stepsQ hb).pool hT p wp (hpp hT).1.pre.pool hq,
      fun hb ↦ (svQ hb).pool hT p wp (hpp hT).1.pre.pool hq, (hpp hT).1.lowPool q hq,
      fun hi ↦ (hpp hT).1.pre.itApart (by rw [← eq_of_inRange_one hi]; exact hq)⟩
  have poolArr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m1.dmem.get? q = d.get? q := fun hT q hq ↦ by
    obtain ⟨hm, ho, hst, hsv, hstk, hi⟩ := poolSt hT q ⟨hT, .inr (.inl hq)⟩
    rw [unch hm (not_rtMem ho hm) hst hsv hstk, hs1 _ hi]
    exact (hpool2 hT p wp (hpp hT).1).2.1 q hq
  have poolIff : 2 ≤ T → ∀ q, PoolMem p wp T m1.dmem q ↔ PoolMem p wp T d q := fun hT ↦
    poolMem_congr (poolArr hT)
  have statM1 : ∀ {q}, Statics q → m1.dmem.get? q = m2.get? q := fun hq ↦ by
    have hc' := rd (.inr (.inr (.inr (.inr (.inl hq)))))
    rw [calm1 hc', keep _ hc'.1]
  have poolAt1 : 2 ≤ T → PoolAt p wp T m1.dmem := fun hT ↦ by
    obtain ⟨hpa2, harr2, -⟩ := hpool2 hT p wp (hpp hT).1
    refine Trace.Append.PoolAt.of_agree hpa2 hk21 (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ statM1 hq
    · obtain ⟨hm, ho, hst, hsv, hstk, hi⟩ := poolSt hT q ⟨hT, .inl hq⟩
      rw [unch hm (not_rtMem ho hm) hst hsv hstk, hs1 _ hi]
    · rw [poolArr hT q hq, harr2 q hq]
  have poolShut1 : 2 ≤ T → ∃ v, entryClosed ≤ v ∧ WordAt m1.dmem (p + BitVec.ofNat 64 poolEntry) 8 v := fun hT ↦
    Trace.Append.closed_of_agree (hpool2 hT p wp (hpp hT).1).2.2 fun q hq ↦ by
      obtain ⟨hm, ho, hst, hsv, hstk, hi⟩ := poolSt hT q ⟨hT, .inl hq⟩
      rw [unch hm (not_rtMem ho hm) hst hsv hstk, hs1 _ hi]
  -- The workers' cells.
  have cellSt : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      (d.get? q).isSome ∧ ¬ RtMem σ T lines d q ∧ ¬ InRegions (h0.block 200) q ∧ ¬ InRange sv 24 q ∧
        ¬ stk R S q ∧ ¬ InRange it 1 q := fun i hi q hq ↦ by
    obtain ⟨hsc, hl0, hdis, hown, -⟩ := hf.tls i hi
    have hm : (d.get? q).isSome := by
      have := hsc.2.2.2.2.2.2.2.2.1 _ hq
      rwa [addr_of_sub'] at this
    refine ⟨hm, ?_, fun hb ↦ (stepsQ hb).off.2.2 i hi (.inl hq), fun hb ↦ (svQ hb).off.2.2 i hi (.inl hq),
      fun hs' ↦ (hc.rtOff q (.inl hs')).2.2 i hi (.inl hq),
      fun hi' ↦ (hc.rtOff q (.inr (.inl hi'))).2.2 i hi (.inl hq)⟩
    rintro (ho | hu | ⟨j, hj, hline⟩)
    · exact (hown q hq).1 ho
    · rw [Option.isNone_iff_eq_none.mp hu] at hm; exact absurd hm (by simp)
    · by_cases e : i = j
      · subst e
        have hpos : 0 < (lines i).2 := by
          rcases Nat.eq_zero_or_pos (lines i).2 with h0' | h0'
          · simp [InRange, lineBlock, h0'] at hline
          · exact h0'
        exact ha.noLive q (.inr (.inr (.inr (.inr (.inr ⟨i, hi, hq⟩))))) ⟨_, hl0 hpos, hline⟩
      · exact hdis j hj e q (.inl hq) (.inr hline)
  have cellM1 : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      m1.dmem.get? q = m2.get? q := fun i hi q hq ↦ by
    obtain ⟨hm, hr, hst, hsv, hstk, hit⟩ := cellSt i hi q hq
    rw [unch hm hr hst hsv hstk, hs1 _ hit]
  -- The threads' words: in no live block, so neither in a line nor in `steps`' block.
  have thrSt : ∀ i < T, ∀ q, ThreadWord tbs i q →
      (d.get? q).isSome ∧ ¬ RtMem σ T lines d q ∧ ¬ InRegions (h0.block 200) q := fun i hi q hq ↦ by
    obtain ⟨-, -, -, -, -, hth, hnl⟩ := hf.tls i hi
    obtain ⟨hm, ho, -⟩ := hth q hq
    refine ⟨hm, ?_, fun ⟨sb, hsb, hin⟩ ↦ hnl q (.inr hq) sb (hstepsL sb hsb) hin⟩
    rintro (ho' | hu | ⟨j, hj, hline⟩)
    · exact ho ho'
    · rw [Option.isNone_iff_eq_none.mp hu] at hm; exact absurd hm (by simp)
    · have hpos : 0 < (lines j).2 := by
        rcases Nat.eq_zero_or_pos (lines j).2 with h0' | h0'
        · simp [InRange, lineBlock, h0'] at hline
        · exact h0'
      exact hnl q (.inr hq) _ ((hf.tls j hj).2.1 hpos) hline
  have tls1 : TlsScratch σ' T tbs off l2 m1.dmem := fun i hi ↦ by
    obtain ⟨hsc, hl0, hdis, hown, htb, hth, -⟩ := htls2 i hi
    have hnl : ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q ∨ ThreadWord tbs i q → ¬ InLive σ q :=
      fun q hq ⟨bb, hb, hin⟩ ↦ (hf.tls i hi).2.2.2.2.2.2 q hq bb hb hin
    refine ⟨Trace.Append.ScratchAt.of_agree hsc hk21 (cellM1 i hi), fun hpos ↦ ?_, hdis, fun q hq ↦ ?_,
      (congrFun hs.thr.1 i).trans htb, fun q hq ↦ ?_, fun q hq bb hb hin ↦ ?_⟩
    · exact hs.live _ (hl0 hpos) (lineNotSteps i hi hpos)
    · obtain ⟨hm, hr, hst, -⟩ := cellSt i hi q hq
      exact ⟨notOwn' (nb hm hr hst), (hown q hq).2⟩
    · obtain ⟨hm, hr, hst⟩ := thrSt i hi q hq
      exact ⟨hk21 q (hth q hq).1, notOwn' (nb hm hr hst), (hth q hq).2.2⟩
    · rcases hq with hq | hq
      · obtain ⟨hm, hr, hst, -⟩ := cellSt i hi q hq
        exact notLive' hr (hnl q (.inl hq)) (nb hm hr hst) ⟨bb, hb, hin⟩
      · obtain ⟨hm, hr, hst⟩ := thrSt i hi q hq
        exact notLive' hr (hnl q (.inr hq)) (nb hm hr hst) ⟨bb, hb, hin⟩
  -- `IN_TASK`.
  have itm : (d.get? it).isSome := by have := hc.itm 0 (by decide); rwa [BitVec.add_zero] at this
  have itOff : OffRt σ T tbs off lines it := hc.rtOff _ (.inr (.inl (inRange_self1 _)))
  have itSt : ¬ RtMem σ T lines d it ∧ ¬ InRegions (h0.block 200) it ∧ ¬ InRange sv 24 it ∧ ¬ stk R S it :=
    ⟨not_rtMem itOff itm, fun hb ↦ (stepsQ hb).it (inRange_self1 _), fun hb ↦ (svQ hb).it (inRange_self1 _),
      hc.itLow⟩
  -- The fixed bytes.
  have fixD : ∀ q, (A.G σ' R rows pp base L tbk cell T w0 p wp tbs off l2).Fixed m1.dmem q →
      (A.Reads rows base L cell q ∨ InRange it 1 q) ∧ ¬ InLive σ q := by
    rintro q (⟨tb, hq | hq⟩ | hq | hq | hq | hq)
    · exact ⟨.inl (.inl (hdr_rows ha.sfNw tb hq)), ha.noLive q (.inl ⟨tb, .inl hq⟩)⟩
    · exact ⟨.inl (.inr (.inr (.inl ⟨tb, hq⟩))), ha.noLive q (.inl ⟨tb, .inr hq⟩)⟩
    · exact ⟨.inl (.inr (.inr (.inr (.inr (.inl hq))))), ha.noLive q (.inr (.inl hq))⟩
    · have hq' : InRange it 1 q := by rw [ha.itTbk]; exact hq
      exact ⟨.inr hq', ha.noLive q (.inr (.inr (.inl hq')))⟩
    · exact ⟨.inl (.inr (.inr (.inr (.inr (.inr (.inl hq)))))), ha.noLive q (.inr (.inr (.inr (.inl hq))))⟩
    · exact ⟨.inl (.inr (.inr (.inr (.inl hq)))), ha.noLive q (.inr (.inr (.inr (.inr (.inl hq)))))⟩
  have fixSt : ∀ q, (A.Reads rows base L cell q ∨ InRange it 1 q) →
      (d.get? q).isSome ∧ OffRt σ T tbs off lines q ∧ ¬ InRegions (h0.block 200) q ∧ ¬ stk R S q := by
    rintro q (hq | hq)
    · have hq' := rd hq
      exact ⟨hq'.1.m, hq'.1.off, hq'.2.1, hq'.1.stk⟩
    · rw [eq_of_inRange_one hq]; exact ⟨itm, itOff, itSt.2.1, itSt.2.2.2⟩
  have fixOut : ∀ q, (d.get? q).isSome → ¬ RtMem σ T lines d q → ¬ InRegions (h0.block 200) q →
      ¬ stk R S q → ¬ InLive σ q → GotApart q 1 →
      (m1.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InLive σ' q ∧ ¬ scratchRet m1 (Sap + 224) q ∧
        GotApart q 1 := fun q hm hr hst hstk hl hg ↦
    ⟨hkm _ hm, notOwn' (nb hm hr hst), notLive' hr hl (nb hm hr hst), fun h' ↦ hstk (scrStk h'), hg⟩
  -- The RowSet's words, the vtables' slots and the TLS descriptor.
  have hrows8 : ∀ (tb : Tbl) {k v : Nat}, k + 8 ≤ 32 →
      WordAt d (rows + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k) 8 v →
      WordAt m1.dmem (rows + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 k) 8 v := fun tb k v hk hw ↦ by
    rw [add_ofNat_add_ofNat] at hw ⊢
    exact rowsW (by have := hH tb; omega) hw
  refine ⟨A.G σ' R rows pp base L tbk cell T w0 p wp tbs off l2, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hpre : RtPre rt (Sap + 224) σ' m1 := SMem.callPre hfix1 hs hrspm1 hkm1 hsom1 (by rw [eS]; omega)
    have hR224 : 224 ≤ R.toNat := by omega
    have eF : (R - 224#64).toNat = R.toNat - 224 := KeccakGkr.toNat_sub_of_le hR224
    exact
    { rsp := by
        rw [hrsp1]
        show R - 8#64 = R - 224#64 + BitVec.ofNat 64 216
        apply BitVec.eq_of_toNat_eq
        rw [KeccakGkr.toNat_add_of_lt (by rw [eF]; omega), eF, KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
        omega
      rdi := hrdi1
      rsi := hrsi1
      rdx := hrdx1
      df := hdf1
      P64 := show L < 2 ^ 64 by omega
      frameLo := by show Sap + 8 ≤ (R - 224#64).toNat; rw [eF]; omega
      frameHi := by show (R - 224#64).toNat + 224 ≤ 2 ^ 64; rw [eF]; have := hhi; omega
      align := by show (R - 224#64).toNat % 16 = 0; rw [eF]; have := hf.align; omega
      got := fun l hl i hi hin ↦ hf.got l hl i hi (got_frame hsap hlo hhi hin)
      sw := ha.sw
      sd := ha.sd
      pre := hpre
      stackLive := fun q hq ↦ hsl q (scrStk hq)
      sfNw := ha.sfNw
      vec := fun tb ↦ ⟨by
          have := rowsW (o := tb.H) (n := 8) (by have := hH tb; omega) (ha.vec tb).1
          exact this,
        hrows8 tb (k := 8) (by decide) (ha.vec tb).2⟩
      clen := fun tb ↦ hrows8 tb (k := 16) (by decide) (ha.clen tb)
      len := fun tb ↦ rowsW (o := tb.H + 24) (n := 8) (by have := hH tb; omega) (ha.len tb)
      c0cap := ha.c0cap
      cap63 := ha.cap63
      c0le := ha.c0le
      ptrs := fun tb c hc' ↦ wk (fun i hi ↦ rd (.inr (.inl ⟨tb, c, hc', inRange_add (by decide) hi⟩)))
        (ha.ptrs tb c hc')
      parts := fun tb ↦
        { rs := fun j hj ↦ by
            have hL : L ≠ 0 := by have : j < L := hj; omega
            exact ppM1 hL (o := 24 * j) (by have : j < L := hj; omega) ((hpm hL).ok j hj).1
          op := fun j hj ↦ by
            have hj' : j < L := hj
            have hL : L ≠ 0 := by omega
            have hw := ((hpm hL).ok j hj).2.1
            have e : wordOf C1.d0 (outA C1.base j + 32#64) 8 = (A.op j).toNat := (outD1 (o := 32) hj' (by decide) (ha.op j hj')).2
            rw [e] at hw
            show WordAt m1.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8) 8 (A.op j).toNat
            rw [add_ofNat_add_ofNat]
            exact ppM1 hL (by omega) hw
          ol := fun j hj ↦ by
            have hj' : j < L := hj
            have hL : L ≠ 0 := by omega
            have hw := ((hpm hL).ok j hj).2.2
            have e : wordOf C1.d0 (outA C1.base j + 40#64) 8 = A.ol j := (outD1 (o := 40) hj' (by decide) (ha.ol j hj')).2
            rw [e] at hw
            show WordAt m1.dmem (pp + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16) 8 (A.ol j)
            rw [add_ofNat_add_ofNat]
            exact ppM1 hL (by omega) hw
          cp := fun j hj ↦ outW (o := 48) hj (by have := hH tb; omega) (ha.cp tb j hj)
          nc := fun j hj ↦ outW (o := 48) hj (by have := hH tb; omega) (ha.nc tb j hj)
          cl := fun j hj c hc' ↦ wk (fun i hi ↦ rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            ⟨tb, j, hj, c, hc', inRange_add (by decide) hi⟩)))))))) (ha.cl tb j hj c hc') }
      fit := fun tb ↦
        { ent := by
            show NoWrap pp (24 * L + 8)
            by_cases hL : L = 0
            · rw [hp8 hL, hL]; unfold NoWrap; simp
            · exact (hpm hL).nw8
          rs := ha.rsNw tb
          vec := ha.vecNw tb
          tasks := ha.tasks tb
          rows := by have := ha.rowsLt tb; exact Nat.lt_trans this (by decide) }
      rowsLt := ha.rowsLt
      srcW := fun tb j hj c hc' ↦ wk (fun i hi ↦ rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨tb, j, hj, c, hc', inRange_add (by decide) (by omega)⟩)))))))) (ha.srcW tb j hj c hc')
      rows := fun tb j (hj : j < L) c (hc' : c < A.nc tb j) i (hi : i < A.cl tb j c) ↦ by
        obtain ⟨bs, hbs, hin⟩ := ha.srcB tb j hj c hc'
        obtain ⟨bo, hbo, hino⟩ := ha.offsB tb j hj c hc'
        have h63 := (hLA.2.2 _ (ha.live bs (List.mem_append_right _ hbs)).1).2.2.2
        have h63o := (hLA.2.2 _ (ha.live bo (List.mem_append_right _ hbo)).1).2.2.2
        exact Trace.Append.SrcRow.of_agree hj hc' hi
          (show tb.kind.size * A.cl tb j c < 2 ^ 64 by have := inBlock_size hin; omega)
          (show 4 * A.ol j < 2 ^ 64 by have := inBlock_size hino; omega)
          (ha.srcRows m2 hpass tb j hj c hc' i hi) fun q ⟨j', hj', c', hcc, hq⟩ ↦ by
            have src1 : A.SrcReads L q → m1.dmem.get? q = m2.get? q := fun hr ↦ by
              obtain ⟨hst, hb, hsv⟩ := ha.srcStill q hr
              rw [unch hst.m (not_rtMem hst.off hst.m) hb hsv hst.stk, hs1 _ hst.it]
            rcases hq with hq | hq | hq
            · have hq' := rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨tb, j', hj', c', hcc, hq⟩)))))))
              rw [calm1 hq', keep _ hq'.1]
            · exact src1 ⟨tb, j', hj', c', hcc, .inl hq⟩
            · exact src1 ⟨tb, j', hj', c', hcc, .inr hq⟩
      live := fun bb hb ↦ by
        rcases mem_pp (A := A) (pp := pp) (L := L) hb with hb | ⟨hL, rfl⟩
        · exact ⟨blkLive bb hb, (ha.live bb hb).2⟩
        · exact ⟨(hpm hL).live, by show 0 < 24 * L; omega⟩
      sfApart := ha.sfApart
      chunkNe := ha.chunkNe
      bpOther := fun bb hb hmem ↦ by
        change bb ∈ A.Bp pp L at hb
        change bb ∈ A.sfBlks at hmem
        unfold ASrc.Bp at hb
        rcases List.mem_append.mp hb with h' | h'
        · by_cases hL : L = 0
          · simp [hL] at h'
          · simp only [hL, ↓reduceIte, List.mem_singleton] at h'
            exact ppNot hL bb (List.mem_append_left _ hmem) h'
        · exact ha.bsOther bb h' hmem
      entB := fun hP ↦ ⟨(pp, 24 * L), by
          have hL : L ≠ 0 := by have : 0 < L := hP; omega
          show (pp, 24 * L) ∈ A.Bp pp L
          simp [ASrc.Bp, hL], le_rfl, le_rfl⟩
      rsB := fun tb j (hj : j < L) ↦ by
        obtain ⟨bb, hb, hin⟩ := ha.rsB tb j hj
        exact ⟨bb, List.mem_append_right _ hb, hin⟩
      vecB := fun tb j (hj : j < L) c (hc' : c < A.nc tb j) ↦ by
        obtain ⟨bb, hb, hin⟩ := ha.vecB tb j hj c hc'
        exact ⟨bb, List.mem_append_right _ hb, hin⟩
      srcB := fun tb j (hj : j < L) c (hc' : c < A.nc tb j) ↦ by
        obtain ⟨bb, hb, hin⟩ := ha.srcB tb j hj c hc'
        exact ⟨bb, List.mem_append_right _ hb, hin⟩
      offsB := fun tb j (hj : j < L) c (hc' : c < A.nc tb j) ↦ by
        obtain ⟨bb, hb, hin⟩ := ha.offsB tb j hj c hc'
        exact ⟨bb, List.mem_append_right _ hb, hin⟩
      fixed := fun q (hq : _ ∨ _) ↦ by
        rcases hq with hq | ⟨hT, i, hi, hcell⟩
        · obtain ⟨hcls, hl⟩ := fixD q hq
          obtain ⟨hm, ho, hst, hstk⟩ := fixSt q hcls
          exact fixOut q hm (not_rtMem ho hm) hst hstk hl ho.2.1
        · obtain ⟨hm, hr, hst, -, hstk, -⟩ := cellSt i hi q hcell
          exact fixOut q hm hr hst hstk (ha.noLive q (.inr (.inr (.inr (.inr (.inr ⟨i, hi, hcell⟩))))))
            (ha.cellGot i hi q hcell)
      hdrApart := fun tb q hq ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := ha.hdrApart tb q hq
        have hcq := rd (.inl (hdr_rows ha.sfNw tb hq))
        refine ⟨h1, h2, fun hi ↦ hcq.1.it (ha.itTbk ▸ hi), h3, h4, fun ⟨hT, hpm1⟩ ↦ ?_⟩
        exact hcq.1.pool hT p wp (hpp hT).1.pre.pool ((poolIff hT q).mp hpm1)
      scrApart := fun q ⟨hT, i, hi, hsc⟩ hfx ↦ by
        obtain ⟨hm, ho, -, -⟩ := fixSt q (fixD q hfx).1
        rcases hsc with hsc | hsc
        · exact ho.2.2 i hi (.inl hsc)
        · exact not_rtMem ho hm (R2.newLines i hi q hsc)
      scrPool := fun q ⟨hT, i, hi, hsc⟩ ⟨_, hpm1⟩ ↦ by
        obtain ⟨hm, ho, -, -, -, -⟩ := poolSt hT q ((poolIff hT q).mp hpm1)
        rcases hsc with hsc | hsc
        · exact ho.2.2 i hi (.inl hsc)
        · exact not_rtMem ho hm (R2.newLines i hi q hsc)
      linesB := fun hT i hi hmem ↦ by
        rcases mem_pp (A := A) (pp := pp) (L := L) hmem with hb | ⟨hL, e⟩
        · have hpos := (ha.live _ hb).2
          exact blkNotRt _ hb _ (inRange_first hpos) (R2.newLines i hi _ (inRange_first hpos))
        · exact ppNoLine hL i hi e.symm
      pub := by
        show PubPre T (xorIt tbk) cell w0 σ' m1.dmem
        have hp0 := hf.pub
        rw [ha.itTbk] at hp0 itSt itm
        obtain ⟨perf, eff, t1, t2, t3, t4, t5⟩ := hp0.topo
        have statW : ∀ {o n v : Nat}, o + n ≤ topoBytes →
            WordAt d (addrOf topologyLabel + BitVec.ofNat 64 o) n v →
            WordAt m1.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := fun hon hw ↦
          wk (fun i hi ↦ rd (.inr (.inr (.inr (.inr (.inl (.inl (inRange_word (by decide) (by omega))))))))) hw
        refine ⟨⟨perf, eff, ?_, statW (o := 8) (by decide) t2, statW (o := 16) (by decide) t3, t4, t5⟩,
          ?_, wk (fun i hi ↦ rd (.inr (.inr (.inr (.inr (.inr (.inl (inRange_add (by decide) hi))))))))
            hp0.cellW, hp0.w0, hp0.topoNw, hp0.poolNw, hp0.panicNw, hp0.itStatics, hp0.itCell,
          notOwn' (nb itm itSt.1 itSt.2.1), hp0.itGot⟩
        · have := statW (o := 0) (n := 8) (by decide) (by rw [BitVec.add_zero]; exact t1)
          rwa [BitVec.add_zero] at this
        · refine (show WordAt d1 (xorIt tbk) 1 0 by rw [← ha.itTbk]; exact hz1).of_agree fun i hi ↦ ?_
          obtain rfl : i = 0 := by omega
          rw [BitVec.add_zero]
          exact unch itm itSt.1 itSt.2.1 itSt.2.2.1 itSt.2.2.2
      tlt := hc.tlt
      vt := fun tb ↦ wk (fun i hi ↦ rd (.inr (.inr (.inl ⟨tb, inRange_add (by decide) hi⟩)))) (ha.vt tb)
      vtNw := ha.vtNw
      vtIt := fun tb i hi hin ↦
        (rd (.inr (.inr (.inl ⟨tb, inRange_add (by decide) hi⟩)))).1.it (ha.itTbk ▸ hin)
      xtlsNw := ha.xtlsNw
      xtlsOff := wk (fun i hi ↦ rd (.inr (.inr (.inr (.inl (inRange_word (o := 8) (by decide) (by omega)))))))
        ha.xtlsOff
      pool := fun hT ↦ by
        have := PoolPre.of_pool (hpp hT).1.pre (poolAt1 hT) (poolArr hT) (fun q hq ↦ by
          obtain ⟨hm, ho, hst, -⟩ := poolSt hT q hq
          exact notOwn' (nb hm (not_rtMem ho hm) hst)) (poolShut1 hT)
        rwa [ha.itTbk] at this
      poolBlk := fun hT q hq ↦ by
        have hq' := (poolIff hT q).mp hq
        obtain ⟨bb, hbb, hin, hn⟩ := ha.poolBlk hT p wp (hpp hT).1.pre.pool q hq'
        obtain ⟨hm, ho, hst, -, -, -⟩ := poolSt hT q hq'
        have hr : ¬ RtMem σ T lines d q := not_rtMem ho hm
        have hpos : 0 < bb.2 := by unfold InRange at hin; omega
        have hnl : ∀ i < T, bb ≠ lineBlock (lines i) := fun i hi e ↦ hr (.inr (.inr ⟨i, hi, e ▸ hin⟩))
        refine ⟨bb, hs.live bb (R2.keep bb hbb hpos hnl) fun hbs ↦ hst ⟨bb, hbs, hin⟩, hin, fun hmem ↦ ?_⟩
        rcases mem_pp (A := A) (pp := pp) (L := L) hmem with hb' | ⟨hL, rfl⟩
        · exact hn hb'
        · -- The parts' array is new: its bytes are `Born`, the pool's are not.
          refine nb hm hr hst ?_
          have := (hpm hL).born (q - pp).toNat (by rw [eL]; exact hin)
          rwa [addr_of_sub'] at this
      poolVt := fun hT tb i hi hpm1 ↦
        (rd (.inr (.inr (.inl ⟨tb, inRange_add (by decide) hi⟩)))).1.pool hT p wp (hpp hT).1.pre.pool
          ((poolIff hT _).mp hpm1)
      scratch := fun _ ↦ tls1
      fpGot := fun tb q hq ↦ by
        rcases hq with hq | hq | ⟨c, hc', i, hi, rfl⟩ | hq | hq | hq | hq
        · rcases hq with ⟨j, hj, hin⟩ | ⟨j, hj, hin⟩ | ⟨j, hj, c, hc', hin⟩
          · have hj' : j < L := hj
            have hL : L ≠ 0 := by omega
            have hnw : pp.toNat + 24 * L ≤ 2 ^ 64 := (hpm hL).nw
            have hgp := hpre.2.2.2.2.1.2.1 _ (hpm hL).live
            intro l hl i hi hq1
            refine hgp l hl i hi ?_
            rw [eq_of_inRange_one hq1]
            show InRange pp (24 * L) q
            have hin' : InRange (pp + BitVec.ofNat 64 (24 * j)) 24 q := hin
            have e : (pp + BitVec.ofNat 64 (24 * j)).toNat = pp.toNat + 24 * j := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hin'
            rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
            omega
          · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
            exact (outC (out_in3 (o := 48) ho64 hj (by have := hH tb; omega))).1.off.2.1
          · exact (rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨tb, j, hj, c, hc', hin⟩)))))))).1.off.2.1
        · exact (rd (.inl (hdr_rows ha.sfNw tb hq))).1.off.2.1
        · exact (rd (.inr (.inl ⟨tb, c, hc', inRange_add (by decide) hi⟩))).1.off.2.1
        · obtain ⟨j, hj, c, hc', hq | hq | hq⟩ := hq
          · exact (rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨tb, j, hj, c, hc', hq⟩)))))))).1.off.2.1
          · exact (ha.srcStill q ⟨tb, j, hj, c, hc', .inl hq⟩).1.off.2.1
          · exact (ha.srcStill q ⟨tb, j, hj, c, hc', .inr hq⟩).1.off.2.1
        · exact (rd (.inr (.inr (.inr (.inr (.inl hq)))))).1.off.2.1
        · exact (rd (.inr (.inr (.inr (.inr (.inr (.inl hq))))))).1.off.2.1
        · exact (rd (.inr (.inr (.inl ⟨tb, hq⟩)))).1.off.2.1
      chunkInj := ha.chunkInj }
  · -- `RowSet::append` writes neither the stack nor the frame.
    intro q hq hw
    have hrspm : rspOf m = R := hrsp
    have hstk : stk R S q := hq.elim (fun h' ↦ scr_stk hF hrspm h') (frame_stk' hF)
    have hw' : (∃ tb : Tbl, InRange (rows + BitVec.ofNat 64 tb.H) 32 q ∨ InRegions ((A.hc0 tb).block 24) q ∨
        ∃ c < A.c0 tb, InRange (A.cp0 tb c) tb.tab.cb q) ∨ (2 ≤ T ∧ PoolMem p wp T m1.dmem q) ∨
        (2 ≤ T ∧ ∃ i < T, InScratch (scratchCell (tbs i) off) (l2 i) q) := hw
    rcases hw' with ⟨tb, hw | ⟨bb, hbb, hin⟩ | ⟨c, hc', hin⟩⟩ | ⟨hT, hpm1⟩ | ⟨hT, i, hi, hsc⟩
    · exact (rd (.inl (hdr_rows ha.sfNw tb hw))).1.stk hstk
    · exact h.stkLive q hstk ⟨bb, (ha.live bb (buf_sfBlks (A := A) (tb := tb) hbb)).1, hin⟩
    · exact h.stkLive q hstk ⟨_, (ha.live _ (chunk_sfBlks (A := A) (tb := tb) hc')).1, hin⟩
    · exact (hpp hT).1.lowPool q ((poolIff hT q).mp hpm1) hstk
    · have ho := hc.rtOff q (.inl hstk)
      rcases hsc with hsc | hsc
      · exact ho.2.2 i hi (.inl hsc)
      · exact not_rtMem ho (hc.lowOk q hstk).1 (R2.newLines i hi q hsc)
  · -- The parts' array: none of the `RowSet`'s buffers, no line.
    intro hL
    exact ⟨show 0 < 24 * L by omega, fun tb hmem ↦ ppNot hL _ (buf_sfBlks (A := A) (tb := tb) hmem) rfl,
      fun _ i hi ↦ ppNoLine hL i hi⟩
  · -- The counts' buffer: none of the `RowSet`'s buffers, no line.
    intro hL
    refine ⟨show 0 < 8 * L by omega, fun tb hmem ↦ ?_, fun _ i hi ↦ hbline hL i hi⟩
    have hb := buf_sfBlks (A := A) (tb := tb) hmem
    exact blkNotRt _ hb b (inRange_first (b := (b, 8 * L)) (by omega))
      (by have := (hbl hL).2 0 (by omega); rwa [BitVec.add_zero] at this)
  · -- The parts' array is new since `L731`, the counts' buffer since `L567`: none holds a `RowSet` byte.
    intro q hf tb hw
    have hnew : C1.Born q ∨ RtMem σ T lines d q := by
      rcases hf with ⟨hL, hin⟩ | ⟨hL, hin⟩
      · have := (hpm hL).born (q - pp).toNat (by rw [eL]; exact hin)
        rw [addr_of_sub'] at this
        exact .inl this
      · have := (hbl hL).2 (q - b).toNat hin
        rw [addr_of_sub'] at this
        exact .inr this
    have hw' : InRange (rows + BitVec.ofNat 64 tb.H) 32 q ∨ InRegions ((A.hc0 tb).block 24) q ∨
        ∃ c < A.c0 tb, InRange (A.cp0 tb c) tb.tab.cb q := hw
    rcases hw' with hw | ⟨bb, hbb, hin⟩ | ⟨c, hc', hin⟩
    · have hq := rd (.inl (hdr_rows ha.sfNw tb hw))
      have hr := not_rtMem hq.1.off hq.1.m
      exact hnew.elim (nb hq.1.m hr hq.2.1) hr
    · have hb := buf_sfBlks (A := A) (tb := tb) hbb
      exact hnew.elim (blkNotBorn bb hb hin) (blkNotRt bb hb q hin)
    · have hb := chunk_sfBlks (A := A) (tb := tb) hc'
      exact hnew.elim (blkNotBorn _ hb hin) (blkNotRt _ hb q hin)

end

end

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.app_call

end ProverX64V3Clmul.Pool.FinishCall
