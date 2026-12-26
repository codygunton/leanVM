module

public import ProverX64V3Clmul.Pool.FinishCall.App

/-!
# `RowSet::append`'s precondition at `finish`'s call site, in parts (x86-64)

`AppSite` (App.lean) is assembled by `appSite_of` from:

- `RsWords`: the caller's values' words in the `RowSet` (`vec`, `clen`, `len`, `ptrs`): the chunks'
  `Vec` of each table, its length, the table's length, each chunk's pointer;
- `AppRowSet`: the `RowSet`'s shape (`c0cap`, `cap63`, `c0le`, `chunkNe`, `chunkInj`, `sfApart`),
  which the call site derives from `ObjsHeld`'s `RowSetAt` (`AtFin.appRowSet`, Top/FinApp.lean);
- `AppSfBlks` and `sfNw`: the `RowSet`'s blocks live, none of `steps`' block, in no line; its 192
  bytes not wrapping (`AtFin.appSfBlks`, `AtFin.rowsNw`);
- `AppRo`: `RowSet::append`'s vtables' `call` words and `IN_TASK`'s TLS descriptor (the entry's
  `AppendRoAt`, `FinEnv.appRo`, Top/FinLink.lean);
- `AppFixed`: the fixed bytes `RowSet::append` keeps (the `RowSet`'s words, the vtables' slots, the
  statics, `IN_TASK`, `WORKER_ID`, the TLS descriptor, the workers' cells) in no live block, the cells
  off the GOT slots, the `RowSet`'s words apart from the other fixed bytes (`AtFin.appFixed`);
- `poolBlk`: the pool's memory in live blocks none of the `RowSet`'s or `Bs`, from `PoolBlks` for
  blocks holding them (`PoolBlks.poolBlk`; `AtFin.appPool`);
- `AppRest`: the rest of `AppSite`, still explicit.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace.Append (Tbl CallG AppendCallPre InLive Parts PartsBytes SrcBytes SrcRow centry
  chunksOf xorIt AppW)

@[expose] public section

/-- A `Vec`'s block, for a capacity of one element or more. -/
theorem mem_vecBlock {h : VecHdr} (size : Nat) (hc : h.cap ≠ 0) :
    (h.ptr, size * h.cap.toNat) ∈ h.block size := by
  rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc)]
  exact List.mem_singleton_self _

/-- **The caller's values' words in the `RowSet` at `rows`** (`AppSite`'s `vec`, `clen`, `len`,
`ptrs`): table `tb`'s chunks' `Vec` `hc0 tb` at `H`, its length `c0 tb` at `H + 16`, the table's
length `start tb` at `H + 24`, chunk `c`'s pointer `cp0 tb c`. -/
structure RsWords (A : ASrc) (d : DataMem) (rows : BitVec 64) : Prop where
  vec : ∀ tb : Tbl, RawVecAt d (rows + BitVec.ofNat 64 tb.H) (A.hc0 tb)
  clen : ∀ tb : Tbl, WordAt d (rows + BitVec.ofNat 64 tb.H + 16#64) 8 (A.c0 tb)
  len : ∀ tb : Tbl, WordAt d (rows + BitVec.ofNat 64 (tb.H + 24)) 8 (A.start tb)
  ptrs : ∀ tb, ∀ c < A.c0 tb, WordAt d (centry (A.hc0 tb).ptr c + 8#64) 8 (A.cp0 tb c).toNat

/-- **The `RowSet`'s shape** (`AppSite`'s `c0cap`, `cap63`, `c0le`, `chunkNe`, `chunkInj`,
`sfApart`): each table's chunk count within its capacity and the chunks its length fills, its
chunks' buffer below `2 ^ 63` bytes; a chunk not the buffer, the chunks distinct, two tables' blocks
distinct. -/
structure AppRowSet (A : ASrc) : Prop where
  c0cap : ∀ tb, A.c0 tb ≤ (A.hc0 tb).cap.toNat
  cap63 : ∀ tb, 24 * (A.hc0 tb).cap.toNat < 2 ^ 63
  c0le : ∀ tb, A.c0 tb ≤ chunksOf (A.start tb)
  chunkNe : ∀ tb, ∀ c < A.c0 tb, (A.cp0 tb c, tb.tab.cb) ≠ ((A.hc0 tb).ptr, 24 * (A.hc0 tb).cap.toNat)
  chunkInj : ∀ tb c c', c < A.c0 tb → c' < A.c0 tb → c ≠ c' → A.cp0 tb c ≠ A.cp0 tb c'
  sfApart : ∀ tb t, tb ≠ t → ∀ b ∈ A.sfBlk tb, b ∉ A.sfBlk t

/-- **The `RowSet`'s blocks** (`AppSite`'s `live`, `blkSteps`, `blkLines` for `A.sfBlks`): live,
of a byte or more, none of `steps`' block, in no worker's line. -/
structure AppSfBlks (A : ASrc) (σ : RtState) (h0 : VecHdr) (T : Nat) (lines : Nat → BitVec 64 × Nat) :
    Prop where
  live : ∀ b ∈ A.sfBlks, b ∈ σ.live ∧ 0 < b.2
  blkSteps : ∀ b ∈ A.sfBlks, b ∉ h0.block 200
  blkLines : ∀ b ∈ A.sfBlks, ∀ i < T, ∀ q, InRange b.1 b.2 q →
    ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

/-- **The outputs' blocks `Bs`** (`AppSite`'s `live`, `blkSteps`, `blkLines` for `A.Bs`, `bsOther`,
`rsB`, `rsNw`): live, of a byte or more, none of `steps`' block, in no line, none of the `RowSet`'s;
output `j`'s table `tb` `Rows`' pointer and length (16 bytes at `48 + H + 8`) in one of them, not
wrapping. -/
structure AppBs (A : ASrc) (σ : RtState) (h0 : VecHdr) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (base : BitVec 64) (L : Nat) : Prop where
  liveBs : ∀ b ∈ A.Bs, b ∈ σ.live ∧ 0 < b.2
  blkStepsBs : ∀ b ∈ A.Bs, b ∉ h0.block 200
  blkLinesBs : ∀ b ∈ A.Bs, ∀ i < T, ∀ q, InRange b.1 b.2 q →
    ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q
  bsOther : ∀ b ∈ A.Bs, b ∉ A.sfBlks
  rsB : ∀ tb : Tbl, ∀ j < L, ∃ b ∈ A.Bs, InBlock b (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16
  rsNw : ∀ tb : Tbl, ∀ j < L, NoWrap (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 16

/-- **The outputs' `RowSet`s' words** (`AppSite`'s `cp`, `nc`, `cl`, `srcW`): output `j`'s table
`tb` chunks' `Vec` pointer `cp tb j` and length `nc tb j`, chunk `c`'s length `cl tb j c` and
pointer `src tb j c`. -/
structure OutWords (A : ASrc) (d : DataMem) (base : BitVec 64) (L : Nat) : Prop where
  cp : ∀ tb : Tbl, ∀ j < L, WordAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 8)) 8 (A.cp tb j).toNat
  nc : ∀ tb : Tbl, ∀ j < L, WordAt d (outA base j + 48#64 + BitVec.ofNat 64 (tb.H + 16)) 8 (A.nc tb j)
  cl : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, WordAt d ((A.Q base L 0 tb).vec j c + 16#64) 8 (A.cl tb j c)
  srcW : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j,
    WordAt d ((A.Q base L 0 tb).vec j c + 8#64) 8 (A.src tb j c).toNat

/-- **The outputs' chunks' `Vec`s and chunks in `Bs`** (`AppSite`'s `vecB`, `srcB`). -/
structure AppVecs (A : ASrc) (base : BitVec 64) (L : Nat) : Prop where
  vecB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs, InBlock b ((A.Q base L 0 tb).vec j c + 8#64) 16
  srcB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs,
    InBlock b (A.src tb j c) (tb.kind.size * A.cl tb j c)

/-- **The outputs' chunks' `Vec`s' ends and offsets** (`AppSite`'s `vecNw`, `offsB`): a table of a
chunk or more, its chunks' `Vec`s end below `2 ^ 64`, and output `j`'s offsets lie in a block of
`Bs`. -/
structure AppOffs (A : ASrc) (base : BitVec 64) (L : Nat) : Prop where
  vecNw : ∀ tb : Tbl, ∀ j < L, 0 < A.nc tb j → (A.cp tb j).toNat + 24 * A.nc tb j < 2 ^ 64
  offsB : ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∃ b ∈ A.Bs, InBlock b (A.op j) (4 * A.ol j)

section
variable [Kraken.Labels]

/-- **`RowSet::append`'s read-only objects** (`AppSite`'s `vt`, `vtNw`, `xtlsNw`, `xtlsOff`): each
table's vtable's `call` word holding its trampoline, the vtable not wrapping; `IN_TASK`'s TLS
descriptor not wrapping, its offset word `0`. -/
structure AppRo (d : DataMem) : Prop where
  vt : ∀ tb : Tbl, WordAt d (tb.vt + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! tb.kind.trampoline).toBitVec.toNat
  vtNw : ∀ tb : Tbl, NoWrap tb.vt (vtableCall + 8)
  xtlsNw : NoWrap (addrOf inTaskTlsld) 16
  xtlsOff : WordAt d (addrOf inTaskTlsld + 8#64) 8 0

/-- **The fixed bytes `RowSet::append` keeps** (`AppSite`'s `noLive`, `cellGot`, `hdrApart`): the
`RowSet`'s words, the vtables' `call` slots, the statics, `IN_TASK`,
`WORKER_ID`, `IN_TASK`'s TLS descriptor and the workers' `SCRATCH` cells in no live block; the cells
off the GOT slots; the `RowSet`'s words none of the vtables' slots, the statics, `WORKER_ID` or the
TLS descriptor. -/
structure AppFixed (σ : RtState) (it cell : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (rows : BitVec 64) : Prop where
  noLive : ∀ q, (∃ tb : Tbl, InRange (rows + BitVec.ofNat 64 tb.H) 32 q ∨
      InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange it 1 q ∨
    InRange cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q ∨
    (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) → ¬ InLive σ q
  cellGot : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → GotApart q 1
  hdrApart : ∀ (tb : Tbl) q, InRange (rows + BitVec.ofNat 64 tb.H) 32 q →
    ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧ ¬ Statics q ∧ ¬ InRange cell 8 q ∧
      ¬ InRange (addrOf inTaskTlsld) 16 q

/-- **The pool's memory in live blocks none of `Bl`'s**, with two threads or more, for the pool at
`p` (its workers at `wp`) between two dispatches in memory `d`, the runtime at `σ`: each byte of its
memory in a live block (`live`: the pool's own blocks, `PoolLive`), none of `Bl`'s blocks holding one
(`off`). -/
structure PoolBlks (T : Nat) (σ : RtState) (Bl : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  live : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, PoolMem p wp T d q → InLive σ q
  off : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ b ∈ Bl, ∀ q, InRange b.1 b.2 q → ¬ PoolMem p wp T d q

/-- **`AppSite`'s `poolBlk`** from `PoolBlks`, for blocks `Bl'` among `Bl`. -/
theorem PoolBlks.poolBlk {T : Nat} {σ : RtState} {Bl Bl' : List (BitVec 64 × Nat)} {d : DataMem}
    (h : PoolBlks T σ Bl d) (hsub : ∀ b ∈ Bl', b ∈ Bl) :
    2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, PoolMem p wp T d q →
      ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ Bl' := fun hT p wp hpa q hq ↦ by
  obtain ⟨b, hb, hin⟩ := h.live hT p wp hpa q hq
  exact ⟨b, hb, hin, fun hb' ↦ h.off hT p wp hpa b (hsub b hb') q hin hq⟩

/-- **The rest of `AppSite`**: its fields but `RsWords`', `AppRowSet`'s, `AppSfBlks`', `AppBs`',
`OutWords`', `AppVecs`', `AppOffs`', `AppRo`'s, `AppFixed`'s, `poolBlk` and `sfNw`; and `RsWords`,
`OutWords`; an output with a chunk of rows has an offset (`olPos`, for `AppOffs`). -/
structure AppRest (A : ASrc) (R : BitVec 64) (S : Nat) (it cell base : BitVec 64) (T : Nat)
    (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (fx : Nat → List (BitVec 64 × Nat)) (L : Nat) (tot : BitVec 64) (seg : Nat → BitVec 64) (P : Nat)
    (d : DataMem) (sv : BitVec 64) (h0 : VecHdr) (rows tbk : BitVec 64) (Sap Sw Sd : Nat) : Prop where
  words : RsWords A d rows
  itTbk : it = xorIt tbk
  sw : Sw ≤ Sap
  sd : Sd + drainFrame ≤ Sap
  op : ∀ j < L, WordAt d (outA base j + 32#64) 8 (A.op j).toNat
  ol : ∀ j < L, WordAt d (outA base j + 40#64) 8 (A.ol j)
  owords : OutWords A d base L
  tasks : ∀ tb : Tbl, 32 * (A.Q base L 0 tb).chunksBefore L < 2 ^ 62
  rowsLt : ∀ tb : Tbl, A.start tb + (A.Q base L 0 tb).rowsBefore L 0 < 2 ^ 62
  olPos : ∀ tb : Tbl, ∀ j < L, 0 < A.nc tb j → 0 < A.ol j
  srcRows : ∀ m2, Passed R S it T σ tbs off lines fx L tot seg P d m2 →
    ∀ tb : Tbl, ∀ j < L, ∀ c < A.nc tb j, ∀ i < A.cl tb j c,
      SrcRow tb.kind (A.Q base L 0 tb) (A.start tb) (A.src tb) (A.bytes tb) m2 j c i
  srcStill : ∀ q, A.SrcReads L q → Still R S it T σ tbs off lines d q ∧ ¬ InRegions (h0.block 200) q ∧
    ¬ InRange sv 24 q
  calm : ∀ q, A.Reads rows base L cell q → Calm R S it T σ tbs off lines fx L tot seg P d sv h0 q

/-- **`AppSite` from its parts.** -/
theorem appSite_of {A : ASrc} {R : BitVec 64} {S : Nat} {it cell base : BitVec 64} {T : Nat}
    {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {fx : Nat → List (BitVec 64 × Nat)} {L : Nat} {tot : BitVec 64} {seg : Nat → BitVec 64} {P : Nat}
    {d : DataMem} {sv : BitVec 64} {h0 : VecHdr} {rows tbk : BitVec 64} {Sap Sw Sd : Nat}
    (hs : AppRowSet A) (hnw : NoWrap rows 192) (hsf : AppSfBlks A σ h0 T lines)
    (hbs : AppBs A σ h0 T lines base L) (hv : AppVecs A base L) (ho : AppOffs A base L)
    (hro : AppRo d) (hfx : AppFixed σ it cell T tbs off rows)
    (hpb : 2 ≤ T → ∀ p wp, PoolAt p wp T d → ∀ q, PoolMem p wp T d q →
      ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ b ∉ A.sfBlks ++ A.Bs)
    (hr : AppRest A R S it cell base T σ tbs off lines fx L tot seg P d sv h0 rows tbk Sap Sw Sd) :
    AppSite A R S it cell base T σ tbs off lines fx L tot seg P d sv h0 rows tbk Sap Sw Sd where
  itTbk := hr.itTbk
  sw := hr.sw
  sd := hr.sd
  sfNw := hnw
  vec := hr.words.vec
  clen := hr.words.clen
  len := hr.words.len
  c0cap := hs.c0cap
  cap63 := hs.cap63
  c0le := hs.c0le
  ptrs := hr.words.ptrs
  op := hr.op
  ol := hr.ol
  cp := hr.owords.cp
  nc := hr.owords.nc
  cl := hr.owords.cl
  rsNw := hbs.rsNw
  vecNw := ho.vecNw
  tasks := hr.tasks
  rowsLt := hr.rowsLt
  srcW := hr.owords.srcW
  srcRows := hr.srcRows
  srcStill := hr.srcStill
  live := fun b hb ↦ (List.mem_append.1 hb).elim (hsf.live b) (hbs.liveBs b)
  blkSteps := fun b hb ↦ (List.mem_append.1 hb).elim (hsf.blkSteps b) (hbs.blkStepsBs b)
  blkLines := fun b hb ↦ (List.mem_append.1 hb).elim (hsf.blkLines b) (hbs.blkLinesBs b)
  sfApart := hs.sfApart
  chunkNe := hs.chunkNe
  chunkInj := hs.chunkInj
  bsOther := hbs.bsOther
  rsB := hbs.rsB
  vecB := hv.vecB
  srcB := hv.srcB
  offsB := ho.offsB
  calm := hr.calm
  noLive := hfx.noLive
  poolBlk := hpb
  cellGot := hfx.cellGot
  hdrApart := hfx.hdrApart
  vt := hro.vt
  vtNw := hro.vtNw
  xtlsNw := hro.xtlsNw
  xtlsOff := hro.xtlsOff

end

end

end ProverX64V3Clmul.Pool.FinishCall
