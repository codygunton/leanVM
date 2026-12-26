module

public import ProverX64V3Clmul.Trace.Append.Links
public import ProverAsm.Heavy

/-!
# `RowSet::append`'s precondition in its caller's terms (x86-64)

`AppendPre` is stated with the run's ghosts (`AGhost`): besides the call's values, per table the
bytes its dispatch keeps, those in no live block, those the resize keeps, the blocks it keeps live
and its footprint. A caller (`segments::finish`) knows none of these; it knows its own values: the
`RowSet`, the parts' array and what each entry points to, the runtime, the pool and the workers'
scratches (`CallG`), and where they lie: each in a live heap block it names, in bytes in no live
block (`CallG.Fixed`, the `RowSet`'s words, the statics, the vtables' slots and the thread's
thread-locals), or, the pool's memory, in the pool's own live blocks, none of those it names.

`AppendCallPre` is the precondition in those terms, and `append_call_pre` gives `AppendPre` for the
canonical ghosts `CallG.ghost`. A new parts' array is a new `CallG`, so new ghosts.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The caller's values at `RowSet::append`'s call**: the runtime at `σ`; the frame `F` (RSP
`F + 216` at the entry); the `RowSet` `sf` (`self`); the parts' array at `pp` of `P` entries, part
`p`'s `RowSet` at `rs p`, its offsets at `op p`, `ol p` of them. Per table `tb`: `self`'s length
`start tb` and chunks' `Vec` `hc0 tb` holding `c0 tb` chunks, chunk `c` at `cp0 tb c`; part `p`'s
`nc tb p` chunk `Vec`s at `cp tb p`, chunk `c` of `cl tb p c` rows at `src tb p c`, the rows'
bytes as the dispatch writes them `bytes tb`. The live blocks the parts' bytes lie in `Bp`;
`IN_TASK`'s block of thread-local storage `tbk`, `WORKER_ID`'s cell, `T` threads, this one `w0`;
the pool at `p`, its workers at `wp`; the workers' blocks of thread-local storage `tbs`, `SCRATCH`
at `@DTPOFF` `off`, their lines `lines`. -/
structure CallG where
  σ : RtState
  F : BitVec 64
  sf : BitVec 64
  pp : BitVec 64
  P : Nat
  rs : Nat → BitVec 64
  op : Nat → BitVec 64
  ol : Nat → Nat
  start : Tbl → Nat
  hc0 : Tbl → VecHdr
  c0 : Tbl → Nat
  cp0 : Tbl → Nat → BitVec 64
  cp : Tbl → Nat → BitVec 64
  nc : Tbl → Nat → Nat
  cl : Tbl → Nat → Nat → Nat
  src : Tbl → Nat → Nat → BitVec 64
  bytes : Tbl → Nat → Nat → UInt8
  Bp : List (BitVec 64 × Nat)
  tbk : BitVec 64
  cell : BitVec 64
  T : Nat
  w0 : Nat
  p : BitVec 64
  wp : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat

namespace CallG

variable (C : CallG)

/-- Table `tb`'s parts. -/
def Q (tb : Tbl) : Parts := ⟨C.pp, C.P, C.rs, C.op, C.ol, C.cp tb, C.nc tb, C.cl tb⟩

/-- `IN_TASK`'s address. -/
abbrev it [Kraken.Labels] : BitVec 64 := xorIt C.tbk

/-- Table `tb`'s `RowSet` words: its chunks' `Vec` and its length. -/
def Hdr (tb : Tbl) (q : BitVec 64) : Prop := InRange (C.sf + BitVec.ofNat 64 tb.H) 32 q

/-- Table `tb`'s blocks: its chunks' buffer and its chunks. -/
def sfBlk (tb : Tbl) : List (BitVec 64 × Nat) :=
  (C.hc0 tb).block 24 ++ (List.range (C.c0 tb)).map fun c ↦ (C.cp0 tb c, tb.tab.cb)

/-- The `RowSet`'s blocks. -/
def sfBlks : List (BitVec 64 × Nat) := Tbl.all.flatMap C.sfBlk

/-- The regions the call writes or gives back, but its stack and the runtime's: the `RowSet`'s words, its blocks
and the parts' blocks. The pool's bytes are off them (`AppendCallPre.entry`). -/
def regs : List (BitVec 64 × Nat) := (C.sf, 192) :: (C.sfBlks ++ C.Bp)

/-- The pool's memory at the entry `d` and the records of the workers that may start (`AGhost.PoolR`). -/
def PoolR (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem C.p C.wp C.T d q ∨ ∃ i, 0 < i ∧ i < C.T ∧ InRange (C.σ.thr i) threadBytes q

/-- What the pool's threads may write during the call (`AGhost.PoolX`). -/
def PoolX [Kraken.Labels] (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem C.p C.wp C.T d q ∨ LateMem C.σ C.T C.tbs q

variable {C} in
theorem PoolR.toX [Kraken.Labels] {d : DataMem} {q : BitVec 64} (h : C.PoolR d q) : C.PoolX d q :=
  h.imp_right fun ⟨i, h0, hi, h⟩ ↦ .inl (.inl ⟨i, h0, hi, .inl h⟩)

/-- The bytes the run shares with no one: in no live block, they are `RowSet::append`'s to read
and keep. Every table's `RowSet` words and vtable's `call` slot, the statics, `IN_TASK`, `WORKER_ID`,
`IN_TASK`'s TLS descriptor (`XTls`). The pool's memory is not among them: it is in the pool's live
blocks (`AppendCallPre.poolBlk`). -/
def Fixed [Kraken.Labels] (_d : DataMem) (q : BitVec 64) : Prop :=
  (∃ tb, C.Hdr tb q ∨ InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
    InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q

/-- **Table `tb`'s footprint**: the parts' words, its `RowSet` words, its chunks' pointers, the
parts' rows and offsets, the statics, `WORKER_ID`, its vtable's slot. -/
def FP [Kraken.Labels] (tb : Tbl) (q : BitVec 64) : Prop :=
  PartsBytes tb.H (C.Q tb) q ∨ C.Hdr tb q ∨
    (∃ c < C.c0 tb, ∃ i < 8, q = centry (C.hc0 tb).ptr c + 8#64 + BitVec.ofNat 64 i) ∨
    SrcBytes tb.kind (C.Q tb) (C.src tb) q ∨ Statics q ∨ InRange C.cell 8 q ∨
    InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q

/-- The workers' `SCRATCH` cells. -/
def Cells (q : BitVec 64) : Prop :=
  2 ≤ C.T ∧ ∃ i < C.T, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q

/-- The workers' scratches: their `SCRATCH` cells and their lines. -/
def Scr (q : BitVec 64) : Prop :=
  2 ≤ C.T ∧ ∃ i < C.T, InScratch (scratchCell (C.tbs i) C.off) (C.lines i) q

end CallG

section
variable [Kraken.Labels]

/-- **`RowSet::append`'s precondition in its caller's terms**, at the entry `m`, the caller's
values `C`:
- the call: RSP `F + 216` (`F` 16-byte aligned, the stack of `S` bytes below the frame and the
  frame in memory, apart from the runtime's GOT slots), `self` `sf`, the parts' array and count in
  RDI, RSI and RDX, the direction flag clear; the futex wake's and `drain`'s stacks within `S`; the
  runtime's call precondition, the stack in no live block;
- `self`: each table's chunks' `Vec`, its length (counting `c0 tb` chunks, no more than its rows
  fill, at most the capacity) and its rows' count; each chunk's pointer; the 192 bytes not
  wrapping around;
- the parts: their words (`PartsAt`), counts that fit (`PartsFit`), each table's rows after the
  append below `2^62`, each chunk's rows' pointer and its rows (`SrcRow`);
- the blocks: `self`'s and the parts' (`Bp`) live and nonempty, two tables' distinct, a table's
  chunks not its buffer, none of them in `Bp`; the parts' array, each part's table's words, chunk
  `Vec`s, rows and offsets in a block of `Bp`;
- the bytes in no live block (`CallG.Fixed`) and the workers' cells: data memory, not the runtime's,
  in no live block, off the call's stack and the GOT slots; the `RowSet`'s words apart from the
  other fixed bytes, the workers' scratches apart from the fixed bytes, the workers' lines none of the blocks;
- two threads or more (`finish` runs only then); the thread (`PubPre`), `num_threads()` a word,
  each vtable's `call` slot holding its trampoline, apart from `IN_TASK` and from what the pool's threads
  write; `IN_TASK`'s TLS descriptor's offset word `0`; the pool ready, the workers' scratches in place, and
  the pool's bytes apart from the call's stack, the scratches and the regions `regs` (`EntryOk`, as the call
  dispatches); `IN_TASK`'s block of thread-local storage worker 0's;
- each table's footprint (`CallG.FP`) apart from the runtime's GOT slots, its chunks at distinct
  addresses. -/
structure AppendCallPre (rt : Runtime) (S Sw Sd : Nat) (C : CallG) (m : MachineData) : Prop where
  rsp : reg m .rsp = slot C.F 216
  rdi : reg m .rdi = C.sf
  rsi : reg m .rsi = C.pp
  rdx : reg m .rdx = BitVec.ofNat 64 C.P
  df : m.df = false
  P64 : C.P < 2 ^ 64
  frameLo : S + 8 ≤ C.F.toNat
  frameHi : C.F.toNat + 224 ≤ 2 ^ 64
  align : C.F.toNat % 16 = 0
  got : GotApart (C.F - BitVec.ofNat 64 (S + 8)) (S + 184)
  sw : Sw ≤ S
  sd : Sd + drainFrame ≤ S
  pre : RtPre rt (S + 224) C.σ m
  stackLive : ∀ q, scratchRet m (S + 224) q → ¬ InLive C.σ q
  -- `self`
  sfNw : NoWrap C.sf 192
  vec : ∀ tb, RawVecAt m.dmem (C.sf + BitVec.ofNat 64 tb.H) (C.hc0 tb)
  clen : ∀ tb, WordAt m.dmem (C.sf + BitVec.ofNat 64 tb.H + 16#64) 8 (C.c0 tb)
  len : ∀ tb, WordAt m.dmem (C.sf + BitVec.ofNat 64 (tb.H + 24)) 8 (C.start tb)
  c0cap : ∀ tb, C.c0 tb ≤ (C.hc0 tb).cap.toNat
  cap63 : ∀ tb, 24 * (C.hc0 tb).cap.toNat < 2 ^ 63
  c0le : ∀ tb, C.c0 tb ≤ chunksOf (C.start tb)
  ptrs : ∀ tb, ∀ c < C.c0 tb, WordAt m.dmem (centry (C.hc0 tb).ptr c + 8#64) 8 (C.cp0 tb c).toNat
  -- the parts
  parts : ∀ tb, PartsAt tb.H (C.Q tb) m.dmem
  fit : ∀ tb, PartsFit tb.H (C.Q tb) (C.start tb)
  rowsLt : ∀ tb, C.start tb + (C.Q tb).rowsBefore C.P 0 < 2 ^ 62
  srcW : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p,
    WordAt m.dmem ((C.Q tb).vec p c + 8#64) 8 (C.src tb p c).toNat
  rows : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∀ j < C.cl tb p c,
    SrcRow tb.kind (C.Q tb) (C.start tb) (C.src tb) (C.bytes tb) m.dmem p c j
  -- the blocks
  live : ∀ b ∈ C.sfBlks ++ C.Bp, b ∈ C.σ.live ∧ 0 < b.2
  sfApart : ∀ tb t, tb ≠ t → ∀ b ∈ C.sfBlk tb, b ∉ C.sfBlk t
  chunkNe : ∀ tb, ∀ c < C.c0 tb, (C.cp0 tb c, tb.tab.cb) ≠ ((C.hc0 tb).ptr, 24 * (C.hc0 tb).cap.toNat)
  bpOther : ∀ b ∈ C.Bp, b ∉ C.sfBlks
  entB : 0 < C.P → ∃ b ∈ C.Bp, InBlock b C.pp (24 * C.P)
  rsB : ∀ tb : Tbl, ∀ p < C.P, ∃ b ∈ C.Bp, InBlock b (C.rs p + BitVec.ofNat 64 (tb.H + 8)) 16
  vecB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp, InBlock b ((C.Q tb).vec p c + 8#64) 16
  srcB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp,
    InBlock b (C.src tb p c) (tb.kind.size * C.cl tb p c)
  offsB : ∀ tb, ∀ p < C.P, ∀ c < C.nc tb p, ∃ b ∈ C.Bp, InBlock b (C.op p) (4 * C.ol p)
  -- the bytes in no live block
  fixed : ∀ q, C.Fixed m.dmem q ∨ C.Cells q → (m.dmem.get? q).isSome ∧ ¬ C.σ.own q ∧
    ¬ InLive C.σ q ∧ ¬ scratchRet m (S + 224) q ∧ GotApart q 1
  hdrApart : ∀ tb q, C.Hdr tb q → ¬ (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∧
    ¬ Statics q ∧ ¬ InRange C.it 1 q ∧ ¬ InRange C.cell 8 q ∧ ¬ InRange (addrOf inTaskTlsld) 16 q
  scrApart : ∀ q, C.Scr q → ¬ C.Fixed m.dmem q
  linesB : 2 ≤ C.T → ∀ i < C.T, lineBlock (C.lines i) ∉ C.sfBlks ++ C.Bp
  -- the thread, the pool, the scratches
  pub : PubPre C.T C.it C.cell C.w0 C.σ m.dmem
  tlt : C.T < 2 ^ 64
  vt : ∀ tb : Tbl, WordAt m.dmem (tb.vt + BitVec.ofNat 64 vtableCall) 8
    (Kraken.label! tb.kind.trampoline).toBitVec.toNat
  vtNw : ∀ tb : Tbl, NoWrap tb.vt (vtableCall + 8)
  vtIt : ∀ tb : Tbl, ∀ i < 8, ¬ InRange C.it 1 (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  xtlsNw : NoWrap (addrOf inTaskTlsld) 16
  xtlsOff : WordAt m.dmem (addrOf inTaskTlsld + 8#64) 8 0
  entry : 2 ≤ C.T → ∀ tb : Tbl, EntryOk rt (S + 224) C.σ C.T C.p C.wp C.cell ⟨C.tbs, C.off, C.lines⟩ C.regs
    tb.vt m
  tb0 : 2 ≤ C.T → C.tbs 0 = C.tbk
  poolVt : 2 ≤ C.T → ∀ tb : Tbl, ∀ i < 8,
    ¬ C.PoolX m.dmem (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  -- what `AppendPre`'s `gotFP` and `RTab.chunkInj` read
  fpGot : ∀ tb q, C.FP tb q → GotApart q 1
  chunkInj : ∀ tb c c', c < C.c0 tb → c' < C.c0 tb → c ≠ c' → C.cp0 tb c ≠ C.cp0 tb c'

namespace CallG

variable (C : CallG)

/-- What table `tb`'s resize keeps: the fixed bytes but its own `RowSet` words and the later
tables' footprint's `RowSet` words. -/
def Kr (d : DataMem) (tb : Tbl) (q : BitVec 64) : Prop :=
  C.Fixed d q ∧ ∀ t, t.idx ≤ tb.idx → ¬ C.Hdr t q

/-- Table `tb`'s blocks kept live: its own and the parts'. -/
def B (tb : Tbl) : List (BitVec 64 × Nat) := C.sfBlk tb ++ C.Bp

/-- **The canonical ghosts** at the entry's memory `d`: table `tb` keeps the fixed bytes, its
blocks' and the pool's memory (`K`); those in no live block are the fixed ones (`Z`); its resize
keeps the fixed bytes but the `RowSet` words of the tables up to it (`Kr`). -/
def ghost (d : DataMem) : AGhost where
  σ0 := C.σ
  F := C.F
  sf := C.sf
  tbk := C.tbk
  cell := C.cell
  T := C.T
  w0 := C.w0
  p := C.p
  wp := C.wp
  tbs := C.tbs
  off := C.off
  lines0 := C.lines
  rs := C.regs
  g tb :=
    { Q := C.Q tb
      start := C.start tb
      c0 := C.c0 tb
      cp0 := C.cp0 tb
      hc0 := C.hc0 tb
      src := C.src tb
      bytes := C.bytes tb
      K := fun q ↦ C.Fixed d q ∨ (∃ b ∈ C.B tb, InRange b.1 b.2 q) ∨ (2 ≤ C.T ∧ C.PoolR d q)
      Z := C.Fixed d
      Kr := C.Kr d tb
      B := C.B tb
      FP := C.FP tb }

end CallG

end

/-! ## Addresses as numbers -/

private theorem toNat_addN {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

private theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') :
    InRange a n' q := by
  unfold InRange at *; omega

/-- A byte at offset `o` of a run of `k` bytes, itself `o + k ≤ n` bytes into a block's `n`, is the
block's. -/
theorem InBlock.inRange_of {b : BitVec 64 × Nat} {a q : BitVec 64} {n o k : Nat} (hb : InBlock b a n)
    (hnw : NoWrap b.1 b.2) (hk : o + k ≤ n) (hq : InRange (a + BitVec.ofNat 64 o) k q) :
    InRange b.1 b.2 q := by
  unfold InBlock at hb
  unfold NoWrap at hnw
  have hk0 : 0 < k := by unfold InRange at hq; omega
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_addN (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- A table's `RowSet` words: 32 bytes per table, in their order. -/
theorem Tbl.H_eq : ∀ tb : Tbl, tb.H = 32 * tb.idx
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.idx_le : ∀ tb : Tbl, tb.idx ≤ 5
  | .xor | .mul | .set | .deref | .jump | .kec => by decide

namespace CallG

variable {C : CallG}

theorem mem_sfBlks {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlk tb) : b ∈ C.sfBlks :=
  List.mem_flatMap.mpr ⟨tb, by cases tb <;> simp [Tbl.all], hb⟩

theorem mem_B {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.B tb) : b ∈ C.sfBlks ++ C.Bp := by
  rcases List.mem_append.mp hb with h | h
  · exact List.mem_append_left _ (mem_sfBlks h)
  · exact List.mem_append_right _ h

theorem buf_sfBlk {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ (C.hc0 tb).block 24) : b ∈ C.sfBlk tb :=
  List.mem_append_left _ hb

theorem bp_B {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ C.Bp) : b ∈ C.B tb := List.mem_append_right _ hb

end CallG

section
variable [Kraken.Labels]

namespace CallG

variable {C : CallG}

/-- A fixed byte none table's `RowSet` word is kept by every table's resize. -/
theorem krd_of {d : DataMem} {tb : Tbl} {q : BitVec 64} (hf : C.Fixed d q) (hn : ∀ t, ¬ C.Hdr t q) :
    (C.ghost d).Krd tb q :=
  ⟨tb, Nat.le_refl _, hf, fun t _ ↦ hn t⟩

theorem fixed_of {d : DataMem} {q : BitVec 64}
    (hq : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
      InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q) :
    C.Fixed d q := by
  rcases hq with ⟨t, hq⟩ | hq
  · exact .inl ⟨t, .inr hq⟩
  · exact .inr hq

end CallG

namespace AppendCallPre

variable {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  (h : AppendCallPre rt S Sw Sd C m)
include h

theorem la : LiveApart C.σ m.dmem := h.pre.2.2.1

theorem blk_live {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlks ++ C.Bp) : b ∈ C.σ.live := (h.live b hb).1

theorem blk_nw {b : BitVec 64 × Nat} (hb : b ∈ C.σ.live) : NoWrap b.1 b.2 := (h.la.2.2 b hb).2.1

/-- A byte of the stack, from `S + 8` bytes below the frame through the return address, is the
call's. -/
theorem scr {q : BitVec 64} (h1 : C.F.toNat - (S + 8) ≤ q.toNat) (h2 : q.toNat < C.F.toNat + 224) :
    scratchRet m (S + 224) q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hrsp : (rspOf m).toNat = C.F.toNat + 216 := by
    show (reg m .rsp).toNat = _
    rw [h.rsp, slot, toNat_addN (by omega)]
  rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
  omega

theorem frameFit : FrameFit S C.F := ⟨h.frameLo, by have := h.frameHi; omega⟩

theorem eF : (C.F - 8#64).toNat = C.F.toNat - 8 := by
  have hlo := h.frameLo
  exact KeccakGkr.toNat_sub_of_le (S := 8) (by omega)

theorem frame_scr {q : BitVec 64} (hq : InRange (C.F - 8#64) 232 q) : scratchRet m (S + 224) q := by
  have hlo := h.frameLo
  have hhi := h.frameHi
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.eF]; omega), h.eF] at hq
  exact h.scr (by omega) (by omega)

theorem low_scr {q : BitVec 64} (hq : low C.F S q) : scratchRet m (S + 224) q := by
  have := low_nums h.frameFit hq
  exact h.scr this.1 (by omega)

theorem upper_scr {q : BitVec 64} (hq : upper C.F q) : scratchRet m (S + 224) q := by
  have := upper_nums h.frameHi hq
  exact h.scr (by omega) this.2

theorem fixed_noLive {q : BitVec 64} (hq : C.Fixed m.dmem q) : ¬ InLive C.σ q := (h.fixed q (.inl hq)).2.2.1

/-- A byte in a live block: not the call's stack, not the runtime's, data memory. -/
theorem live_ok {b : BitVec 64 × Nat} (hl : b ∈ C.σ.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome := by
  refine ⟨fun hs ↦ h.stackLive q hs ⟨b, hl, hq⟩, not_own_of_live h.la hl hq, ?_⟩
  rw [addr_of_sub b.1 q]
  exact (h.la.2.2 b hl).1 _ hq

theorem scr0 (h2 : 2 ≤ C.T) : TlsScratch C.σ C.T C.tbs C.off C.lines m.dmem :=
  (h.entry h2 .xor).ready.1.2.2.2.1

/-- The pool at the entry. -/
theorem pool (h2 : 2 ≤ C.T) : PoolPre C.p C.wp C.T C.it C.cell C.σ m.dmem := by
  have e : C.it = C.tbs 0 + addrOf inTaskDtpoffLabel := by rw [h.tb0 h2]; rfl
  rw [e]
  exact (h.entry h2 .xor).ready.1.2.1 h2

/-- What the pool's threads may write is in none of the blocks the caller names. -/
theorem pool_apart (h2 : 2 ≤ C.T) {q : BitVec 64} (hp : C.PoolX m.dmem q)
    {b : BitVec 64 × Nat} (hb : b ∈ C.sfBlks ++ C.Bp) : ¬ InRange b.1 b.2 q := fun hin ↦
  (entry_late h2 (h.entry h2 .xor) hp).2.2.2.2.2 ⟨b, List.mem_cons_of_mem _ hb, hin⟩

/-- **The pool's memory is in the pool's own live blocks**, none of those the caller names. -/
theorem poolBlk (h2 : 2 ≤ C.T) {q : BitVec 64} (hq : C.PoolR m.dmem q) :
    ∃ b ∈ C.σ.live, InRange b.1 b.2 q ∧ b ∉ C.sfBlks ++ C.Bp := by
  obtain ⟨l1, l2, l3, l4⟩ := (h.entry h2 .xor).ready.1.2.2.2.2.2.2.1 h2
  have key : ∀ {b : BitVec 64 × Nat}, b ∈ C.σ.live → InRange b.1 b.2 q →
      ∃ b ∈ C.σ.live, InRange b.1 b.2 q ∧ b ∉ C.sfBlks ++ C.Bp := fun {b} hb hin ↦
    ⟨b, hb, hin, fun hn ↦ h.pool_apart h2 hq.toX hn hin⟩
  rcases hq with ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | ⟨i, h0, hi, hq⟩
  · exact key l1 hq
  · exact key l2 hq
  · have hq : InRange (threadOf m.dmem C.wp i + BitVec.ofNat 64 threadParker) 4 q := hq
    exact key (l3 i hi ho).1 (BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide)
      (show threadBytes ≤ 2 ^ 32 by decide))
  · exact key (l4 i h0 hi).1 hq

/-- The bytes a table keeps: not the call's stack, not the runtime's, data memory. -/
theorem k_ok {t : Tbl} {q : BitVec 64}
    (hk : C.Fixed m.dmem q ∨ (∃ b ∈ C.B t, InRange b.1 b.2 q) ∨ (2 ≤ C.T ∧ C.PoolR m.dmem q)) :
    ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome := by
  rcases hk with hf | ⟨b, hb, hq⟩ | ⟨h2, hp⟩
  · obtain ⟨h1, h2, -, h4, -⟩ := h.fixed q (.inl hf)
    exact ⟨h4, h2, h1⟩
  · exact h.live_ok (h.blk_live (CallG.mem_B hb)) hq
  · obtain ⟨b, hb, hin, -⟩ := h.poolBlk h2 hp
    exact h.live_ok hb hin

theorem hdr_iff (tb : Tbl) {q : BitVec 64} :
    C.Hdr tb q ↔ C.sf.toNat + 32 * tb.idx ≤ q.toNat ∧ q.toNat < C.sf.toNat + 32 * tb.idx + 32 := by
  have hnw := h.sfNw
  unfold NoWrap at hnw
  have hi := tb.idx_le
  have e : (C.sf + BitVec.ofNat 64 tb.H).toNat = C.sf.toNat + 32 * tb.idx := by
    rw [toNat_addN (by rw [Tbl.H_eq]; omega), Tbl.H_eq]
  unfold CallG.Hdr
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]

/-- A table's `RowSet` word is one of the `RowSet`'s 192 bytes. -/
theorem hdr_192 {tb : Tbl} {q : BitVec 64} (hq : C.Hdr tb q) : InRange C.sf 192 q := by
  have hnw := h.sfNw
  have hi := tb.idx_le
  rw [h.hdr_iff] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

theorem hdr_eq {tb t : Tbl} {q : BitVec 64} (h1 : C.Hdr tb q) (h2 : C.Hdr t q) : tb = t := by
  rw [h.hdr_iff] at h1 h2
  exact Tbl.idx_inj (by omega)

/-- Table `tb`'s `RowSet` word at offset `o ≤ 24`, as a number. -/
theorem sf_toNat (tb : Tbl) {o : Nat} (ho : o ≤ 24) :
    (C.sf + BitVec.ofNat 64 (tb.H + o)).toNat = C.sf.toNat + 32 * tb.idx + o ∧
      C.sf.toNat + 32 * tb.idx + 32 ≤ 2 ^ 64 := by
  have hnw := h.sfNw
  unfold NoWrap at hnw
  have hi := tb.idx_le
  rw [Tbl.H_eq, toNat_addN (by omega)]
  omega

/-- The statics, `IN_TASK`, `WORKER_ID`, the vtables' slots and the TLS descriptor are none table's
`RowSet` words. -/
theorem noHdr {q : BitVec 64}
    (hq : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
      InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q)
    (t : Tbl) : ¬ C.Hdr t q := fun ht ↦ by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.hdrApart t q ht
  rcases hq with hq | hq | hq | hq | hq
  · exact h1 hq
  · exact h2 hq
  · exact h3 hq
  · exact h4 hq
  · exact h5 hq

/-- A byte of the parts' words is in a block of `Bp`. -/
theorem parts_blk (tb : Tbl) {q : BitVec 64} (hq : PartsBytes tb.H (C.Q tb) q) :
    ∃ b ∈ C.Bp, InRange b.1 b.2 q := by
  rcases hq with ⟨p, hp, hq⟩ | ⟨p, hp, hq⟩ | ⟨p, hp, c, hc, hq⟩
  · have hp' : p < C.P := hp
    obtain ⟨b, hb, hin⟩ := h.entB (Nat.lt_of_le_of_lt (Nat.zero_le _) hp')
    change InRange (C.pp + BitVec.ofNat 64 (24 * p)) 24 q at hq
    exact ⟨b, hb, InBlock.inRange_of hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) (by omega) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.rsB tb p hp
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
    have e : (C.Q tb).vec p c + 16#64 = (C.Q tb).vec p c + 8#64 + BitVec.ofNat 64 8 := by
      rw [BitVec.add_assoc]; rfl
    rw [e] at hq
    exact ⟨b, hb, InBlock.inRange_of hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) (by omega) hq⟩

/-- A byte the job reads of the sources is in a block of `Bp`. -/
theorem src_blk (tb : Tbl) {q : BitVec 64} (hq : SrcBytes tb.kind (C.Q tb) (C.src tb) q) :
    ∃ b ∈ C.Bp, InRange b.1 b.2 q := by
  obtain ⟨p, hp, c, hc, hq | hq | hq⟩ := hq
  · obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.srcB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩
  · obtain ⟨b, hb, hin⟩ := h.offsB tb p hp c hc
    exact ⟨b, hb, inBlock_inRange hin (h.blk_nw (h.blk_live (List.mem_append_right _ hb))) hq⟩

/-- Chunk `c`'s pointer word is in the table's chunks' buffer. -/
theorem ptr_blk (tb : Tbl) {c i : Nat} (hc : c < C.c0 tb) (hi : i < 8) :
    ∃ b ∈ (C.hc0 tb).block 24, InRange b.1 b.2 (centry (C.hc0 tb).ptr c + 8#64 + BitVec.ofNat 64 i) := by
  have hcap := h.c0cap tb
  have hne : (C.hc0 tb).cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap; omega
  refine ⟨((C.hc0 tb).ptr, 24 * (C.hc0 tb).cap.toNat), by rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact List.mem_singleton_self _, ?_⟩
  rw [centry, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat,
    add_ofNat_add_ofNat]
  exact inRange_self_add (by omega)

/-- **A byte of a table's footprint**: in a block of `Bp`, in the table's chunks' buffer, one of its
`RowSet` words, or a static, `WORKER_ID`'s or its vtable's slot's. -/
theorem fp_cases {tb : Tbl} {q : BitVec 64} (hq : C.FP tb q) :
    (∃ b ∈ C.Bp, InRange b.1 b.2 q) ∨ (∃ b ∈ (C.hc0 tb).block 24, InRange b.1 b.2 q) ∨ C.Hdr tb q ∨
      (C.Fixed m.dmem q ∧ ∀ t, ¬ C.Hdr t q) := by
  rcases hq with hq | hq | ⟨c, hc, i, hi, rfl⟩ | hq | hq | hq | hq
  · exact .inl (h.parts_blk tb hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inl (h.ptr_blk tb hc hi))
  · exact .inl (h.src_blk tb hq)
  all_goals
    first
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q := .inr (.inl hq)
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
        .inr (.inr (.inr (.inl hq)))
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))
    | have hx : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨
          InRange C.it 1 q ∨ InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q := .inl ⟨tb, hq⟩
      exact .inr (.inr (.inr ⟨CallG.fixed_of hx, h.noHdr hx⟩))

/-- A byte of a table's footprint in a live block: a block of `Bp` or of the table's. -/
theorem fp_live {tb : Tbl} {q : BitVec 64} (hq : C.FP tb q) :
    (∃ b ∈ C.B tb, InRange b.1 b.2 q ∧ (b ∈ C.Bp ∨ b ∈ C.sfBlk tb)) ∨ C.Fixed m.dmem q := by
  rcases h.fp_cases hq with ⟨b, hb, hq⟩ | ⟨b, hb, hq⟩ | hq | ⟨hf, -⟩
  · exact .inl ⟨b, CallG.bp_B hb, hq, .inl hb⟩
  · exact .inl ⟨b, List.mem_append_left _ (CallG.buf_sfBlk hb), hq, .inr (CallG.buf_sfBlk hb)⟩
  · exact .inr (.inl ⟨tb, .inl hq⟩)
  · exact .inr hf

/-- A byte of a worker's scratch: kept by no table, off the frame, the pool, `IN_TASK` and the GOT
slots. -/
theorem lineOff (h2 : 2 ≤ C.T) {i : Nat} (hi : i < C.T) {q : BitVec 64}
    (hq : InScratch (scratchCell (C.tbs i) C.off) (C.lines i) q) : LineOff S 0 (C.ghost m.dmem) m q := by
  have hnf : ¬ C.Fixed m.dmem q := h.scrApart q ⟨h2, i, hi, hq⟩
  -- The scratch's byte is the call's stack or in a live block apart from every table's.
  have hcase : (¬ scratchRet m (S + 224) q ∧ ¬ InLive C.σ q ∧ GotApart q 1) ∨
      ∃ lb ∈ C.σ.live, InRange lb.1 lb.2 q ∧ lb ∉ C.sfBlks ++ C.Bp := by
    rcases hq with hq | hq
    · obtain ⟨-, -, h3, h4, h5⟩ := h.fixed q (.inr ⟨h2, i, hi, hq⟩)
      exact .inl ⟨h4, h3, h5⟩
    · have hpos : 0 < (C.lines i).2 := by
        by_contra h0
        simp only [lineBlock, lineBytes] at hq
        unfold InRange at hq
        omega
      exact .inr ⟨_, (h.scr0 h2 i hi).2.1 hpos, hq, h.linesB h2 i hi⟩
  have hnp : ¬ C.PoolX m.dmem q := fun hp ↦ (entry_late h2 (h.entry h2 .xor) hp).2.2.2.2.1 i hi hq
  have hnscr : ¬ scratchRet m (S + 224) q := by
    rcases hcase with ⟨h1, -⟩ | ⟨lb, hl, hin, -⟩
    · exact h1
    · exact fun hs ↦ h.stackLive q hs ⟨lb, hl, hin⟩
  refine ⟨fun hl ↦ hnscr (h.low_scr hl), fun hu ↦ hnscr (h.upper_scr hu), fun t _ hk ↦ ?_,
    hnp,
    fun hit ↦ hnf (CallG.fixed_of (.inr (.inr (.inl hit)))), ?_⟩
  · rcases hk with hf | ⟨b, hb, hin⟩ | hp
    · exact hnf hf
    · have hbl := h.blk_live (CallG.mem_B hb)
      rcases hcase with ⟨-, h2', -⟩ | ⟨lb, hl, hlin, hlb⟩
      · exact h2' ⟨b, hbl, hin⟩
      · exact inRange_live_apart h.la hl hbl (fun e ↦ hlb (e ▸ CallG.mem_B hb)) hlin hin
    · exact hnp hp.2.toX
  · rcases hcase with ⟨-, -, h3⟩ | ⟨lb, hl, hlin, -⟩
    · exact h3
    · intro l hlm j hj hin
      have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
      exact h.pre.2.2.2.2.1.2.1 lb hl l hlm j hj (e ▸ hlin)

end AppendCallPre

/-- **`RowSet::append`'s precondition from its caller's**: `AppendCallPre` gives `AppendPre` for the
canonical ghosts. -/
theorem append_call_pre {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
    (h : AppendCallPre rt S Sw Sd C m) : AppendPre rt S Sw Sd (C.ghost m.dmem) m := by
  have hla := h.la
  -- What a table keeps, and its blocks.
  have hKd : ∀ {tb q}, (C.ghost m.dmem).Kd tb q → ¬ scratchRet m (S + 224) q ∧ ¬ C.σ.own q ∧ (m.dmem.get? q).isSome :=
    fun ⟨_, _, hk⟩ ↦ h.k_ok hk
  have hBd : ∀ {tb b}, b ∈ (C.ghost m.dmem).Bd tb → b ∈ C.σ.live ∧ 0 < b.2 := fun {_ b} hb ↦ by
    obtain ⟨t, -, hbt⟩ := AGhost.of_mem_Bd hb
    exact h.live b (CallG.mem_B hbt)
  have hKdB : ∀ {tb t : Tbl} {b q}, tb.idx ≤ t.idx → b ∈ C.B t → InRange b.1 b.2 q → (C.ghost m.dmem).Kd tb q :=
    fun hle hb hq ↦ ⟨_, hle, .inr (.inl ⟨_, hb, hq⟩)⟩
  -- The fixed bytes the resize keeps.
  have hKrd : ∀ {tb : Tbl} {q},
      ((∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
        InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q) →
      (C.ghost m.dmem).Krd tb q := fun hx ↦ CallG.krd_of (CallG.fixed_of hx) (h.noHdr hx)
  have hit : InRange C.it 1 C.it := by simp [InRange]
  have hvt : ∀ (tb : Tbl) {i}, i < 8 → InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8
      (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun _ _ hi ↦ inRange_self_add hi
  have hlen : ∀ (tb : Tbl) {i}, i < 8 → C.Hdr tb (C.sf + BitVec.ofNat 64 (tb.H + 24) + BitVec.ofNat 64 i) :=
    fun tb i hi ↦ by
      unfold CallG.Hdr
      rw [add_ofNat_add_ofNat, Nat.add_assoc, ← add_ofNat_add_ofNat]
      exact inRange_self_add (by omega)
  have hdr24 : ∀ (tb : Tbl) {q}, InRange (C.sf + BitVec.ofNat 64 tb.H) 24 q → C.Hdr tb q :=
    fun _ _ hq ↦ inRange_mono hq (by omega)
  have hfit := h.frameFit
  exact
    { pro :=
        { rsp := h.rsp
          rdi := h.rdi
          rsi := h.rsi
          rdx := h.rdx
          df := h.df
          len := h.len .xor
          P64 := h.P64
          frameNw := by
            have := h.frameHi
            show (C.F - 8#64).toNat + 232 ≤ 2 ^ 64
            rw [h.eF]; omega
          frameLo := h.frameLo
          lenNw := by
            obtain ⟨e, hb⟩ := h.sf_toNat .xor (o := 24) (by omega)
            show (C.sf + BitVec.ofNat 64 (Tbl.xor.H + 24)).toNat + 8 ≤ _
            rw [e]; omega
          apart := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
            (h.fixed _ (.inl (.inl ⟨.xor, .inl (hlen .xor hi)⟩))).2.2.2.1 (h.frame_scr hin)
          pre := h.pre
          stackLive := h.stackLive
          keep := fun q hq ↦ ⟨fun hin ↦ (hKd hq).1 (h.frame_scr hin), (hKd hq).2.1⟩
          zLive := fun q ⟨_, _, hz⟩ ↦ h.fixed_noLive hz
          bLive := fun b hb ↦ (hBd hb).1 }
      thyp := fun tb ↦
        { frame := hfit
          got := fun l hl i hi hin ↦ h.got l hl i hi (by
            have hin' : InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 176) _ := hin
            unfold InRange at hin' ⊢; omega)
          parts := h.parts tb
          fit := h.fit tb
          keepParts := fun q hq ↦ by
            obtain ⟨b, hb, hin⟩ := h.parts_blk tb hq
            exact hKdB (Nat.le_refl _) (CallG.bp_B hb) hin
          keepLow := fun q hq hl ↦ (hKd hq).1 (h.low_scr hl)
          keepMapped := fun q hq ↦ (hKd hq).2.2
          zKeep := fun q ⟨t, ht, hz⟩ ↦ ⟨t, ht, .inl hz⟩
          bKeep := fun b hb ↦ ⟨(hBd hb).2, fun i hi ↦ by
            obtain ⟨t, ht, hbt⟩ := AGhost.of_mem_Bd hb
            exact hKdB ht hbt (inRange_self_add hi)⟩ }
      rtab := fun tb ↦
        { vec := h.vec tb
          len := h.clen tb
          c0cap := h.c0cap tb
          cap63 := h.cap63 tb
          ptrs := h.ptrs tb
          chunkNe := h.chunkNe tb
          chunkInj := h.chunkInj tb
          c0le := h.c0le tb
          gotHdr := fun l hl i hi hin ↦ by
            have hg := (h.fixed _ (.inl (.inl ⟨tb, .inl (hdr24 tb hin)⟩))).2.2.2.2
            exact hg l hl i hi (by simp [InRange])
          hdrNw := by
            obtain ⟨e, hb⟩ := h.sf_toNat tb (o := 0) (by omega)
            show (C.sf + BitVec.ofNat 64 tb.H).toNat + 24 ≤ 2 ^ 64
            rw [Nat.add_zero] at e
            rw [e]; omega
          keepHdr := fun q ⟨t, ht, _, hn⟩ hq ↦ hn tb ht (hdr24 tb hq)
          zHdr := fun q hq ↦ ⟨tb, Nat.le_refl _, .inl ⟨tb, .inl (hdr24 tb hq)⟩⟩
          zKr := fun q ⟨t, ht, hf, _⟩ ↦ ⟨t, ht, hf⟩
          bBuf := fun b hb ↦ AGhost.mem_Bd (Nat.le_refl _) (List.mem_append_left _ (CallG.buf_sfBlk hb))
          bChunks := fun c hc ↦ AGhost.mem_Bd (Nat.le_refl _)
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))) }
      job := fun tb ↦
        have hother : ∀ b ∈ C.Bp, OtherBlk tb (C.hc0 tb) (C.c0 tb) (C.cp0 tb) b := fun b hb ↦
          ⟨fun hb' ↦ h.bpOther b hb (CallG.mem_sfBlks (CallG.buf_sfBlk hb')), fun c hc e ↦
            h.bpOther b hb (CallG.mem_sfBlks (tb := tb) (by
              rw [e]; exact List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))⟩
        have hbd : ∀ {b}, b ∈ C.Bp → b ∈ (C.ghost m.dmem).Bd tb := fun hb ↦ AGhost.mem_Bd (Nat.le_refl _) (CallG.bp_B hb)
        { srcW := h.srcW tb
          rows := h.rows tb
          vecB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.vecB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩
          srcB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.srcB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩
          offsB := fun p hp c hc ↦ by
            obtain ⟨b, hb, hin⟩ := h.offsB tb p hp c hc
            exact ⟨b, hbd hb, hin, hother b hb⟩ }
      pub := fun tb ↦
        { align := h.align
          sw := h.sw
          sd := h.sd
          tlt := h.tlt
          pub := h.pub
          pubK := fun q hq ↦ by
            rcases hq with hq | hq | hq
            · exact hKrd (.inr (.inl hq))
            · exact hKrd (.inr (.inr (.inl hq)))
            · exact hKrd (.inr (.inr (.inr (.inl hq))))
          vt := h.vt tb
          vtNw := h.vtNw tb
          vtK := fun i hi ↦ hKrd (.inl ⟨tb, hvt tb hi⟩)
          vtIt := h.vtIt tb
          pool := fun h2 ↦ ⟨C.p, C.wp, h.pool h2, fun _ hq ↦ ⟨h2, hq⟩, fun i hi hq ↦
            h.poolVt h2 tb i hi (.inl hq)⟩ }
      xtls :=
        { mapped := fun i hi ↦ (h.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inr (.inr
            (inRange_self_add hi)))))))).1
          noWrap := h.xtlsNw
          off := h.xtlsOff
          keep := fun i hi ↦ hKrd (.inr (.inr (.inr (.inr (inRange_self_add hi))))) }
      pp := fun _ ↦ rfl
      P := fun _ ↦ rfl
      entry := h.entry
      tb0 := h.tb0
      rsWr := fun tb q hw ↦ by
        rcases hw with hw | ⟨b, hb, hin⟩ | ⟨c, hc, hin⟩
        · exact ⟨_, List.mem_cons_self, h.hdr_192 hw⟩
        · exact ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (tb := tb)
            (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))), hin⟩
      rsBuf := fun tb b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
      poolK := fun h2 tb _ hq ↦ ⟨tb, Nat.le_refl _, .inr (.inr ⟨h2, hq⟩)⟩
      poolVt := h.poolVt
      poolLive := fun h2 q hq ↦ by
        obtain ⟨b, hb, hin, hn⟩ := h.poolBlk h2 hq
        refine ⟨b, hb, hin, ⟨by unfold InRange at hin; omega,
          fun tb hbt ↦ hn (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hbt))),
          fun _ i hi e ↦ ?_⟩, fun tb hbt ↦ hn (CallG.mem_B hbt)⟩
        -- A worker's line holds no byte of the pool's memory.
        exact (entry_late h2 (h.entry h2 .xor) hq.toX).2.2.2.2.1 i hi (.inr (e ▸ hin))
      fpParts := fun _ _ hq ↦ .inl hq
      fpHdr := fun _ _ hq ↦ .inr (.inl hq)
      fpPtrs := fun _ c hc i hi ↦ .inr (.inr (.inl ⟨c, hc, i, hi, rfl⟩))
      fpSrc := fun _ _ hq ↦ .inr (.inr (.inr (.inl hq)))
      fpPub := fun _ _ hq ↦ hq.elim (fun h ↦ .inr (.inr (.inr (.inr (.inl h)))))
        fun h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))
      fpVt := fun tb _ hi ↦ .inr (.inr (.inr (.inr (.inr (.inr (hvt tb hi))))))
      len := h.len
      lenNw := fun tb ↦ by
        obtain ⟨e, hb⟩ := h.sf_toNat tb (o := 24) (by omega)
        show (C.sf + BitVec.ofNat 64 (tb.H + 24)).toNat + 8 ≤ 2 ^ 64
        rw [e]; omega
      fpK := fun tb q hq ↦ by
        rcases h.fp_live hq with ⟨b, hb, hin, -⟩ | hf
        · exact .inr (.inl ⟨b, hb, hin⟩)
        · exact .inl hf
      fpKr := fun tb t q hlt hq ↦ by
        rcases h.fp_cases hq with ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hh | ⟨hf, hn⟩
        · exact .inr ⟨b, AGhost.mem_Bd (Nat.le_refl _) (CallG.bp_B hb), hin⟩
        · exact .inr ⟨b, AGhost.mem_Bd (Nat.le_of_lt hlt) (List.mem_append_left _ (CallG.buf_sfBlk hb)), hin⟩
        · refine .inl ⟨tb, Nat.le_refl _, .inl ⟨t, .inl hh⟩, fun t' hle ht' ↦ ?_⟩
          have := h.hdr_eq ht' hh
          subst this
          omega
        · exact .inl (CallG.krd_of hf hn)
      fpWr := fun tb t q hlt hq hw ↦ by
        have hne : tb ≠ t := fun e ↦ by subst e; omega
        -- The bytes table `tb`'s run writes: its `RowSet` words or its blocks'.
        have hw' : C.Hdr tb q ∨ ∃ b ∈ C.sfBlk tb, InRange b.1 b.2 q := by
          rcases hw with hw | ⟨b, hb, hin⟩ | ⟨c, hc, hin⟩
          · exact .inl hw
          · exact .inr ⟨b, CallG.buf_sfBlk hb, hin⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), hin⟩
        rcases h.fp_live hq with ⟨b', hb', hin', hbo⟩ | hf
        · have hl' := h.blk_live (CallG.mem_B hb')
          rcases hw' with hh | ⟨b, hb, hin⟩
          · exact h.fixed_noLive (.inl ⟨tb, .inl hh⟩) ⟨b', hl', hin'⟩
          · have hl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
            refine inRange_live_apart h.la hl hl' (fun e ↦ ?_) hin hin'
            subst e
            rcases hbo with hbo | hbo
            · exact h.bpOther b hbo (CallG.mem_sfBlks hb)
            · exact h.sfApart tb t hne b hb hbo
        · rcases hw' with hh | ⟨b, hb, hin⟩
          · rcases h.fp_cases hq with ⟨b', hb', hin'⟩ | ⟨b', hb', hin'⟩ | hh' | ⟨-, hn⟩
            · exact h.fixed_noLive hf ⟨b', h.blk_live (List.mem_append_right _ hb'), hin'⟩
            · exact h.fixed_noLive hf
                ⟨b', h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))), hin'⟩
            · exact hne (h.hdr_eq hh hh')
            · exact hn tb hh
          · exact h.fixed_noLive hf ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb)), hin⟩
      fpIt := fun tb q hq hin ↦ by
        have e : q = C.it := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        have hF : C.Fixed m.dmem q := by rw [e]; exact CallG.fixed_of (.inr (.inr (.inl hit)))
        rcases hq with hq | hq | ⟨c, hc, i, hi, hq⟩ | hq | hq | hq | hq
        · obtain ⟨b, hb, hin'⟩ := h.parts_blk tb hq
          exact h.fixed_noLive hF ⟨b, h.blk_live (List.mem_append_right _ hb), hin'⟩
        · exact (h.hdrApart tb q hq).2.2.1 hin
        · obtain ⟨b, hb, hin'⟩ := h.ptr_blk tb hc hi
          rw [← hq] at hin'
          exact h.fixed_noLive hF
            ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin'⟩
        · obtain ⟨b, hb, hin'⟩ := h.src_blk tb hq
          exact h.fixed_noLive hF ⟨b, h.blk_live (List.mem_append_right _ hb), hin'⟩
        · rw [e] at hq; exact h.pub.itStatics hq
        · rw [e] at hq; exact h.pub.itCell hq
        · have := h.vtIt tb ((q - (tb.vt + BitVec.ofNat 64 vtableCall)).toNat) hq
          rw [← addr_of_sub] at this
          exact this hin
      fpPool := fun h2 tb q hq hp ↦ by
        rcases hq with hq | hq | ⟨c, hc, i, hi, rfl⟩ | hq | hq | hq | hq
        · obtain ⟨b, hb, hin'⟩ := h.parts_blk tb hq
          exact h.pool_apart h2 hp (List.mem_append_right _ hb) hin'
        · exact (entry_late h2 (h.entry h2 .xor) hp).2.2.2.2.2 ⟨_, List.mem_cons_self, h.hdr_192 hq⟩
        · obtain ⟨b, hb, hin'⟩ := h.ptr_blk tb hc hi
          exact h.pool_apart h2 hp (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))) hin'
        · obtain ⟨b, hb, hin'⟩ := h.src_blk tb hq
          exact h.pool_apart h2 hp (List.mem_append_right _ hb) hin'
        · obtain ⟨a, b⟩ := entry_pub h2 (h.entry h2 .xor) hp
          rcases hq with hq | hq | hq
          · exact a (.inl hq)
          · exact a (.inr (.inl hq))
          · exact b hq
        · exact (entry_pub h2 (h.entry h2 .xor) hp).1 (.inr (.inr hq))
        · have := h.poolVt h2 tb ((q - (tb.vt + BitVec.ofNat 64 vtableCall)).toNat) hq
          rw [← addr_of_sub] at this
          exact this hp
      rows := h.rowsLt
      gotFP := h.fpGot
      zRows := fun tb q hq ↦ .inl ⟨tb, .inl hq⟩
      sfNw := fun tb ↦ by
        show C.sf.toNat + tb.H + 32 ≤ 2 ^ 64
        have := h.sfNw
        have := tb.idx_le
        unfold NoWrap at *
        rw [Tbl.H_eq]; omega
      kBuf := fun tb t q hlt hk ⟨b, hb, hin⟩ ↦ by
        have hne : tb ≠ t := fun e ↦ by subst e; omega
        have hbs : b ∈ C.sfBlk tb := CallG.buf_sfBlk hb
        have hl := h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hbs))
        rcases hk with hf | ⟨b', hb', hin'⟩ | ⟨h2, hp⟩
        · exact h.fixed_noLive hf ⟨b, hl, hin⟩
        · refine inRange_live_apart h.la hl (h.blk_live (CallG.mem_B hb')) (fun e ↦ ?_) hin hin'
          subst e
          rcases List.mem_append.mp hb' with h' | h'
          · exact h.sfApart tb t hne b hbs h'
          · exact h.bpOther b h' (CallG.mem_sfBlks hbs)
        · exact h.pool_apart h2 hp.toX (List.mem_append_left _ (CallG.mem_sfBlks hbs)) hin
      wrApart := fun tb t q hne hw hw' ↦ by
        -- A table's bytes: its `RowSet` words, or its blocks'.
        have hc : ∀ {t : Tbl}, ((C.ghost m.dmem).g t).Wr t C.sf q →
            C.Hdr t q ∨ ∃ b ∈ C.sfBlk t, InRange b.1 b.2 q := by
          rintro t (h' | ⟨b, hb, hin⟩ | ⟨c, hc, hin⟩)
          · exact .inl h'
          · exact .inr ⟨b, CallG.buf_sfBlk hb, hin⟩
          · exact .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), hin⟩
        have hl : ∀ {t : Tbl} {b}, b ∈ C.sfBlk t → b ∈ C.σ.live := fun hb ↦
          h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))
        have hn : ∀ {t t' : Tbl}, C.Hdr t q → ¬ ∃ b ∈ C.sfBlk t', InRange b.1 b.2 q := fun hh ⟨b, hb, hin⟩ ↦
          h.fixed_noLive (.inl ⟨_, .inl hh⟩) ⟨b, hl hb, hin⟩
        rcases hc hw with h1 | h1 <;> rcases hc hw' with h2 | h2
        · exact hne (h.hdr_eq h1 h2)
        · exact hn h1 h2
        · exact hn h2 h1
        · obtain ⟨b, hb, hin⟩ := h1
          obtain ⟨b', hb', hin'⟩ := h2
          exact inRange_live_apart h.la (hl hb) (hl hb')
            (fun e ↦ h.sfApart tb t hne b hb (e ▸ hb')) hin hin'
      scratch := fun h2 _ hi _ hq ↦ h.lineOff h2 hi hq }

end

end

#guard_axioms append_call_pre

end ProverX64V3Clmul.Trace.Append
