module

public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd
public import ProverX64V3Clmul.Trace.Append.Body.XFix
public import ProverX64V3Clmul.Trace.Append.Body.Resized

/-!
# What `RowSet::append` leaves: the finished tables and the bytes it does not touch (x86-64)

`OutAt n`: at a point of the run where the first `n` tables are done, against the entry `m`:

- the entry's saved registers and return address (`SavedAt`);
- the frame clause: each byte that the call does not touch (`Idle`) is as at the entry, not the runtime's and in no live block; each
  live block that the call does not own (`Foreign`) is live, with its bytes;
- each finished table (`TabFin`): what it holds (`TabOut`), its `RowSet` words in no live block, its buffer and chunks live, none of
  them a block of a later table, a `Foreign` one or a worker's lines; two finished tables share no block.

`TabOut` says the rows as `AppendBytes` does: row `i` from `start` on is `CallG.bytes tb i`, every other byte of a chunk that the
`RowSet` had is the entry's. `tabOut_of` builds it from the resize (`AState`), the rows' run (`doneTo`) and the lengths that the
dispatch's end stores, for every `start` and every count of new rows: with no new row, the old rows are all the entry's
(`TabOut.same`); from an empty table every chunk is new (`TabOut.fresh`); from a `start` inside a chunk that chunk keeps its place
and its capacity, and its length grows (`TabOut.mid`).

`OutAt.next` passes a table: from `OutAt` at the table's loop's start and what its dispatch and frees keep there.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The rows of table `tb` after the append: the `RowSet`'s and the parts'. -/
abbrev rowsE (C : CallG) (tb : Tbl) : Nat := C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0

/-- The blocks of table `tb` after the append: its chunks' buffer and its chunks. -/
def outBlk (tb : Tbl) (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  hc.block 24 ++ (List.range (chunksOf (rowsE C tb))).map fun c ↦ (cp c, tb.cb)

/-- The bytes of table `tb` after the append: its `RowSet` words, its chunks, its chunks' buffer. -/
def OutB (tb : Tbl) (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  C.Hdr tb q ∨ (∃ c < chunksOf (rowsE C tb), InRange (cp c) tb.cb q) ∨ InRange hc.ptr (24 * hc.cap.toNat) q

/-- **What table `tb` holds after the append**, in memory `d`, against the entry `m`: its `RowSet` words say a chunks' `Vec`
`hc` of `chunksOf E` chunks, and `E` rows (`rowsE`); chunk `c` is at `cp c`, an old one where it was. A chunk from `start / 2 ^
14` on has the length of its rows; an old chunk's capacity and pointer, and its length below `start / 2 ^ 14`, are the entry's;
a new chunk's capacity is `2 ^ 14`. Row `i` from `start` on is the row that the dispatch writes, and each other byte of an old
chunk is the entry's. The chunks and the buffer do not wrap around, and no two chunks share a byte. The buffer is the entry's, or
not at `0` and 8-byte aligned, as each new chunk is. -/
structure TabOut [Kraken.Labels] (tb : Tbl) (C : CallG) (m : MachineData) (hc : VecHdr) (cp : Nat → BitVec 64) (d : DataMem) :
    Prop where
  vec : RawVecAt d (C.sf + BitVec.ofNat 64 tb.H) hc
  cnt : WordAt d (C.sf + BitVec.ofNat 64 tb.H + 16#64) 8 (chunksOf (rowsE C tb))
  len : WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 (rowsE C tb)
  cap : chunksOf (rowsE C tb) ≤ hc.cap.toNat
  cap63 : 24 * hc.cap.toNat < 2 ^ 63
  c0N : C.c0 tb ≤ chunksOf (rowsE C tb)
  wrap : ∀ c < chunksOf (rowsE C tb), NoWrap (cp c) tb.cb
  sep : ∀ c < chunksOf (rowsE C tb), ∀ q, InRange (cp c) tb.cb q → ∀ c' < chunksOf (rowsE C tb), c' ≠ c →
    ¬ InRange (cp c') tb.cb q
  old : ∀ c < C.c0 tb, cp c = C.cp0 tb c
  ptrs : ∀ c < chunksOf (rowsE C tb), WordAt d (centry hc.ptr c + 8#64) 8 (cp c).toNat
  lens : ∀ c, C.start tb / 16384 ≤ c → c < chunksOf (rowsE C tb) → WordAt d (centry hc.ptr c + 16#64) 8 (xLen (rowsE C tb) c)
  caps : ∀ c, C.c0 tb ≤ c → c < chunksOf (rowsE C tb) → WordAt d (centry hc.ptr c) 8 16384
  ents : ∀ c < C.c0 tb, ∀ i < 24, i < 16 ∨ c < C.start tb / 16384 →
    d.get? (centry hc.ptr c + BitVec.ofNat 64 i) = m.dmem.get? (centry (C.hc0 tb).ptr c + BitVec.ofNat 64 i)
  rows : ∀ i, C.start tb ≤ i → i < rowsE C tb → ∀ b < tb.kind.size,
    d.get? (rowAddr tb.kind cp i + BitVec.ofNat 64 b) = some (C.bytes tb i b)
  kept : ∀ c < C.c0 tb, ∀ q, InRange (cp c) tb.cb q →
    (∀ i, C.start tb ≤ i → i < rowsE C tb → ¬ rowReg tb.kind cp i q) → d.get? q = m.dmem.get? q
  bufNw : NoWrap hc.ptr (24 * hc.cap.toNat)
  bufAl : hc = C.hc0 tb ∨ (hc.ptr ≠ 0 ∧ hc.ptr.toNat % 8 = 0)
  newAl : ∀ c, C.c0 tb ≤ c → c < chunksOf (rowsE C tb) → cp c ≠ 0 ∧ (cp c).toNat % 8 = 0

/-- **No chunk of table `tb` shares a byte with its chunks' buffer** after the append. -/
def BufSep (tb : Tbl) (C : CallG) (hc : VecHdr) (cp : Nat → BitVec 64) : Prop :=
  ∀ c < chunksOf (rowsE C tb), ∀ q, InRange (cp c) tb.cb q → ¬ InRange hc.ptr (24 * hc.cap.toNat) q

/-- **`TabOut`, the chunks off their buffer** (`BufSep`). -/
structure TabOutSep [Kraken.Labels] (tb : Tbl) (C : CallG) (m : MachineData) (hc : VecHdr) (cp : Nat → BitVec 64) (d : DataMem) : Prop
    extends TabOut tb C m hc cp d where
  bufSep : BufSep tb C hc cp

section
variable [Kraken.Labels]

/-- **The entry's saved registers and return address in the frame** (`F + 168` to `F + 224`), the runtime at `σ`, memory `d`:
still those of the entry `m` (`PSaved`); their bytes data memory, not the runtime's and in no live block. -/
structure SavedAt (C : CallG) (m : MachineData) (σ : RtState) (d : DataMem) : Prop where
  saved : PSaved C.F m d
  off : ∀ q, upper C.F q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q

/-- **A byte that `RowSet::append`'s call at `m` does not touch**: data memory, not the runtime's, in no live block, off the
call's stack, no `RowSet` word and not `IN_TASK`; with two threads or more, none that the pool's threads may write at any time.
The caller's frame is made of such bytes. -/
structure Idle (S : Nat) (C : CallG) (m : MachineData) (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  notOwn : ¬ C.σ.own q
  notLive : ¬ InLive C.σ q
  notScr : ¬ scratchRet m (S + 224) q
  notHdr : ∀ tb, ¬ C.Hdr tb q
  notIt : ¬ InRange C.it 1 q
  notLate : 2 ≤ C.T → ¬ LateMem C.σ C.T C.tbs q

/-- **A live block that `RowSet::append`'s call does not own**: live at the entry, none of the `RowSet`'s; with two threads or more,
none of the workers' lines. The pool may write bytes of it. -/
structure Outside (C : CallG) (b : BitVec 64 × Nat) : Prop where
  live : b ∈ C.σ.live
  notSf : b ∉ C.sfBlks
  line : 2 ≤ C.T → ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ≠ b

/-- With two threads or more, a byte off the pool's memory and what its threads may write at any time. -/
def OffPool (C : CallG) (m : MachineData) (q : BitVec 64) : Prop :=
  2 ≤ C.T → ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q

/-- **A live block that `RowSet::append`'s call at `m` does not own**: live at the entry, none of the `RowSet`'s; with two threads or
more, off the pool's memory and what its threads may write, and none of the workers' lines. The parts' blocks are such blocks
(`bp_foreign`), and so is every other block of the caller. -/
structure Foreign (C : CallG) (m : MachineData) (b : BitVec 64 × Nat) : Prop where
  live : b ∈ C.σ.live
  notSf : b ∉ C.sfBlks
  pool : 2 ≤ C.T → ∀ q, InRange b.1 b.2 q → ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q
  line : 2 ≤ C.T → ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ≠ b

/-- **A finished table** `tb`, the runtime at `σ`, memory `d`, the first `n` tables done: what it holds (`TabOut`); its `RowSet`
words mapped, not the runtime's, in no live block; its blocks live, none of them a block that the call does not own (`Foreign`) or
one that the `RowSet` had for a table from `n` on; with two threads or more, their bytes loose at the entry (none of the pool's) and none of them the lines that a
worker's `SCRATCH` holds at `d`. -/
structure TabFin (tb : Tbl) (n : Nat) (C : CallG) (m : MachineData) (σ : RtState) (d : DataMem) (hc : VecHdr)
    (cp : Nat → BitVec 64) : Prop where
  out : TabOut tb C m hc cp d
  hdr : ∀ q, C.Hdr tb q → ¬ σ.own q ∧ ¬ InLive σ q
  live : ∀ b ∈ outBlk tb C hc cp, b ∈ σ.live
  other : ∀ b ∈ outBlk tb C hc cp, ¬ Foreign C m b ∧ ∀ t : Tbl, n ≤ t.idx → b ∉ C.sfBlk t
  loose : 2 ≤ C.T → ∀ b ∈ outBlk tb C hc cp, ∀ q, InRange b.1 b.2 q → Loose C.σ C.T C.lines C.regs m.dmem q
  lines : 2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ b ∈ outBlk tb C hc cp, ∀ i < C.T, 0 < (l i).2 →
    lineBlock (l i) ≠ b

/-- **`TabFin`, the chunks off their buffer** (`BufSep`). -/
structure TabFinSep (tb : Tbl) (n : Nat) (C : CallG) (m : MachineData) (σ : RtState) (d : DataMem) (hc : VecHdr)
    (cp : Nat → BitVec 64) : Prop extends TabFin tb n C m σ d hc cp where
  bufSep : BufSep tb C hc cp

/-- **The first `n` tables done**, the runtime at `σ`, memory `d`, against the entry `m`: the saved registers and return address
(`SavedAt`); each byte that the call does not touch as at the entry, not the runtime's, in no live block; each live block that the
call does not own live, with its bytes, and none of the workers' lines at `d`; the entry's threads; each of the `n` tables
finished (`TabFin`), no two with a block in common. -/
structure OutAt (n S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (d : DataMem) : Prop extends SavedAt C m σ d where
  idle : ∀ q, Idle S C m q → d.get? q = m.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q
  foreign : ∀ b, Foreign C m b → b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q) ∧
    (2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b)
  threads : SameThreads C.σ σ
  fin : ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64), (∀ t : Tbl, t.idx < n → TabFin t n C m σ d (hc t) (cp t)) ∧
    ∀ t t' : Tbl, t.idx < n → t'.idx < n → t ≠ t' → ∀ b ∈ outBlk t C (hc t) (cp t), b ∉ outBlk t' C (hc t') (cp t')

/-- **The first `n` tables done**, the runtime at `σ`, memory `d`, against the entry `m`: the saved registers and return address
(`SavedAt`); each byte that the call does not touch as at the entry, not the runtime's, in no live block; each live block that the
call does not own live, its bytes off the pool the same, and none of the workers' lines at `d`; the entry's threads; each of the `n` tables
finished (`TabFinSep`), no two with a block in common. -/
structure OutAtOff (n S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (d : DataMem) : Prop extends SavedAt C m σ d where
  idle : ∀ q, Idle S C m q → d.get? q = m.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q
  outside : ∀ b, Outside C b → b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → OffPool C m q → d.get? q = m.dmem.get? q) ∧
    (2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b)
  threads : SameThreads C.σ σ
  fin : ∃ (hc : Tbl → VecHdr) (cp : Tbl → Nat → BitVec 64), (∀ t : Tbl, t.idx < n → TabFinSep t n C m σ d (hc t) (cp t)) ∧
    ∀ t t' : Tbl, t.idx < n → t'.idx < n → t ≠ t' → ∀ b ∈ outBlk t C (hc t) (cp t), b ∉ outBlk t' C (hc t') (cp t')

/-- A byte that table `tb`'s dispatch and frees do not write, if it is in no live block and not the runtime's: off the frame's
words and the stack below them, off the table's `RowSet` words and `IN_TASK`, and off what the pool and its threads may write.
-/
def OffT (S : Nat) (C : CallG) (m : MachineData) (tb : Tbl) (q : BitVec 64) : Prop :=
  ¬ low C.F S q ∧ ¬ C.Hdr tb q ∧ ¬ InRange C.it 1 q ∧
    (2 ≤ C.T → ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q)

end

end

public section

/-! ## The blocks and the bytes -/

theorem Foreign.toOutside [Kraken.Labels] {C : CallG} {m : MachineData} {b : BitVec 64 × Nat} (h : Foreign C m b) : Outside C b :=
  ⟨h.live, h.notSf, h.line⟩

theorem Foreign.off [Kraken.Labels] {C : CallG} {m : MachineData} {b : BitVec 64 × Nat} (h : Foreign C m b) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    OffPool C m q := fun hT ↦ h.pool hT q hq

theorem OutAtOff.foreign [Kraken.Labels] {n S : Nat} {C : CallG} {m : MachineData} {σ : RtState} {d : DataMem} (o : OutAtOff n S C m σ d)
    (b : BitVec 64 × Nat) (fb : Foreign C m b) : b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q) ∧
      (2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b) :=
  have k := o.outside b fb.toOutside
  ⟨k.1, fun q hq ↦ k.2.1 q hq (fb.off hq), k.2.2⟩

/-- **`OutAt` from `OutAtOff`**: a `Foreign` block is an `Outside` one with each byte `OffPool`. -/
theorem OutAtOff.toOutAt [Kraken.Labels] {n S : Nat} {C : CallG} {m : MachineData} {σ : RtState} {d : DataMem} (o : OutAtOff n S C m σ d) :
    OutAt n S C m σ d :=
  { o.toSavedAt with
    idle := o.idle
    foreign := o.foreign
    threads := o.threads
    fin := have ⟨hc, cp, f, g⟩ := o.fin; ⟨hc, cp, fun t ht ↦ (f t ht).toTabFin, g⟩ }

theorem mem_outBlk {tb : Tbl} {C : CallG} {hc : VecHdr} {cp : Nat → BitVec 64} {b : BitVec 64 × Nat} :
    b ∈ outBlk tb C hc cp ↔ b ∈ hc.block 24 ∨ ∃ c < chunksOf (rowsE C tb), (cp c, tb.cb) = b := by
  simp only [outBlk, List.mem_append, List.mem_map, List.mem_range]

/-- A byte of the table's blocks is one of its bytes. -/
theorem outB_of_blk {tb : Tbl} {C : CallG} {hc : VecHdr} {cp : Nat → BitVec 64} {b : BitVec 64 × Nat}
    (hb : b ∈ outBlk tb C hc cp) {q : BitVec 64} (hq : InRange b.1 b.2 q) : OutB tb C hc cp q := by
  rcases mem_outBlk.mp hb with h | ⟨c, hc', rfl⟩
  · unfold VecHdr.block at h
    split at h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton] at h
      subst h
      exact .inr (.inr hq)
  · exact .inr (.inl ⟨c, hc', hq⟩)

/-- One of the table's bytes is a `RowSet` word's or one of its blocks'. -/
theorem OutB.blk {tb : Tbl} {C : CallG} {hc : VecHdr} {cp : Nat → BitVec 64} {q : BitVec 64} (hq : OutB tb C hc cp q) :
    C.Hdr tb q ∨ ∃ b ∈ outBlk tb C hc cp, InRange b.1 b.2 q := by
  rcases hq with hq | ⟨c, hc', hq⟩ | hq
  · exact .inl hq
  · exact .inr ⟨_, mem_outBlk.mpr (.inr ⟨c, hc', rfl⟩), hq⟩
  · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    exact .inr ⟨(hc.ptr, 24 * hc.cap.toNat), mem_outBlk.mpr (.inl (by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])), hq⟩

/-- A byte of a chunk's `Vec` is the buffer's. -/
theorem entry_buf {hc : VecHdr} {c i : Nat} (hcap : c < hc.cap.toNat) (h63 : 24 * hc.cap.toNat < 2 ^ 63) (hi : i < 24) :
    InRange hc.ptr (24 * hc.cap.toNat) (centry hc.ptr c + BitVec.ofNat 64 i) := by
  unfold centry
  rw [add_ofNat_add_ofNat]
  exact inRange_off0 (by omega) (by omega)

/-- A chunk's length word is in no other word of the entries. -/
theorem entry_len {p : BitVec 64} {c c' i N : Nat} (hc : c < N) (hc' : c' < N) (h63 : 24 * N < 2 ^ 63) (hi : i < 24)
    (hq : InRange (centry p c' + 16#64) 8 (centry p c + BitVec.ofNat 64 i)) : c' = c ∧ 16 ≤ i := by
  have e : ∀ a b : BitVec 64, p + a - (p + b) = a - b := fun a b ↦ by bv_omega
  unfold InRange centry at hq
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat, e] at hq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hq
  rw [Nat.mod_eq_of_lt (show 24 * c' + 16 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 24 * c + i < 2 ^ 64 by omega)] at hq
  by_cases hlt : 24 * c + i < 24 * c' + 16
  · rw [Nat.mod_eq_of_lt (by omega)] at hq
    omega
  · rw [show 2 ^ 64 - (24 * c' + 16) + (24 * c + i) = (24 * c + i - (24 * c' + 16)) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hq
    omega

/-- The rows of table `tb` below `N` rows are in its chunks. -/
theorem row_chunk {tb : Tbl} {cp : Nat → BitVec 64} {i E : Nat} {q : BitVec 64} (hi : i < E)
    (hw : NoWrap (cp (i / 16384)) tb.cb) (hq : rowReg tb.kind cp i q) :
    i / 16384 < chunksOf E ∧ InRange (cp (i / 16384)) tb.cb q := by
  have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
  rw [ecb] at hw ⊢
  exact ⟨by unfold chunksOf; omega, inBlock_inRange (row_inBlock tb.kind cp i hw) hw hq⟩

/-- **The rows are apart**: chunks that share no byte, and one chunk's rows by their offsets. -/
theorem rows_apart {tb : Tbl} {cp : Nat → BitVec 64} {E : Nat}
    (hw : ∀ c < chunksOf E, NoWrap (cp c) tb.cb)
    (hsep : ∀ c < chunksOf E, ∀ q, InRange (cp c) tb.cb q → ∀ c' < chunksOf E, c' ≠ c → ¬ InRange (cp c') tb.cb q) :
    ∀ i i', i < E → i' < E → i ≠ i' → ∀ q, rowReg tb.kind cp i q → ¬ rowReg tb.kind cp i' q := by
  have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
  have hcN : ∀ {i}, i < E → i / 16384 < chunksOf E := fun {i} hi ↦ by unfold chunksOf; omega
  have rowNat : ∀ {i} {q : BitVec 64}, i < E → rowReg tb.kind cp i q →
      (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) + tb.kind.size := by
    intro i q hi hq
    have hw' := hw _ (hcN hi)
    rw [ecb] at hw'
    unfold NoWrap at hw'
    have h1 : tb.kind.size * (i % 16384) + tb.kind.size ≤ tb.kind.size * 16384 := by
      have := Nat.mul_le_mul_left tb.kind.size (show i % 16384 + 1 ≤ 16384 by omega)
      rwa [Nat.mul_succ] at this
    have e : (rowAddr tb.kind cp i).toNat = (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) := by
      simp only [rowAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hs : 0 < tb.kind.size := by cases tb.kind <;> decide
      rw [Nat.mod_eq_of_lt (by omega : tb.kind.size * (i % 16384) < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have hq' : InRange (rowAddr tb.kind cp i) tb.kind.size q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
    exact hq'
  intro i i' hi hi' hne q hq hq'
  by_cases hcc : i / 16384 = i' / 16384
  · obtain ⟨a1, a2⟩ := rowNat hi hq
    obtain ⟨b1, b2⟩ := rowNat hi' hq'
    rw [← hcc] at b1 b2
    rcases Nat.lt_trichotomy (i % 16384) (i' % 16384) with hlt | he | hlt
    · have := Nat.mul_le_mul_left tb.kind.size (show i % 16384 + 1 ≤ i' % 16384 from hlt)
      rw [Nat.mul_succ] at this
      omega
    · exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, he])
    · have := Nat.mul_le_mul_left tb.kind.size (show i' % 16384 + 1 ≤ i % 16384 from hlt)
      rw [Nat.mul_succ] at this
      omega
  · exact hsep _ (hcN hi) q (row_chunk hi (hw _ (hcN hi)) hq).2 _ (hcN hi') (Ne.symm hcc) (row_chunk hi' (hw _ (hcN hi')) hq').2

/-! ## What a table holds -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {hc : VecHdr}
  {cp : Nat → BitVec 64} {d d' : DataMem}

omit [Kraken.Labels] in
/-- A byte of one of the table's `RowSet` words. -/
theorem hdr_byte {o i : Nat} (h : o + i < 32) : C.Hdr tb (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold CallG.Hdr
  rw [add_ofNat_add_ofNat]
  exact inRange_off0 h (by decide)

/-- The table's `RowSet` words are mapped. -/
theorem TabOut.hdrM (h : TabOut tb C m hc cp d) {q : BitVec 64} (hq : C.Hdr tb q) : (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < 32 ∧ q = C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i := ⟨_, hq, (addr_of_sub' _ q).symm⟩
  have key : ∀ {o v : Nat}, WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 v → o ≤ i → i < o + 8 →
      (d.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i)).isSome := fun {o v} hw h1 h2 ↦ by
    have := hw.1 (i - o) (by omega)
    rwa [add_ofNat_add_ofNat, show o + (i - o) = i by omega] at this
  by_cases h1 : i < 8
  · exact key (o := 0) (by simpa only [add_ofNat_zero] using h.vec.1) (by omega) h1
  by_cases h2 : i < 16
  · exact key (o := 8) h.vec.2 (by omega) h2
  by_cases h3 : i < 24
  · exact key (o := 16) h.cnt (by omega) h3
  · exact key h.len (by omega) (by omega)

/-- **`TabOut` reads the table's bytes only.** -/
theorem TabOut.of_agree (h : TabOut tb C m hc cp d) (he : ∀ q, OutB tb C hc cp q → d'.get? q = d.get? q) :
    TabOut tb C m hc cp d' := by
  have hH : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 v →
      WordAt d' (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ he _ (.inl (hdr_byte (by omega)))
  have hB : ∀ {c i : Nat}, c < chunksOf (rowsE C tb) → i < 24 →
      d'.get? (centry hc.ptr c + BitVec.ofNat 64 i) = d.get? (centry hc.ptr c + BitVec.ofNat 64 i) := fun hc' hi ↦
    he _ (.inr (.inr (entry_buf (Nat.lt_of_lt_of_le hc' h.cap) h.cap63 hi)))
  have hW : ∀ {c o v : Nat}, c < chunksOf (rowsE C tb) → o + 8 ≤ 24 → WordAt d (centry hc.ptr c + BitVec.ofNat 64 o) 8 v →
      WordAt d' (centry hc.ptr c + BitVec.ofNat 64 o) 8 v := fun hc' ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact hB hc' (by omega)
  refine { h with
    vec := ⟨by simpa only [add_ofNat_zero] using hH (o := 0) (by decide) (by simpa only [add_ofNat_zero] using h.vec.1),
      hH (o := 8) (by decide) h.vec.2⟩
    cnt := hH (o := 16) (by decide) h.cnt
    len := hH (by decide) h.len
    ptrs := fun c hc' ↦ hW (o := 8) hc' (by decide) (h.ptrs c hc')
    lens := fun c h0 hc' ↦ hW (o := 16) hc' (by decide) (h.lens c h0 hc')
    caps := fun c h0 hc' ↦ by
      simpa only [add_ofNat_zero] using hW (o := 0) hc' (by decide) (by simpa only [add_ofNat_zero] using h.caps c h0 hc')
    ents := fun c hc' i hi hor ↦ ?_
    rows := fun i h0 hi b hb ↦ ?_
    kept := fun c hc' q hq hr ↦ ?_ }
  · exact (hB (Nat.lt_of_lt_of_le hc' h.c0N) hi).trans (h.ents c hc' i hi hor)
  · have hcN : i / 16384 < chunksOf (rowsE C tb) := by unfold chunksOf; omega
    have hq : rowReg tb.kind cp i (rowAddr tb.kind cp i + BitVec.ofNat 64 b) :=
      inRange_off0 hb (by cases tb.kind <;> decide)
    exact (he _ (.inr (.inl ⟨_, hcN, (row_chunk hi (h.wrap _ hcN) hq).2⟩))).trans (h.rows i h0 hi b hb)
  · exact (he _ (.inr (.inl ⟨c, Nat.lt_of_lt_of_le hc' h.c0N, hq⟩))).trans (h.kept c hc' q hq hr)


/-- **What a table holds after its dispatch and frees** (`TabOut`), for every `start` and every count of new rows. From the
resize's state `a` (its context `X` table `tb`'s: `e1` to `e6`) at `dJ`, whose start's memory has the old buffer and chunks as
at the entry; the memory `dM` before the rows, which has the table's bytes as `dJ`; `d1` after them (`doneTo` of all the tasks);
`dE` after the lengths that the dispatch's end stores; `d` with the table's bytes as `dE`. The table's `RowSet` words are in no
live block, and `IN_TASK` is none of its bytes. -/
theorem tabOut_of {K : BitVec 64 → Prop} {X : RCtx} {σ : RtState} {hv : VecHdr} {dp : BitVec 64} {dJ dM d1 dE : DataMem}
    (h : AppendCallPre rt S Sw Sd C m) (e1 : X.hb = C.sf + BitVec.ofNat 64 tb.H) (e2 : X.cb = tb.cb) (e3 : X.E = rowsE C tb)
    (e4 : X.c0 = C.c0 tb) (e5 : X.cp0 = C.cp0 tb) (e6 : X.hc0 = C.hc0 tb)
    (a : AState rt S m K X σ hc cp (chunksOf X.E) (chunksOf X.E) dJ)
    (hbuf : ∀ q, InRegions ((C.hc0 tb).block 24) q → X.d0.get? q = m.dmem.get? q)
    (hch : ∀ c < C.c0 tb, ∀ q, InRange (C.cp0 tb c) tb.cb q →
      InLive X.σ0 q ∧ ¬ InRegions ((C.hc0 tb).block 24) q ∧ X.d0.get? q = m.dmem.get? q)
    (hH : ∀ q, C.Hdr tb q → ¬ InLive σ q) (hit : ∀ q, OutB tb C hc cp q → ¬ InRange C.it 1 q)
    (hM : ∀ q, OutB tb C hc cp q → dM.get? q = dJ.get? q)
    (hD : ∀ q, OutB tb C hc cp q →
      d1.get? q = (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 dM).get? q)
    (hs : SameOutside d1 dE (fun q ↦ InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start tb / 16384 ≤ c ∧ c < chunksOf (rowsE C tb) ∧ InRange (centry hc.ptr c + 16#64) 8 q))
    (hl : WordAt dE (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 (rowsE C tb))
    (hls : ∀ c, C.start tb / 16384 ≤ c → c < chunksOf (rowsE C tb) →
      WordAt dE (centry hc.ptr c + 16#64) 8 (xLen (rowsE C tb) c))
    (hF : ∀ q, OutB tb C hc cp q → d.get? q = dE.get? q) : TabOutSep tb C m hc cp d := by
  obtain ⟨F, sf, hb, cb, tls, E, c0, cp0, σ0, d0, hc0⟩ := X
  simp only at e1 e2 e3 e4 e5 e6 a hbuf hch
  subst e1 e2 e3 e4 e5 e6
  have la : LiveApart σ dJ := a.rs.rt.2.1
  have capN : chunksOf (rowsE C tb) ≤ hc.cap.toNat := a.capC
  have h63 : 24 * hc.cap.toNat < 2 ^ 63 := a.cap63
  have c0N : C.c0 tb ≤ chunksOf (rowsE C tb) := Nat.le_trans (h.c0le tb) (by
    have : C.start tb ≤ rowsE C tb := Nat.le_add_right _ _
    unfold chunksOf; omega)
  have lv : ∀ {c}, c < chunksOf (rowsE C tb) → (cp c, tb.cb) ∈ σ.live := fun {c} hc' ↦ a.chunks c hc'
  have wrap : ∀ c < chunksOf (rowsE C tb), NoWrap (cp c) tb.cb := fun c hc' ↦ (la.2.2 _ (lv hc')).2.1
  have offBuf : ∀ {c q}, c < chunksOf (rowsE C tb) → InRange (cp c) tb.cb q → ¬ InRange hc.ptr (24 * hc.cap.toNat) q :=
    fun {c q} hc' hq hin ↦ by
      have hc1 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      exact (a.sep c hc' q hq).1 ⟨(hc.ptr, 24 * hc.cap.toNat), by
        simp only [VecHdr.block, hc1, ↓reduceIte, List.mem_singleton], hin⟩
  have bufLive : ∀ {q}, InRange hc.ptr (24 * hc.cap.toNat) q → InLive σ q := fun {q} hin ↦ by
    have hc1 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
    exact ⟨_, (a.live (hc.ptr, 24 * hc.cap.toNat) (by
      simp only [VecHdr.block, hc1, ↓reduceIte, List.mem_singleton])).1, hin⟩
  -- The dispatch's rows.
  have hcs : Consecutive ((C.Q tb).tpos (C.start tb)) (C.Q tb).tlen := (C.Q tb).tpos_consecutive _
  have p0 : (C.Q tb).tpos (C.start tb) 0 = C.start tb := (C.Q tb).tpos_zero _
  have pn : (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) = rowsE C tb := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
  have hra : RowsApart tb.kind cp ((C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0)) (C.sf + BitVec.ofNat 64 tb.H) := by
    rw [pn]
    refine ⟨rows_apart wrap fun c hc' q hq ↦ (a.sep c hc' q hq).2, fun i hi j hj hq ↦ ?_⟩
    have k := row_chunk hi (wrap _ (by unfold chunksOf; omega)) hq
    refine hH _ ?_ ⟨_, lv k.1, k.2⟩
    unfold CallG.Hdr
    exact inRange_off0 (by omega) (by decide)
  have hrun : AppendBytes tb.kind cp (C.bytes tb) ((C.Q tb).tpos (C.start tb)) ((C.Q tb).idx (C.Q tb).P 0) (fun _ ↦ False) dM
      (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 dM) :=
    appendBytes_of_tasksRun hcs hra fun p _ ↦ congrArg (fun x : DataMem ↦ x.get? p)
      ((doneTo_eff (k := tb.kind) (L := tLayout tb C hv dp cp) 0 _ 0 dM).trans (regionsEff_whole _ _ 0 dM))
  -- A byte that neither the rows nor the lengths change: the resize's.
  have keep : ∀ q, OutB tb C hc cp q → (∀ i, C.start tb ≤ i → i < rowsE C tb → ¬ rowReg tb.kind cp i q) →
      ¬ InRange (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 q →
      (∀ c, C.start tb / 16384 ≤ c → c < chunksOf (rowsE C tb) → ¬ InRange (centry hc.ptr c + 16#64) 8 q) →
      d.get? q = dJ.get? q := fun q ho hr h24 hen ↦ by
    refine (hF q ho).trans ((hs q ?_).trans ((hD q ho).trans (((hrun q id).2 fun i h0 hi ↦ hr i (p0 ▸ h0) (pn ▸ hi)).trans
      (hM q ho))))
    rintro (h' | h' | ⟨c, h0, hc', h'⟩)
    · exact hit q ho h'
    · exact h24 h'
    · exact hen c h0 hc' h'
  have rowLive : ∀ {i q}, i < rowsE C tb → rowReg tb.kind cp i q → i / 16384 < chunksOf (rowsE C tb) ∧
      InRange (cp (i / 16384)) tb.cb q := fun {i q} hi hq ↦
    row_chunk hi (wrap _ (by unfold chunksOf; omega)) hq
  have lenBuf : ∀ {c q}, c < chunksOf (rowsE C tb) → InRange (centry hc.ptr c + 16#64) 8 q →
      InRange hc.ptr (24 * hc.cap.toNat) q := fun {c q} hc' hq ↦ by
    have hi : (q - (centry hc.ptr c + 16#64)).toNat < 8 := hq
    have e := entry_buf (hc := hc) (c := c) (i := 16 + (q - (centry hc.ptr c + 16#64)).toNat) (by omega) h63 (by omega)
    rw [← add_ofNat_add_ofNat] at e
    rwa [show centry hc.ptr c + BitVec.ofNat 64 16 = centry hc.ptr c + 16#64 from rfl, addr_of_sub'] at e
  -- A `RowSet` word's byte below the length.
  have hdrV : ∀ {o i : Nat}, o + i < 24 → d.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      dJ.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi ↦ by
    have hq : C.Hdr tb (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hdr_byte (by omega)
    refine keep _ (.inl hq) (fun i' _ hi' hr ↦ hH _ hq ⟨_, lv (rowLive hi' hr).1, (rowLive hi' hr).2⟩) (fun h' ↦ ?_)
      fun c _ hc' h' ↦ hH _ hq (bufLive (lenBuf hc' h'))
    unfold InRange at h'
    rw [add_ofNat_add_ofNat] at h'
    bv_omega
  -- An entry's byte but its length's from chunk `start / 2 ^ 14` on.
  have entV : ∀ {c i : Nat}, c < chunksOf (rowsE C tb) → i < 24 → i < 16 ∨ c < C.start tb / 16384 →
      d.get? (centry hc.ptr c + BitVec.ofNat 64 i) = dJ.get? (centry hc.ptr c + BitVec.ofNat 64 i) := fun {c i} hc' hi hor ↦ by
    have hq := entry_buf (hc := hc) (c := c) (Nat.lt_of_lt_of_le hc' capN) h63 hi
    refine keep _ (.inr (.inr hq)) (fun i' _ hi' hr ↦ offBuf (rowLive hi' hr).1 (rowLive hi' hr).2 hq)
      (fun h' ↦ hH _ (inRange_of_add h' (by omega) (by decide)) (bufLive hq)) fun c' h0 hc1 h' ↦ ?_
    have := entry_len (N := hc.cap.toNat) (Nat.lt_of_lt_of_le hc' capN) (Nat.lt_of_lt_of_le hc1 capN) h63 hi h'
    omega
  have entW : ∀ {c o v : Nat}, c < chunksOf (rowsE C tb) → o + 8 ≤ 16 → WordAt dJ (centry hc.ptr c + BitVec.ofNat 64 o) 8 v →
      WordAt d (centry hc.ptr c + BitVec.ofNat 64 o) 8 v := fun {c o v} hc' ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact entV hc' (by omega) (.inl (by omega))
  exact
  { vec := ⟨a.vec.1.of_agree fun i hi ↦ by simpa only [add_ofNat_zero] using hdrV (o := 0) (i := i) (by omega),
      a.vec.2.of_agree fun i hi ↦ hdrV (o := 8) (by omega)⟩
    cnt := a.len.of_agree fun i hi ↦ hdrV (o := 16) (by omega)
    len := hl.of_agree fun i hi ↦ hF _ (.inl (hdr_byte (by omega)))
    cap := capN
    cap63 := h63
    c0N := c0N
    wrap := wrap
    sep := fun c hc' q hq ↦ (a.sep c hc' q hq).2
    bufSep := fun c hc' q hq ↦ offBuf hc' hq
    old := a.old
    ptrs := fun c hc' ↦ entW (o := 8) hc' (by decide) (a.ptrs c hc')
    lens := fun c h0 hc' ↦ (hls c h0 hc').of_agree fun i hi ↦
      hF _ (.inr (.inr (lenBuf hc' (inRange_off0 hi (by decide)))))
    caps := fun c h0 hc' ↦ by
      simpa only [add_ofNat_zero] using entW (o := 0) hc' (by decide) (by simpa only [add_ofNat_zero] using (a.fresh c h0 hc').1)
    ents := fun c hc' i hi hor ↦ by
      have hN := Nat.lt_of_lt_of_le hc' c0N
      refine (entV hN hi hor).trans ((a.ents c hc' hN i hi).trans (hbuf _ ?_))
      have hin := entry_buf (hc := C.hc0 tb) (Nat.lt_of_lt_of_le hc' (h.c0cap tb)) (h.cap63 tb) hi
      have hc1 : (C.hc0 tb).cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      exact ⟨((C.hc0 tb).ptr, 24 * (C.hc0 tb).cap.toNat), by
        simp only [VecHdr.block, hc1, ↓reduceIte, List.mem_singleton], hin⟩
    rows := fun i h0 hi b hb ↦ by
      have hq : rowReg tb.kind cp i (rowAddr tb.kind cp i + BitVec.ofNat 64 b) :=
        inRange_off0 hb (by cases tb.kind <;> decide)
      obtain ⟨hcN, hin⟩ := rowLive hi hq
      have ho : OutB tb C hc cp (rowAddr tb.kind cp i + BitVec.ofNat 64 b) := .inr (.inl ⟨_, hcN, hin⟩)
      refine (hF _ ho).trans ((hs _ ?_).trans ((hD _ ho).trans (hrun.row (by rw [p0]; exact h0) (by rw [pn]; exact hi) hb id)))
      rintro (h' | h' | ⟨c, -, hc', h'⟩)
      · exact hit _ ho h'
      · exact hH _ (inRange_of_add h' (by omega) (by decide)) ⟨_, lv hcN, hin⟩
      · exact offBuf hcN hin (lenBuf hc' h')
    kept := fun c hc' q hq hr ↦ by
      have hN := Nat.lt_of_lt_of_le hc' c0N
      have e : cp c = C.cp0 tb c := a.old c hc'
      obtain ⟨h1, h2, h3⟩ := hch c hc' q (e ▸ hq)
      exact (keep q (.inr (.inl ⟨c, hN, hq⟩)) hr
        (fun h' ↦ hH _ (inRange_of_add h' (by omega) (by decide)) ⟨_, lv hN, hq⟩)
        fun c' _ hc1 h' ↦ offBuf hN hq (lenBuf hc1 h')).trans ((a.fixed q h1 h2).2.2.trans h3)
    bufNw := by
      by_cases hc1 : hc.cap = 0
      · rw [hc1]
        exact Nat.le_of_lt hc.ptr.isLt
      · exact (a.live (hc.ptr, 24 * hc.cap.toNat) (by
          simp only [VecHdr.block, hc1, ↓reduceIte, List.mem_singleton])).2.2
    bufAl := a.bufAl
    newAl := fun c h0 hc' ↦ ⟨(a.newAl c h0 hc').1,
      (a.newAl c h0 hc').2 3 (by decide) (by show 2 ^ 3 ≤ tb.cb; cases tb <;> decide)⟩ }

/-- **A row that the `RowSet` had**, in a chunk that it had, is as at the entry. -/
theorem TabOut.oldRow (t : TabOut tb C m hc cp d) {i b : Nat} (hi : i < C.start tb) (hc0 : i / 16384 < C.c0 tb)
    (hb : b < tb.kind.size) : d.get? (rowAddr tb.kind cp i + BitVec.ofNat 64 b) =
      m.dmem.get? (rowAddr tb.kind (C.cp0 tb) i + BitVec.ofNat 64 b) := by
  have hN := Nat.lt_of_lt_of_le hc0 t.c0N
  have hE : i < rowsE C tb := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  have hq : rowReg tb.kind cp i (rowAddr tb.kind cp i + BitVec.ofNat 64 b) := inRange_off0 hb (by cases tb.kind <;> decide)
  have e : rowAddr tb.kind (C.cp0 tb) i = rowAddr tb.kind cp i := by unfold rowAddr; rw [t.old _ hc0]
  rw [e]
  exact t.kept _ hc0 _ (row_chunk hE (t.wrap _ hN) hq).2 fun i' h1 h2 hq' ↦
    rows_apart t.wrap t.sep i i' hE h2 (by omega) _ hq hq'

/-- **No new row**: the table has the rows that it had, each old chunk with the entry's bytes. -/
theorem TabOut.same (h : TabOut tb C m hc cp d) (h0 : (C.Q tb).rowsBefore (C.Q tb).P 0 = 0) :
    WordAt d (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 (C.start tb) ∧
      ∀ c < C.c0 tb, ∀ q, InRange (C.cp0 tb c) tb.cb q → d.get? q = m.dmem.get? q :=
  ⟨by have := h.len; rwa [show rowsE C tb = C.start tb by unfold rowsE; omega] at this,
    fun c hc' q hq ↦ h.kept c hc' q (h.old c hc' ▸ hq) fun i h1 h2 ↦ by unfold rowsE at h2; omega⟩

/-- **An empty table's append**: the `RowSet` had no chunk, so each chunk is new, of capacity `2 ^ 14`, and every row of the
table is one that the dispatch writes. -/
theorem TabOut.fresh (h : AppendCallPre rt S Sw Sd C m) (t : TabOut tb C m hc cp d) (h0 : C.start tb = 0) :
    C.c0 tb = 0 ∧ (∀ c < chunksOf (rowsE C tb), WordAt d (centry hc.ptr c) 8 16384) ∧
      ∀ i < rowsE C tb, ∀ b < tb.kind.size, d.get? (rowAddr tb.kind cp i + BitVec.ofNat 64 b) = some (C.bytes tb i b) := by
  have e : C.c0 tb = 0 := by have := h.c0le tb; rw [h0] at this; exact Nat.le_zero.mp this
  exact ⟨e, fun c hc' ↦ t.caps c (by omega) hc', fun i hi b hb ↦ t.rows i (by omega) hi b hb⟩

/-- **An append from inside a chunk**: `start` is `r` rows into chunk `c`, `0 < r < 2 ^ 14`, which the `RowSet` had. The chunk
is where it was, its length the least of `2 ^ 14` and its rows after the append, and a byte of its first `r` rows is the
entry's. -/
theorem TabOut.mid (t : TabOut tb C m hc cp d) {c r : Nat} (hs : C.start tb = 16384 * c + r) (h0 : 0 < r) (hr : r < 16384)
    (hc0 : c < C.c0 tb) : cp c = C.cp0 tb c ∧ WordAt d (centry hc.ptr c + 16#64) 8 (min 16384 (rowsE C tb - 16384 * c)) ∧
      ∀ j < r, ∀ b < tb.kind.size, d.get? (rowAddr tb.kind cp (16384 * c + j) + BitVec.ofNat 64 b) =
        m.dmem.get? (rowAddr tb.kind (C.cp0 tb) (16384 * c + j) + BitVec.ofNat 64 b) := by
  refine ⟨t.old c hc0, t.lens c (by omega) (Nat.lt_of_lt_of_le hc0 t.c0N), fun j hj b hb ↦ ?_⟩
  have ed : (16384 * c + j) / 16384 = c := by omega
  exact t.oldRow (by omega) (by rw [ed]; exact hc0) hb

end

/-! ## The pool, the lines and the frees -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

omit [Kraken.Labels] in
/-- **A step keeps the saved registers** if it keeps each of their bytes: its value, not the runtime's, in no live block. -/
theorem SavedAt.step {σ σ' : RtState} {d d' : DataMem} (h : SavedAt C m σ d)
    (he : ∀ q, upper C.F q → (d.get? q).isSome → ¬ σ.own q → ¬ InLive σ q →
      d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ ¬ InLive σ' q) : SavedAt C m σ' d' := by
  have he' := fun q hq ↦ he q hq (h.off q hq).1 (h.off q hq).2.1 (h.off q hq).2.2
  exact ⟨h.saved.of_same fun q hq ↦ (he' q hq).1, fun q hq ↦ ⟨by rw [(he' q hq).1]; exact (h.off q hq).1, (he' q hq).2⟩⟩

/-- A byte of the saved registers is off the frame's words and the stack below them, no `RowSet` word and not `IN_TASK`. -/
theorem upper_off (h : AppendCallPre rt S Sw Sd C m) {q : BitVec 64} (hq : upper C.F q) :
    ¬ low C.F S q ∧ (∀ t, ¬ C.Hdr t q) ∧ ¬ InRange C.it 1 q := by
  have hs := h.upper_scr hq
  refine ⟨fun hl ↦ ?_, fun t hh ↦ (h.fixed q (.inl (.inl ⟨t, .inl hh⟩))).2.2.2.1 hs,
    fun hi ↦ (h.fixed q (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))).2.2.2.1 hs⟩
  have h1 := (upper_nums h.frameHi hq).1
  have h2 := (low_nums h.frameFit hl).2
  omega

/-- The pool's memory and what its threads may write at any time: bytes that a dispatch reads or a worker writes. -/
theorem poolBytes_of (hT : 2 ≤ C.T) {q : BitVec 64} (hq : PoolMem C.p C.wp C.T m.dmem q ∨ LateMem C.σ C.T C.tbs q) :
    PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := by
  rcases hq with hq | hq | ⟨i, -, hi, hw⟩
  · exact .inl (.inl hq)
  · exact .inr (.inr ⟨hT, hq⟩)
  · exact .inr (.inl ⟨i, hi, .inr hw⟩)

/-- **A loose byte is off the pool.** -/
theorem loose_pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : Loose C.σ C.T C.lines C.regs m.dmem q) :
    ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q := by
  have E := h.entry hT .xor
  have key : ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := fun hpb ↦ by
    have h' := E.shared.2.2.2.1 q hpb
    rcases hq with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  exact ⟨fun hp ↦ key (poolBytes_of hT (.inl hp)), fun hl ↦ key (poolBytes_of hT (.inr hl))⟩

/-- What a dispatch leaves unstated of the pool (`LateFree`), for a runtime with the entry's threads: the pool's. -/
theorem notLateFree (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} (hthr : σ.thr = C.σ.thr) {q : BitVec 64}
    (npm : ¬ PoolMem C.p C.wp C.T m.dmem q) (nlm : ¬ LateMem C.σ C.T C.tbs q) : ¬ LateFree σ C.wp C.T C.tbs q := by
  rintro (lm | ⟨i, -, hi, ha⟩)
  · refine nlm ?_
    unfold LateMem StartMem at lm ⊢
    rwa [hthr] at lm
  · refine npm ⟨hT, .inr (.inl ?_)⟩
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have anw := (PoolAt.array (h.pool hT).pool).2
    unfold NoWrap workerBytes at anw
    unfold InRange workerBytes at *
    bv_omega

/-- A `RowSet` word is loose: the `RowSet`'s 192 bytes are a region of the call. -/
theorem hdr_loose (h : AppendCallPre rt S Sw Sd C m) {tb : Tbl} {q : BitVec 64} (hq : C.Hdr tb q) :
    Loose C.σ C.T C.lines C.regs m.dmem q := .inr ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows h.sfNw tb hq⟩

/-- A byte of the saved registers is `OffT` for each table. -/
theorem upper_offT (h : AppendCallSite rt S Sw Sd C m) (tb : Tbl) {q : BitVec 64} (hq : upper C.F q) : OffT S C m tb q := by
  have hP := h.toAppendCallPre
  obtain ⟨h1, h2, h3⟩ := upper_off hP hq
  refine ⟨h1, h2 tb, h3, fun hT ↦ ?_⟩
  have key := fun hpb ↦ ((h.entry hT .xor).shared.2.2.2.1 q hpb).1 (hP.upper_scr hq)
  exact ⟨fun hp ↦ key (poolBytes_of hT (.inl hp)), fun hl ↦ key (poolBytes_of hT (.inr hl))⟩

/-- An `Idle` byte is in none of the pool's memory: that is in live blocks. -/
theorem Idle.notPool (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64} (hq : Idle S C m q) :
    ¬ PoolMem C.p C.wp C.T m.dmem q := fun hp ↦
  have ⟨b, hb, hin, _⟩ := h.poolBlk hT q hp
  hq.notLive ⟨b, hb, hin⟩

/-- An `Idle` byte is `OffT` for each table. -/
theorem Idle.offT (h : AppendCallPre rt S Sw Sd C m) (tb : Tbl) {q : BitVec 64} (hq : Idle S C m q) : OffT S C m tb q :=
  ⟨fun hl ↦ hq.notScr (h.low_scr hl), hq.notHdr tb, hq.notIt, fun hT ↦ ⟨hq.notPool h hT, hq.notLate hT⟩⟩

/-- A `RowSet` word of one table is `OffT` for another. -/
theorem hdr_offT (h : AppendCallSite rt S Sw Sd C m) {t tb : Tbl} (hne : t ≠ tb) {q : BitVec 64} (hq : C.Hdr t q) :
    OffT S C m tb q := by
  have hP := h.toAppendCallPre
  exact ⟨fun hl ↦ (hP.fixed q (.inl (.inl ⟨t, .inl hq⟩))).2.2.2.1 (hP.low_scr hl),
    fun hh ↦ (append_call_pre hP).wrApart t tb q hne (.inl hq) (.inl hh), (hP.hdrApart t q hq).2.2.1,
    fun hT ↦ loose_pool h hT (hdr_loose hP hq)⟩

/-- **The workers' lines are what memory says**: two lists of lines that `TlsScratch` holds for in one memory are the same. -/
theorem lines_eq {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {l l' : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : TlsScratch σ T tbs off l d) (h' : TlsScratch σ' T tbs off l' d) {i : Nat} (hi : i < T) : l i = l' i := by
  obtain ⟨-, a2, a3, -⟩ := (h i hi).1
  obtain ⟨-, b2, b3, -⟩ := (h' i hi).1
  exact Prod.ext (BitVec.eq_of_toNat_eq (a3.2.symm.trans b3.2)) (a2.2.symm.trans b2.2)

omit [Kraken.Labels] in
/-- **A dispatch's new lines are none of the blocks that were live and no line**: they are made of the runtime's bytes at its
start (`RtMem`), of what was unmapped there and of the old lines. -/
theorem newLines_ne {σ : RtState} {T : Nat} {l l2 : Nat → BitVec 64 × Nat} {d d' : DataMem} (hla : LiveApart σ d) (hk : Kept d d')
    (hl2 : ∀ i < T, ∀ q, InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 q → RtMem σ T l d' q)
    (hlv : ∀ i < T, 0 < (l i).2 → lineBlock (l i) ∈ σ.live) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hne : ∀ i < T, 0 < (l i).2 → lineBlock (l i) ≠ b) : ∀ i < T, lineBlock (l2 i) ≠ b := fun i hi e ↦ by
  have hpos : 0 < b.2 := (hla.2.2 _ hb).2.2.2.2.1
  have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
  rcases hl2 i hi b.1 (e ▸ hq0) with h1 | h1 | ⟨j, hj, h1⟩
  · exact InLive.not_own hla ⟨b, hb, hq0⟩ h1
  · exact isSome_not_isNone (hk _ (InLive.mapped hla ⟨b, hb, hq0⟩)) h1
  · have hp : 0 < (l j).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [lineBlock, lineBytes, InRange, h0] at h1
      omega
    exact inRange_live_apart hla (hlv j hj hp) hb (hne j hj hp) h1 hq0

/-- **What table `tb`'s blocks are made of at the entry**: bytes the runtime's, unmapped, or of the blocks that the `RowSet` had
for it. Then none of them is `Foreign` or a block that the `RowSet` had for another table. -/
theorem src_other (h : AppendCallPre rt S Sw Sd C m) {tb : Tbl} {b : BitVec 64 × Nat}
    (hs : ∀ q, InRange b.1 b.2 q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk tb) q) :
    ¬ Foreign C m b ∧ ∀ t : Tbl, t ≠ tb → b ∉ C.sfBlk t := by
  have key : b ∈ C.σ.live → b ∉ C.sfBlk tb → False := fun hl hn ↦ by
    have hpos := (h.la.2.2 _ hl).2.2.2.2.1
    have hq : InRange b.1 b.2 b.1 := by unfold InRange; simp; exact hpos
    have k := h.live_ok hl hq
    rcases hs _ hq with h1 | h1 | ⟨b', hb', hin⟩
    · exact k.2.1 h1
    · exact isSome_not_isNone k.2.2 h1
    · exact inRange_live_apart h.la hl (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb')))
        (fun e ↦ hn (e ▸ hb')) hq hin
  exact ⟨fun hb ↦ key hb.live fun hb' ↦ hb.notSf (CallG.mem_sfBlks hb'),
    fun t hne hb ↦ key (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))) (h.sfApart t tb hne b hb)⟩

/-- Such a byte is loose. -/
theorem src_loose {tb : Tbl} {q : BitVec 64} (hs : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk tb) q) :
    Loose C.σ C.T C.lines C.regs m.dmem q := by
  rcases hs with h1 | h1 | ⟨b, hb, hin⟩
  · exact .inl (.inl h1)
  · exact .inl (.inr (.inl h1))
  · exact .inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks hb))), hin⟩

/-- Such a byte is in no line of a worker at the entry. -/
theorem src_line (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) {tb : Tbl} {q : BitVec 64}
    (hs : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (C.sfBlk tb) q) :
    ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := fun i hi hin ↦ by
  have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    simp only [lineBlock, lineBytes, InRange, h0] at hin
    omega
  have hl := (h.scratch hT i hi).2.1 hp
  have k := h.live_ok hl hin
  rcases hs with h1 | h1 | ⟨b, hb, hin'⟩
  · exact k.2.1 h1
  · exact isSome_not_isNone k.2.2 h1
  · have hb' := List.mem_append_left C.Bp (CallG.mem_sfBlks hb)
    exact inRange_live_apart h.la hl (h.blk_live hb') (fun e ↦ h.linesB hT i hi (e ▸ hb')) hin hin'

/-- **The parts' blocks are `Foreign`.** -/
theorem bp_foreign (h : AppendCallSite rt S Sw Sd C m) {b : BitVec 64 × Nat} (hb : b ∈ C.Bp) : Foreign C m b :=
  ⟨h.toAppendCallPre.blk_live (List.mem_append_right _ hb), h.bpOther b hb,
    fun hT _ hq ↦ loose_pool h hT (.inr ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)), hq⟩),
    fun hT i hi _ e ↦ h.linesB hT i hi (e ▸ List.mem_append_right _ hb)⟩

/-- An `Outside` block is no line of a worker at the entry, of no length either. -/
theorem Outside.lineNe (h : AppendCallPre rt S Sw Sd C m) {b : BitVec 64 × Nat} (fb : Outside C b) (hT : 2 ≤ C.T) :
    ∀ i < C.T, b ≠ lineBlock (C.lines i) := fun i hi e ↦ by
  have hpos : 0 < b.2 := (h.la.2.2 _ fb.live).2.2.2.2.1
  refine fb.line hT i hi (Nat.pos_of_ne_zero fun h0 ↦ ?_) e.symm
  rw [e] at hpos
  simp [lineBlock, h0] at hpos

/-! ## The two frees of a dispatch -/

section
variable {F dp : BitVec 64} {n : Nat} {hv : VecHdr} {σ σ1 σF : RtState} {dE d1 dF : DataMem}

/-- **A byte that the frees of `dst` and of the tasks keep.** -/
theorem frees_keep (hdst : (n = 0 ∧ σ1 = σ ∧ d1 = dE) ∨ (n ≠ 0 ∧ XFree rt S F σ dE σ1 d1 (dp, 8 * n)))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ dF = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S F σ1 d1 σF dF (hv.ptr, 32 * hv.cap.toNat)))
    {q : BitVec 64} (hm : (dE.get? q).isSome) (ho : ¬ σ.own q) (hlo : ¬ low F S q) (hd : ¬ InRange dp (8 * n) q)
    (ht : ¬ InRange hv.ptr (32 * hv.cap.toNat) q) : dF.get? q = dE.get? q ∧ (dF.get? q).isSome ∧ ¬ σF.own q := by
  have stk : ¬ InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦ hlo (inRange_le hs (by omega))
  obtain ⟨e1, m1, o1⟩ : d1.get? q = dE.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x⟩
    · exact ⟨rfl, hm, ho⟩
    · exact x.keepAt hm ho stk hd
  rcases htask with ⟨-, rfl, rfl⟩ | ⟨-, x⟩
  · exact ⟨e1, m1, o1⟩
  · have k := x.keepAt m1 o1 stk ht
    exact ⟨k.1.trans e1, k.2⟩

/-- **A block that the frees keep live**: neither `dst` nor the tasks. -/
theorem frees_live (hdst : (n = 0 ∧ σ1 = σ ∧ d1 = dE) ∨ (n ≠ 0 ∧ XFree rt S F σ dE σ1 d1 (dp, 8 * n)))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ dF = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S F σ1 d1 σF dF (hv.ptr, 32 * hv.cap.toNat)))
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hpos : 0 < b.2)
    (hk : ∀ q, InRange b.1 b.2 q → ¬ InRange dp (8 * n) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q) : b ∈ σF.live := by
  have self : InRange b.1 b.2 b.1 := by unfold InRange; simp; exact hpos
  have h1 : b ∈ σ1.live := by
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact hb
    · rw [x.live]
      exact (List.mem_erase_of_ne fun e ↦ (hk _ self).1 (by rw [e] at self ⊢; exact self)).mpr hb
  rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
  · exact h1
  · rw [x.live]
    exact (List.mem_erase_of_ne fun e ↦ (hk _ self).2 (by rw [e] at self ⊢; exact self)).mpr h1

/-- **The frees keep the threads.** -/
theorem frees_threads (hdst : (n = 0 ∧ σ1 = σ ∧ d1 = dE) ∨ (n ≠ 0 ∧ XFree rt S F σ dE σ1 d1 (dp, 8 * n)))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ dF = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S F σ1 d1 σF dF (hv.ptr, 32 * hv.cap.toNat))) : SameThreads σ σF := by
  have h1 : SameThreads σ σ1 := by
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact ⟨rfl, rfl⟩
    · exact x.threads
  rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
  · exact h1
  · exact h1.trans x.threads

end

/-! ## A table passed -/

variable {σ σ' : RtState} {d d' : DataMem}

/-- **The first table done**: what the call has kept, and the `XOR` table's fields. -/
theorem OutAtOff.first {hc : VecHdr} {cp : Nat → BitVec 64} (hs : SavedAt C m σ d) (hthr : SameThreads C.σ σ)
    (hi : ∀ q, Idle S C m q → d.get? q = m.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InLive σ q)
    (hfo : ∀ b, Outside C b → b ∈ σ.live ∧ (∀ q, InRange b.1 b.2 q → OffPool C m q → d.get? q = m.dmem.get? q) ∧
      (2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b))
    (f : TabFinSep .xor 1 C m σ d hc cp) : OutAtOff 1 S C m σ d := by
  have ex : ∀ {t : Tbl}, t.idx < 1 → t = .xor := fun {t} ht ↦ Tbl.idx_inj (by show t.idx = 0; omega)
  exact { hs with
    idle := hi
    outside := hfo
    threads := hthr
    fin := ⟨fun _ ↦ hc, fun _ ↦ cp, fun t ht ↦ by rw [ex ht]; exact f,
      fun t t' ht ht' hne ↦ absurd ((ex ht).trans (ex ht').symm) hne⟩ }

/-- **A table passed**: from `OutAtOff` at the table `tb`'s loop's start (the runtime at `σ`, memory `d`), and what the table's
dispatch and frees keep from there to `σ'` and `d'`: a byte in no live block that is `OffT` (`hfree`); a live block that is none
that the `RowSet` had for `tb` and none of the workers' lines, which stays live, its bytes off the pool the same, none of `tb`'s
blocks nor of the new lines (`hblk`); and `tb` finished there. -/
theorem OutAtOff.next (h : AppendCallSite rt S Sw Sd C m) {tb : Tbl} (o : OutAtOff tb.idx S C m σ d) (hthr : SameThreads σ σ') {hc : VecHdr}
    {cp : Nat → BitVec 64}
    (hfree : ∀ q, OffT S C m tb q → (d.get? q).isSome → ¬ σ.own q → ¬ InLive σ q →
      d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ ¬ InLive σ' q)
    (hblk : ∀ b ∈ σ.live, b ∉ C.sfBlk tb →
      (2 ≤ C.T → ∀ l, TlsScratch σ C.T C.tbs C.off l d → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b) →
      b ∈ σ'.live ∧ (∀ q, InRange b.1 b.2 q → OffPool C m q → d'.get? q = d.get? q) ∧ b ∉ outBlk tb C hc cp ∧
        (2 ≤ C.T → ∀ l, TlsScratch σ' C.T C.tbs C.off l d' → ∀ i < C.T, 0 < (l i).2 → lineBlock (l i) ≠ b))
    (f : TabFinSep tb (tb.idx + 1) C m σ' d' hc cp) : OutAtOff (tb.idx + 1) S C m σ' d' := by
  have hP := h.toAppendCallPre
  obtain ⟨hc0, cp0, hf, hd⟩ := o.fin
  have ex : ∀ {t : Tbl}, t.idx < tb.idx + 1 → t ≠ tb → t.idx < tb.idx := fun ht hne ↦
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) fun e ↦ hne (Tbl.idx_inj e)
  have blk : ∀ {t : Tbl}, (ht : t.idx < tb.idx) → ∀ b ∈ outBlk t C (hc0 t) (cp0 t), _ := fun {t} ht b hb ↦
    have g := hf t ht
    hblk b (g.live b hb) ((g.other b hb).2 tb (Nat.le_refl _)) fun hT l hl ↦
      g.lines hT l hl b hb
  have hdr : ∀ {t : Tbl}, t.idx < tb.idx → ∀ q, C.Hdr t q → d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ ¬ InLive σ' q := fun {t} ht q hq ↦ by
    have g := hf t ht
    refine hfree q (hdr_offT h (fun e ↦ by subst e; exact Nat.lt_irrefl _ ht) hq) (g.out.hdrM hq) (g.hdr q hq).1 (g.hdr q hq).2
  have old : ∀ {t : Tbl}, t.idx < tb.idx → TabFinSep t (tb.idx + 1) C m σ' d' (hc0 t) (cp0 t) := fun {t} ht ↦ by
    have g := hf t ht
    exact
    { out := g.out.of_agree fun q hq ↦ hq.blk.elim (fun hq ↦ (hdr ht q hq).1) fun ⟨b, hb, hin⟩ ↦ (blk ht b hb).2.1 q hin fun hT ↦
        loose_pool h hT (g.loose hT b hb q hin)
      hdr := fun q hq ↦ (hdr ht q hq).2
      live := fun b hb ↦ (blk ht b hb).1
      other := fun b hb ↦ ⟨(g.other b hb).1, fun t' ht' ↦ (g.other b hb).2 t' (Nat.le_of_succ_le ht')⟩
      loose := g.loose
      bufSep := g.bufSep
      lines := fun hT l hl b hb ↦ (blk ht b hb).2.2.2 hT l hl }
  refine { o.toSavedAt.step fun q hq ↦ hfree q (upper_offT h tb hq) with
    idle := fun q hq ↦ ?_
    outside := fun b fb ↦
      have k := o.outside b fb
      have k' := hblk b k.1 (fun hb ↦ fb.notSf (CallG.mem_sfBlks hb)) k.2.2
      ⟨k'.1, fun q hq ho ↦ (k'.2.1 q hq ho).trans (k.2.1 q hq ho), k'.2.2.2⟩
    threads := o.threads.trans hthr
    fin := ⟨fun t ↦ if t = tb then hc else hc0 t, fun t ↦ if t = tb then cp else cp0 t, fun t ht ↦ ?_, fun t t' ht ht' hne b hb ↦ ?_⟩ }
  · obtain ⟨e, ho, hl⟩ := o.idle q hq
    have k := hfree q (hq.offT hP tb) (by rw [e]; exact hq.mapped) ho hl
    exact ⟨k.1.trans e, k.2⟩
  · by_cases e : t = tb
    · subst e
      simpa only [↓reduceIte] using f
    · simpa only [e, ↓reduceIte] using old (ex ht e)
  · by_cases e : t = tb
    · subst e
      have e' : t' ≠ t := Ne.symm hne
      simp only [↓reduceIte] at hb
      simp only [e', ↓reduceIte]
      exact fun hb' ↦ (blk (ex ht' e') b hb').2.2.1 hb
    · simp only [e, ↓reduceIte] at hb
      by_cases e' : t' = tb
      · subst e'
        simp only [↓reduceIte]
        exact (blk (ex ht e) b hb).2.2.1
      · simp only [e', ↓reduceIte]
        exact hd t t' (ex ht e) (ex ht' e') hne b hb

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.of_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tabOut_of
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.same
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.fresh
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TabOut.mid
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.lines_eq
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.newLines_ne
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.OutAtOff.first
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.OutAtOff.next
