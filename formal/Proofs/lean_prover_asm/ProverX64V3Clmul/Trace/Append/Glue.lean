module

public import ProverX64V3Clmul.Trace.Append.Publish
public import ProverX64V3Clmul.Trace.Append.Mul
public import ProverX64V3Clmul.Trace.Append.Set
public import ProverX64V3Clmul.Trace.Append.Deref
public import ProverX64V3Clmul.Trace.Append.Jump
public import ProverX64V3Clmul.Trace.Append.KeccakCopy

/-!
# A table's dispatch's phases joined, in `RowSet::append` (x86-64)

For the `MUL`, `SET`, `DEREF`, `JUMP` and `KECCAK` tables, whose dispatches are one code but for a
few constants (`KECCAK`'s resize and copy in other registers, `Keccak.lean`). The tasks (`Tasks.lean`) end at `Tbl.iEnd` (`TEnd`; `.LBB507_222` for `SET`),
where the resize (`Resize.lean`) starts (`RStart`). `tend_rstart` builds the resize's start (`RCtx`,
`RTabCtx`) from `TEnd` and the table's chunks as the dispatch's entry `m0` holds them (`RTab`): the
bytes the resize keeps `Kr` and the table's header are among the bytes `Z` in no live block, the
table's buffer and chunks among the blocks `B` that stay live.

At `drain`'s call, `table_appendInv` builds the job's invariant (`AppendInv`) for its layout
`tblLayout` (task `t` the chunk `Parts.task t`, from row `Parts.tpos`): the tasks as the tasks' loop
left them (`DoneAt`), which the resize and the copy keep (`AState.fixed`); the chunks' pointers
(`CState`); the frame's words; the parts' sources as at the dispatch's entry (`JobSrc`). The rows
are apart from what the trampoline reads: the frame is in no live block, `dst` is no chunk
(`CState.dstNew`), a new chunk none of the blocks live at the tasks' end but the chunks' buffer
(`AState.new`), an old chunk a block of `B` apart from the tasks and the sources. `job_drain` is
`table_drain` with that invariant.

`table_dispatch` joins the phases from the dispatch's entry (`TEntry`) to `drain`'s call or the
inline path (`DEnd`, with what the dispatch leaves, `DState`); `TableDispatch tb` is its statement,
`mul_dispatch`, `set_dispatch`, `deref_dispatch`, `jump_dispatch` and `kec_dispatch` its instances.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

variable {σL : RtState} {dS : DataMem}

@[expose] public section

/-! ## From the tasks to the resize -/

/-- The resize's start at `.LBB507_222`: the frame `F`, the `RowSet` `sf` (the `SET` table's
chunks' header at `sf + H`), the TLS word `tls`, `end` `E`, the table's `c0` chunks at `cp0`, the
runtime at `σ0`, memory `d0`, the chunks' `Vec` `hc0`. -/
def RTabCtx (tb : Tbl) (F sf tls : BitVec 64) (E c0 : Nat) (cp0 : Nat → BitVec 64) (σ0 : RtState)
    (d0 : DataMem) (hc0 : VecHdr) : RCtx :=
  ⟨F, sf, sf + BitVec.ofNat 64 tb.H, tb.tab.cb, tls, E, c0, cp0, σ0, d0, hc0⟩

/-- **The `SET` table's chunks at the dispatch's entry** `m0`, the table's header at `hb`: its
`Vec` `hc0` holding `c0` chunk `Vec`s, chunk `c` at `cp0 c`, no more than `start`'s rows fill; the
header not wrapping around and apart from the runtime's GOT slots and from the resize's bytes `Kr`;
the header and `Kr` among the bytes `Z` in no live block, the buffer and the chunks among the blocks
`B` that stay live. -/
structure RTab [Kraken.Labels] (tb : Tbl) (m0 : MachineData) (Kr Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat))
    (start : Nat) (hb : BitVec 64) (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) : Prop where
  vec : RawVecAt m0.dmem hb hc0
  len : WordAt m0.dmem (hb + 16#64) 8 c0
  c0cap : c0 ≤ hc0.cap.toNat
  cap63 : 24 * hc0.cap.toNat < 2 ^ 63
  ptrs : ∀ c < c0, WordAt m0.dmem (centry hc0.ptr c + 8#64) 8 (cp0 c).toNat
  chunkNe : ∀ c < c0, (cp0 c, tb.tab.cb) ≠ (hc0.ptr, 24 * hc0.cap.toNat)
  chunkInj : ∀ c c', c < c0 → c' < c0 → c ≠ c' → cp0 c ≠ cp0 c'
  c0le : c0 ≤ chunksOf start
  gotHdr : GotApart hb 24
  hdrNw : NoWrap hb 24
  keepHdr : ∀ q, Kr q → ¬ hdr hb q
  zHdr : ∀ q, hdr hb q → Z q
  zKr : ∀ q, Kr q → Z q
  bBuf : ∀ b ∈ hc0.block 24, b ∈ B
  bChunks : ∀ c < c0, (cp0 c, tb.tab.cb) ∈ B

theorem chunksOf_mono {E E' : Nat} (h : E ≤ E') : chunksOf E ≤ chunksOf E' :=
  Nat.div_le_div_right (by omega)

/-- A byte of a block of `B` is kept. -/
theorem THyp.k_of_B [Kraken.Labels] {fo S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z : BitVec 64 → Prop}
    {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp fo S m0 F K Z B Q start)
    {b : BitVec 64 × Nat} (hb : b ∈ B) {q : BitVec 64} (hq : InRange b.1 b.2 q) : K q := by
  have := (hy.bKeep b hb).2 _ hq
  rwa [← addr_of_sub] at this

theorem row_off_lt {s j n x : Nat} (hj : j < n) (hx : x < s) : s * j + x < s * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)

/-- A chunk's bytes, `2^14` rows of the table's. -/
theorem Tbl.cb_eq : ∀ tb : Tbl, tb.tab.cb = tb.kind.size * 16384
  | .xor | .mul | .set | .deref | .jump | .kec => rfl

theorem Tbl.kind_pc (tb : Tbl) : tb.kind.pcOff + 4 ≤ tb.kind.size := by cases tb <;> decide

theorem Tbl.kind_br (tb : Tbl) : tb.kind.brOff + 4 ≤ tb.kind.size := by cases tb <;> decide

/-- The frame word that keeps the dispatch lock's address is none of `F + 32` to `F + 96`. -/
theorem Tbl.lockSlot_out (tb : Tbl) : tb.lockSlot + 8 ≤ 32 ∨ 96 ≤ tb.lockSlot := by cases tb <;> decide

/-- The tasks' loop's end and the resize's start are one label. -/
theorem Tbl.end_label : ∀ tb : Tbl, ∃ l, tb.tseg[tb.iEnd]? = some (.label l) ∧ tb.tab.seg[0]? = some (.label l)
  | .xor | .mul | .set | .deref | .jump | .kec => ⟨_, rfl, rfl⟩

section
variable [Host]

/-- **The resize's start from the tasks' end**: at `.LBB507_222`, with the `SET` table's chunks
of the dispatch's entry (`RTab`), the resize's hypotheses hold (`RHyp`, `RFacts`, `RInit`) at
`RStart`, `end` past the tasks' rows; the tasks as `TEnd` left them. -/
theorem tend_rstart (tb : Tbl) {k k' : Nat} (hp : Placed tb.tseg k) (hps : Placed tb.tab.seg k') {rt : Runtime}
    {S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z Kr : BitVec 64 → Prop}
    {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} {tls sf : BitVec 64} {c0 : Nat}
    {cp0 : Nat → BitVec 64} {hc0 : VecHdr} (hy : THyp tb.H S m0 F K Z B Q start)
    (ht : RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0) {st : MachineState}
    (h : TEnd tb k rt S m0 σL dS F K Z B Q start tls sf st) :
    ∃ σ hv, LoopRt rt S m0 σL dS F K Z B σ hv st.data.dmem ∧
      TFrame tb Q F tls sf hv (Q.idx Q.P 0) (start + Q.rowsBefore Q.P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr Q start Q.P 0 ∧
      let X := RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σ st.data.dmem hc0
      RHyp S X.F Kr X.hb ∧ RFacts tb.tab X ∧ RInit rt S m0 Kr X X.d0 ∧ RStart k' X st := by
  obtain ⟨hpc, σ, hv, hl, hfr, hdone⟩ := h
  refine ⟨σ, hv, hl, hfr, hdone, ?_⟩
  intro X
  have hzK : ∀ q, Z q → K q := hy.zKeep
  -- A kept byte: as at the entry, data memory, not the runtime's, in no live block when in `Z`.
  have hkeep : ∀ q, Z q → st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
      ¬ σ.own q ∧ ¬ InLive σ q := fun q hq ↦
    ⟨(hl.keep q (hzK q hq)).1, hy.keepMapped q (hzK q hq), (hl.keep q (hzK q hq)).2.1, hl.zLive q hq⟩
  have hkw : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, K (a + BitVec.ofNat 64 i)) →
      WordAt m0.dmem a 8 v → WordAt st.data.dmem a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ (hl.keep _ (ha i hi)).1
  have hhdr : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8,
      K (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o} ho i hi ↦ by
    refine hzK _ (ht.zHdr _ ?_)
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  have hry : RHyp S X.F Kr X.hb :=
    ⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hzK q (ht.zHdr q hq)),
      fun q hq ↦ hy.keepLow q (hzK q (ht.zKr q hq)), ht.keepHdr⟩
  have hbuf : ∀ {q : BitVec 64}, InRegions (hc0.block 24) q → K q := fun ⟨b, hb, hin⟩ ↦
    hy.k_of_B (ht.bBuf b hb) hin
  have hlm := hl.rt.2.1.2.2
  refine ⟨hry, ⟨hfr.wend, hfr.wsf, hfr.wtls,
    Nat.le_trans ht.c0le (chunksOf_mono (Nat.le_add_right _ _)), rfl, rfl⟩, ⟨⟨hl.rt,
      fun q hq ↦ ⟨(hl.lowOk q hq).1, (hl.lowOk q hq).2.1, hl.lowLive q hq⟩,
      fun q hq ↦ ?_, fun q hq ↦ hkeep q (ht.zKr q hq), hl.kept⟩, ⟨?_, ?_⟩, ?_, ht.c0cap, ht.cap63,
      fun b hb ↦ ⟨hl.bLive b (ht.bBuf b hb), (hlm b (hl.bLive b (ht.bBuf b hb))).1,
        (hlm b (hl.bLive b (ht.bBuf b hb))).2.1⟩, fun c hc ↦ ?_,
      fun c hc ↦ hl.bLive _ (ht.bChunks c hc), ht.chunkNe, ht.chunkInj⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q (ht.zHdr q hq)
    exact ⟨show (st.data.dmem.get? q).isSome by rw [h1]; exact h2, h3, h4⟩
  · have := hkw (a := X.hb + BitVec.ofNat 64 0) (hhdr (o := 0) (by omega))
      (by rw [add_ofNat_zero]; exact ht.vec.1)
    rwa [add_ofNat_zero] at this
  · exact hkw (hhdr (o := 8) (by omega)) ht.vec.2
  · exact hkw (hhdr (o := 16) (by omega)) ht.len
  · have hc' : c < c0 := hc
    refine hkw (fun i hi ↦ hbuf ?_) (ht.ptrs c hc')
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by have := ht.c0cap; omega) (by omega) ht.cap63
  · obtain ⟨l, hl1, hl2⟩ := Tbl.end_label tb
    exact ⟨hpc.trans ((hp.label hl1).symm.trans (hps.label hl2)), hfr.rsp, hfr.df,
      rfl⟩

end

/-! ## The tasks, in order -/

namespace Parts

variable (Q : Parts)

/-- Every task below part `p`'s is some chunk's. -/
theorem idx_surj {t : Nat} : ∀ {p : Nat}, t < Q.chunksBefore p →
    ∃ p' c', p' < p ∧ c' < Q.nc p' ∧ Q.idx p' c' = t
  | 0, h => by simp [chunksBefore] at h
  | p + 1, h => by
    rw [chunksBefore_succ] at h
    by_cases h' : t < Q.chunksBefore p
    · obtain ⟨p', c', h1, h2, h3⟩ := idx_surj h'
      exact ⟨p', c', by omega, h2, h3⟩
    · exact ⟨p, t - Q.chunksBefore p, by omega, by omega, by unfold idx; omega⟩

/-- Two chunks' tasks are different. -/
theorem idx_inj {p c p' c' : Nat} (hc : c < Q.nc p) (hc' : c' < Q.nc p') (h : Q.idx p c = Q.idx p' c') :
    p = p' ∧ c = c' := by
  rcases Nat.lt_trichotomy p p' with hp | rfl | hp
  · exact absurd h (Nat.ne_of_lt (Q.idx_lt_of_before hc (.inl hp)))
  · unfold idx at h
    exact ⟨rfl, by omega⟩
  · exact absurd h (Nat.ne_of_gt (Q.idx_lt_of_before hc' (.inl hp)))

open Classical in
/-- Task `t`'s part and chunk. -/
noncomputable def task (t : Nat) : Nat × Nat :=
  if h : ∃ pc : Nat × Nat, pc.1 < Q.P ∧ pc.2 < Q.nc pc.1 ∧ Q.idx pc.1 pc.2 = t then Classical.choose h
  else (0, 0)

theorem task_idx {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.task (Q.idx p c) = (p, c) := by
  have h : ∃ pc : Nat × Nat, pc.1 < Q.P ∧ pc.2 < Q.nc pc.1 ∧ Q.idx pc.1 pc.2 = Q.idx p c :=
    ⟨(p, c), hp, hc, rfl⟩
  unfold task
  split
  · next h' =>
    obtain ⟨-, h2, h3⟩ := Classical.choose_spec h'
    obtain ⟨e1, e2⟩ := Q.idx_inj h2 hc h3
    exact Prod.ext e1 e2
  · next h' => exact absurd h h'

/-- A task below the tasks' count is its chunk's. -/
theorem task_ok {t : Nat} (ht : t < Q.idx Q.P 0) :
    (Q.task t).1 < Q.P ∧ (Q.task t).2 < Q.nc (Q.task t).1 ∧ Q.idx (Q.task t).1 (Q.task t).2 = t := by
  obtain ⟨p, c, hp, hc, rfl⟩ := Q.idx_surj (show t < Q.chunksBefore Q.P from ht)
  rw [Q.task_idx hp hc]
  exact ⟨hp, hc, rfl⟩

/-- Task `t`'s rows, none past the last task. -/
noncomputable def tlen (t : Nat) : Nat :=
  if t < Q.idx Q.P 0 then Q.cl (Q.task t).1 (Q.task t).2 else 0

/-- Task `t`'s first row, from `start`. -/
noncomputable def tpos (start t : Nat) : Nat := start + ((List.range t).map Q.tlen).sum

theorem tlen_idx {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.tlen (Q.idx p c) = Q.cl p c := by
  have h : Q.idx p c < Q.idx Q.P 0 := Q.idx_lt hp hc
  unfold tlen
  simp only [h, ↓reduceIte, Q.task_idx hp hc]

theorem tpos_consecutive (start : Nat) : Consecutive (Q.tpos start) Q.tlen := fun t ↦ by
  unfold tpos
  rw [List.range_succ, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem tpos_chunk (start : Nat) {p : Nat} (hp : p < Q.P)
    (h0 : Q.tpos start (Q.idx p 0) = start + Q.rowsBefore p 0) :
    ∀ c ≤ Q.nc p, Q.tpos start (Q.idx p c) = start + Q.rowsBefore p c
  | 0, _ => h0
  | c + 1, hc => by
    rw [Q.idx_succ, Q.tpos_consecutive start, tpos_chunk start hp h0 c (by omega),
      Q.tlen_idx hp (by omega), Q.rowsBefore_succ]
    omega

/-- **A chunk's task starts at its rows**: `tpos` agrees with `rowsBefore`. -/
theorem tpos_idx0 (start : Nat) : ∀ p ≤ Q.P, Q.tpos start (Q.idx p 0) = start + Q.rowsBefore p 0
  | 0, _ => by simp [tpos, idx, chunksBefore, rowsBefore]
  | p + 1, hp => by
    rw [← Q.idx_last, ← Q.rowsBefore_last]
    exact Q.tpos_chunk start (by omega) (tpos_idx0 start p (by omega)) _ (Nat.le_refl _)

theorem tpos_idx (start : Nat) {p c : Nat} (hp : p < Q.P) (hc : c ≤ Q.nc p) :
    Q.tpos start (Q.idx p c) = start + Q.rowsBefore p c :=
  Q.tpos_chunk start hp (Q.tpos_idx0 start p (Nat.le_of_lt hp)) c hc

end Parts

/-! ## The job's layout and invariant -/

/-- **A table's job's layout** at `drain`'s call: the environment at `F + 96`, its chain through the
frame (the tasks' `Vec` at `F + 56`, `dst`'s at `F + 104`); the tasks' buffer `tp`, task `t` the
chunk `Q.task t` of its part, from row `tpos`; `dst` at `dp`, the table's `C` chunks at `cp`; the
source chunks' rows at `src p c`; the rows' bytes `bytes`. -/
noncomputable def tblLayout (F : BitVec 64) (Q : Parts) (start : Nat) (tp dp : BitVec 64) (C : Nat)
    (cp : Nat → BitVec 64) (src : Nat → Nat → BitVec 64) (bytes : Nat → Nat → UInt8) : AppendLayout where
  data := slot F 96
  e := slot F 136
  tv := slot F 56
  dv := slot F 104
  tp := tp
  dp := dp
  cv t := Q.vec (Q.task t).1 (Q.task t).2
  n := Q.idx Q.P 0
  pos := Q.tpos start
  len := Q.tlen
  src t := src (Q.task t).1 (Q.task t).2
  offs t := Q.op (Q.task t).1
  m t := Q.ol (Q.task t).1
  chunks := C
  chunkPtr := cp
  bytes := bytes

/-- The source bytes the job reads of chunk `c` of part `p`: its `Vec`'s pointer and length, its
rows, its part's offsets. -/
def SrcBytes (k : RowKind) (Q : Parts) (src : Nat → Nat → BitVec 64) (q : BitVec 64) : Prop :=
  ∃ p < Q.P, ∃ c < Q.nc p, InRange (Q.vec p c + 8#64) 16 q ∨ InRange (src p c) (k.size * Q.cl p c) q ∨
    InRange (Q.op p) (4 * Q.ol p) q

/-- Row `j` of chunk `c` of part `p`, as the trampoline reads it in memory `d`: its pc, its
`bytecode_read` and its offset, the pc below the part's offsets' count, and the bytes `bytes`
of the table's row `start + rowsBefore p c + j` (`AppendEnvAt.rows`). -/
def SrcRow (k : RowKind) (Q : Parts) (start : Nat) (src : Nat → Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (d : DataMem) (p c j : Nat) : Prop :=
  ∃ pc br off : Nat,
    WordAt d (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.pcOff) 4 pc ∧
    WordAt d (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 k.brOff) 4 br ∧
    pc < Q.ol p ∧ WordAt d (Q.op p + BitVec.ofNat 64 (4 * pc)) 4 off ∧
    ∀ b < k.size, bytes (start + Q.rowsBefore p c + j) b =
      if k.brOff ≤ b ∧ b < k.brOff + 4 then
        u32Byte ((br + off) % 2 ^ 32) (b - k.brOff)
      else (d.get? (src p c + BitVec.ofNat 64 (k.size * j) + BitVec.ofNat 64 b)).getD 0

/-- A block that is neither the table's chunks' buffer nor one of its `c0` chunks. -/
def OtherBlk (tb : Tbl) (hc0 : VecHdr) (c0 : Nat) (cp0 : Nat → BitVec 64) (b : BitVec 64 × Nat) : Prop :=
  b ∉ hc0.block 24 ∧ ∀ c < c0, b ≠ (cp0 c, tb.tab.cb)

/-- **The parts' sources at the dispatch's entry** `m0`: chunk `c` of part `p` holding its rows at
`src p c`, each row read as `SrcRow` with the bytes `bytes`; its `Vec`'s words, its rows and its
part's offsets in blocks of `B` (which the tasks' loop keeps live), none of them the table's chunks'
buffer or one of its `c0` chunks (`OtherBlk`).

That last is Rust's ownership: `Rows::append` takes `&mut self` and the parts as `&RowSet`s, so a
part is not `self`, and its chunks' `Vec`s and the offsets' slices own or borrow heap blocks other
than the ones `self.chunks` owns (`crates/prover/lean_vm_core/src/cpu/trace.rs`, `Rows::append`).
The machine state cannot tell two live blocks' owners apart, so the precondition states it; the
bytes' apartness then follows from the live blocks' (`LiveDisjoint`, `inRange_live_apart`). -/
structure JobSrc [Kraken.Labels] (tb : Tbl) (m0 : MachineData) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat)
    (hc0 : VecHdr) (c0 : Nat) (cp0 : Nat → BitVec 64) (src : Nat → Nat → BitVec 64)
    (bytes : Nat → Nat → UInt8) : Prop where
  srcW : ∀ p < Q.P, ∀ c < Q.nc p, WordAt m0.dmem (Q.vec p c + 8#64) 8 (src p c).toNat
  rows : ∀ p < Q.P, ∀ c < Q.nc p, ∀ j < Q.cl p c, SrcRow tb.kind Q start src bytes m0.dmem p c j
  vecB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (Q.vec p c + 8#64) 16 ∧ OtherBlk tb hc0 c0 cp0 b
  srcB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (src p c) (tb.kind.size * Q.cl p c) ∧ OtherBlk tb hc0 c0 cp0 b
  offsB : ∀ p < Q.P, ∀ c < Q.nc p, ∃ b ∈ B, InBlock b (Q.op p) (4 * Q.ol p) ∧ OtherBlk tb hc0 c0 cp0 b

theorem inBlock_inRange {b : BitVec 64 × Nat} {a q : BitVec 64} {n : Nat} (h : InBlock b a n)
    (hw : NoWrap b.1 b.2) (hq : InRange a n q) : InRange b.1 b.2 q := by
  unfold InBlock at h
  unfold NoWrap at hw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (show a.toNat + n ≤ 2 ^ 64 by omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw]
  omega

/-- The frame's words from `F + 56` to `F + 88` (the tasks' `Vec`) are none the publication writes. -/
theorem not_frameW {tb : Tbl} {S : Nat} {F : BitVec 64} (hF : FrameFit S F) {o i : Nat} (h1 : 56 ≤ o + i)
    (h2 : o + i < 88) : ¬ frameW tb F (slot F o + BitVec.ofNat 64 i) := by
  intro hw
  obtain ⟨-, hoff⟩ := off_of_frameW hF hw
  rw [off_slot F (by omega)] at hoff
  unfold Tbl.FwOff at hoff
  cases tb <;> simp [Tbl.fws] at hoff <;> omega

/-- **`dst` at `dp`**, `C` words in a live block of the runtime at `σ`, not wrapping around and no
chunk's byte, word `c` the chunk pointer `cp c` in memory `d`. -/
structure DstAt (tb : Tbl) (σ : RtState) (dp : BitVec 64) (C : Nat) (cp : Nat → BitVec 64) (d : DataMem) : Prop where
  live : ∀ q, InRange dp (8 * C) q → InLive σ q
  nw : dp.toNat + 8 * C ≤ 2 ^ 64
  lt : 8 * C < 2 ^ 64
  noChunk : ∀ q, InRange dp (8 * C) q → ∀ c < C, ¬ InRange (cp c) tb.tab.cb q
  copied : ∀ c < C, WordAt d (dp + BitVec.ofNat 64 (8 * c)) 8 (cp c).toNat

/-- No chunk, no `dst`. -/
theorem DstAt.zero {tb : Tbl} {σ : RtState} {dp : BitVec 64} {cp : Nat → BitVec 64} {d : DataMem} :
    DstAt tb σ dp 0 cp d :=
  ⟨fun q h ↦ absurd h (by unfold InRange; omega), by have := dp.isLt; omega, by decide,
    fun q h ↦ absurd h (by unfold InRange; omega), fun c hc ↦ absurd hc (by omega)⟩

/-- The copy's `dst`, its pointers copied. -/
theorem CState.dstAt [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop}
    {tb : Tbl} {X : RCtx} (hX : X.cb = tb.tab.cb) {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64}
    {d : DataMem} (h : CState rt S m0 K X σ hc cp p (chunksOf X.E) d) : DstAt tb σ p (chunksOf X.E) cp d :=
  ⟨fun q hq ↦ ⟨_, h.dst, hq⟩, h.noWrap.2.1,
    by have := (h.ast.rs.rt.2.1.2.2 _ h.dst).2.2.2; omega, fun q hq c hc ↦ hX ▸ h.dstNew q hq c hc,
    h.copied⟩

theorem inRange_shift {a q : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q)
    (hon : o + n ≤ N) (hN : N < 2 ^ 64) : InRange a N q := by
  have hk : (q - (a + BitVec.ofNat 64 o)).toNat < n := h
  rw [← addr_of_sub' (a + BitVec.ofNat 64 o) q, add_ofNat_add_ofNat]
  exact inRange_off0 (by omega) hN

theorem add8_eq (a : BitVec 64) (o : Nat) : a + BitVec.ofNat 64 o + 8#64 = a + BitVec.ofNat 64 (o + 8) := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]

theorem add16_eq (a : BitVec 64) : a + 16#64 = a + 8#64 + BitVec.ofNat 64 8 := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]

section
variable [Kraken.Labels]

/-- **Table `tb`'s job's invariant at `drain`'s call**: from the tasks' end (`LoopRt`, `TFrame`,
`DoneAt` at `dT`), the resize and the copy (`CState` at `dC`, from `X` the resize's start at `dT`),
the publication (writing at `dC` only bytes `W` in no live block and, below `F + 168`, only its own
frame words and the futex wake's stack, the live blocks mapped after it), and the parts' sources at
the entry (`JobSrc`), the job's layout `tblLayout` satisfies `AppendInv` in `drain`'s call's
memory. -/
theorem table_appendInv (tb : Tbl) {rt : Runtime} {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat}
    {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
    {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    (hy : THyp tb.H S m0 F K Z B Q start) (ht : RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0)
    (hj : JobSrc tb m0 B Q start hc0 c0 cp0 src bytes) {σT : RtState} {hv : VecHdr} {dT : DataMem}
    (hl : LoopRt rt S m0 σL dS F K Z B σT hv dT)
    (hfr : WordAt dT (slot F 64) 8 hv.ptr.toNat ∧ WordAt dT (slot F 72) 8 (Q.idx Q.P 0) ∧
      Q.idx Q.P 0 ≤ hv.cap.toNat)
    (hdone : DoneAt dT hv.ptr Q start Q.P 0)
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dC : DataMem}
    (hs : AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT dT hc0) σ hc cp
      (chunksOf (start + Q.rowsBefore Q.P 0)) (chunksOf (start + Q.rowsBefore Q.P 0)) dC)
    (hd : DstAt tb σ dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp dC)
    (hdO : ∀ q, InRange dp (8 * chunksOf (start + Q.rowsBefore Q.P 0)) q →
      ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q))
    {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
      (low F S q → frameW tb F q ∨ wakeSt F Sw q))
    (hsw : Sw ≤ S) {dP : DataMem} (hso : SameOutside dC dP W) (hlaP : LiveApart σ dP)
    (hpf : PFrame F (chunksOf (start + Q.rowsBefore Q.P 0)) dp dP) :
    AppendInv tb.kind (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes) dP := by
  set E := start + Q.rowsBefore Q.P 0 with hE
  set C := chunksOf E with hC
  have hF := hy.frame
  obtain ⟨hpfr, hnfr, hnle⟩ := hfr
  have hlmT : LiveMapped σT dT := hl.rt.2.1.2.2
  have hcap := hl.cap
  have hEn : E < 2 ^ 64 := hy.fit.rows
  have hC64 : C < 2 ^ 64 := by unfold chunksOf at hC; omega
  -- What `drain`'s call keeps of the copy's memory: the live blocks' bytes but those in a block live at
  -- the dispatch's start and none of `B`'s (the pool's).
  have hP : ∀ q, InLive σ q → ¬ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) → dP.get? q = dC.get? q :=
    fun q h hn ↦ hso q fun hw ↦ (hW q hw).1.elim (fun h' ↦ h' h) hn
  -- What the resize and the copy keep of the tasks' end: the blocks live then, but the chunks' buffer.
  have hfix : ∀ q, InLive σT q → ¬ InRegions (hc0.block 24) q →
      ¬ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) → InLive σ q ∧ dP.get? q = dT.get? q :=
    fun q h1 h2 h3 ↦ have h := hs.fixed q h1 h2; ⟨h.1, (hP q h.1 h3).trans h.2.2⟩
  -- A byte of a block of `B`, the tasks' block's and `dst`'s are none of the pool's.
  have hnB : ∀ q, (∃ b ∈ B, InRange b.1 b.2 q) → ¬ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) :=
    fun q ⟨b, hb, hin⟩ ⟨_, hn⟩ ↦ hn b hb hin
  have hnT : ∀ q, InRegions (hv.block 32) q → ¬ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) :=
    fun q hq ⟨hL, _⟩ ↦ (hl.freshT q hq).elim (hL.not_own hl.laL) (isSome_not_isNone (hL.mapped hl.laL))
  have hnD : ∀ q, InRange dp (8 * C) q → ¬ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) :=
    fun q hq ⟨hL, hn⟩ ↦ hdO q hq ⟨hL.mono hl.liveL, fun ⟨b, hb, hin⟩ ↦ hn b (ht.bBuf b hb) hin⟩
  -- A block of `B`: kept bytes, live at the tasks' end.
  have hlaT : LiveApart σT dT := hl.rt.2.1
  -- A source block's byte: kept, live at the tasks' end, neither the chunks' buffer's nor an old
  -- chunk's.
  have hBin : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64},
      (∃ b ∈ B, InBlock b a n ∧ OtherBlk tb hc0 c0 cp0 b) → InRange a n q →
      K q ∧ InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧ ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q :=
    fun ⟨b, hb, hi, hnb, hno⟩ hq ↦
    have hbl := hl.bLive b hb
    have hq' := inBlock_inRange hi (hlmT b hbl).2.1 hq
    ⟨hy.k_of_B hb hq', ⟨b, hbl, hq'⟩, fun ⟨b', hb', hin⟩ ↦
      inRange_live_apart hlaT hbl (hl.bLive b' (ht.bBuf b' hb')) (by rintro rfl; exact hnb hb') hq' hin,
      fun c hc hin ↦ inRange_live_apart (b' := (cp0 c, tb.tab.cb)) hlaT hbl
        (hl.bLive _ (ht.bChunks c hc)) (hno c hc) hq' hin⟩
  have hBlt : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ B, InBlock b a n ∧ OtherBlk tb hc0 c0 cp0 b) →
      n < 2 ^ 64 ∧ NoWrap a n :=
    fun ⟨b, hb, hi, _⟩ ↦ ⟨hi.lt (hlmT b (hl.bLive b hb)).2.1 (hlmT b (hl.bLive b hb)).2.2.1,
      hi.noWrap (hlmT b (hl.bLive b hb)).2.1⟩
  -- The sources: as at the entry, live at the tasks' end, apart from the table's chunks.
  have hsrcB : ∀ q, SrcBytes tb.kind Q src q →
      K q ∧ InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧ ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q := by
    intro q hq
    obtain ⟨p, hp, c, hc, h | h | h⟩ := hq
    · exact hBin (hj.vecB p hp c hc) h
    · exact hBin (hj.srcB p hp c hc) h
    · exact hBin (hj.offsB p hp c hc) h
  have hsrcIn : ∀ q, SrcBytes tb.kind Q src q → ∃ b ∈ B, InRange b.1 b.2 q := by
    have hin : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64},
        (∃ b ∈ B, InBlock b a n ∧ OtherBlk tb hc0 c0 cp0 b) → InRange a n q → ∃ b ∈ B, InRange b.1 b.2 q :=
      fun ⟨b, hb, hi, _⟩ hq ↦ ⟨b, hb, inBlock_inRange hi (hlmT b (hl.bLive b hb)).2.1 hq⟩
    intro q hq
    obtain ⟨p, hp, c, hc, h | h | h⟩ := hq
    · exact hin (hj.vecB p hp c hc) h
    · exact hin (hj.srcB p hp c hc) h
    · exact hin (hj.offsB p hp c hc) h
  have hsrc : ∀ q, SrcBytes tb.kind Q src q → dP.get? q = m0.dmem.get? q ∧ InLive σT q := fun q hq ↦
    have hK := hsrcB q hq
    ⟨(hfix q hK.2.1 hK.2.2.1 (hnB q (hsrcIn q hq))).2.trans (hl.keep q hK.1).1, hK.2.1⟩
  have hsw' : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, SrcBytes tb.kind Q src (a + BitVec.ofNat 64 i)) →
      WordAt m0.dmem a n v → WordAt dP a n v := fun ha hv ↦ hv.of_agree fun i hi ↦ (hsrc _ (ha i hi)).1
  -- The tasks' block: live at the tasks' end, not the chunks' buffer nor an old chunk.
  have hcap0 : ∀ {t : Nat}, t < Q.idx Q.P 0 → hv.cap ≠ 0 := fun ht e ↦ by
    rw [e] at hnle; simp at hnle; omega
  have htb : ∀ q, InRegions (hv.block 32) q → InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧
      ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q := fun q hq ↦
    ⟨inLive_of_block hl.live hq, fun ⟨b, hb, hin⟩ ↦ (hl.keep q (hy.k_of_B (ht.bBuf b hb) hin)).2.2 hq,
      fun c hc hin ↦ (hl.keep q (hy.k_of_B (b := (cp0 c, tb.tab.cb)) (ht.bChunks c hc) hin)).2.2 hq⟩
  have htask : ∀ {t : Nat}, t < Q.idx Q.P 0 → ∀ {q : BitVec 64}, InRange hv.ptr (32 * hv.cap.toNat) q →
      InRegions (hv.block 32) q := fun {t} ht {q} hq ↦
    ⟨(hv.ptr, 32 * hv.cap.toNat), by simp only [VecHdr.block, hcap0 ht, ↓reduceIte, List.mem_singleton], hq⟩
  have htw : ∀ {t o v : Nat}, t < Q.idx Q.P 0 → o + 8 ≤ 32 →
      WordAt dT (hv.ptr + BitVec.ofNat 64 (32 * t + o)) 8 v →
      WordAt dP (hv.ptr + BitVec.ofNat 64 (32 * t + o)) 8 v := fun {t o v} ht ho hw ↦
    hw.of_agree fun i hi ↦ by
      have hq := htask ht (inRange_shift (o := 32 * t + o) (n := 8) (inRange_off0 hi (by decide))
        (by omega) (by omega))
      exact (hfix _ (htb _ hq).1 (htb _ hq).2.1 (hnT _ hq)).2
  -- The tasks' `Vec`'s words: as at the tasks' end.
  have hfw : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 88 → WordAt dT (slot F o) 8 v → WordAt dP (slot F o) 8 v :=
    fun {o v} ho1 ho2 hw ↦ (hs.word hF (by omega) hw).of_agree fun i hi ↦ hso _ fun hw' ↦ by
      rcases (hW _ hw').2 (hF.slot_low (by omega)) with h | h
      · exact not_frameW hF (by omega) (by omega) h
      · exact slot_not_wakeSt hF hsw (by omega) h
  -- The rows: in the table's chunks, live.
  have hpos0 : Q.tpos start 0 = start := by simp [Parts.tpos]
  have hposn : Q.tpos start (Q.idx Q.P 0) = E := Q.tpos_idx0 start Q.P (Nat.le_refl _)
  have hrowc : ∀ i, Q.tpos start 0 ≤ i → i < Q.tpos start (Q.idx Q.P 0) → i / 16384 < C := by
    intro i _ hi
    rw [hposn] at hi
    rw [hC]
    unfold chunksOf
    omega
  have hcb : tb.tab.cb = tb.kind.size * 16384 := tb.cb_eq
  have hchunk : ∀ c < C, (cp c, tb.kind.size * 16384) ∈ σ.live := fun c hc ↦ hcb ▸ hs.chunks c hc
  have hrowIn : ∀ i, Q.tpos start 0 ≤ i → i < Q.tpos start (Q.idx Q.P 0) →
      InBlock (cp (i / 16384), tb.kind.size * 16384) (rowAddr tb.kind cp i) tb.kind.size :=
    fun i h0 hi ↦ row_inBlock tb.kind cp i (hlaP.2.2 _ (hchunk _ (hrowc i h0 hi))).2.1
  -- No byte the job reads is a row's.
  have hnotrow : ∀ q, ((InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧ ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q) ∨
      InRange dp (8 * C) q ∨ low F S q) → ∀ c < C, ¬ InRange (cp c) tb.tab.cb q := by
    intro q hq c hc hin
    rcases hq with ⟨h1, h2, h3⟩ | h | h
    · by_cases hc0 : c0 ≤ c
      · exact h2 (hs.new c hc0 hc q hin h1)
      · have e : cp c = cp0 c := hs.old c (by simp only [RTabCtx]; omega)
        rw [e] at hin
        exact h3 c (by omega) hin
    · exact hd.noChunk q h c hc hin
    · exact (hs.rs.lowOk q h).2.2 ⟨_, hs.chunks c hc, hin⟩
  have hfrl : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 168 → InRange (slot F o) n q → low F S q :=
    fun hon hq ↦ hF.low_of_frame (frame_of_inRange hF (inRange_shift hq hon (by decide)))
  have hdlt : 8 * C < 2 ^ 64 := hd.lt
  -- The tasks, each its chunk's.
  have hent : ∀ {t : Nat}, t < Q.idx Q.P 0 →
      ∃ p c, p < Q.P ∧ c < Q.nc p ∧ t = Q.idx p c ∧ Q.task t = (p, c) := fun ht ↦ by
    obtain ⟨p, c, hp, hc, rfl⟩ := Q.idx_surj (show _ < Q.chunksBefore Q.P from ht)
    exact ⟨p, c, hp, hc, rfl, Q.task_idx hp hc⟩
  have hsfit : ∀ {p c : Nat}, p < Q.P → c < Q.nc p → tb.kind.size * Q.cl p c < 2 ^ 64 := fun hp hc ↦
    (hBlt (hj.srcB _ hp _ hc)).1
  have hofit : ∀ {p c : Nat}, p < Q.P → c < Q.nc p → 4 * Q.ol p < 2 ^ 64 := fun hp hc ↦
    (hBlt (hj.offsB _ hp _ hc)).1
  have hvb : ∀ {p c i : Nat}, p < Q.P → c < Q.nc p → i < 16 →
      SrcBytes tb.kind Q src (Q.vec p c + 8#64 + BitVec.ofNat 64 i) := fun hp hc hi ↦
    ⟨_, hp, _, hc, .inl (inRange_off0 hi (by decide))⟩
  have hsrw : ∀ {p c o i : Nat}, p < Q.P → c < Q.nc p → ∀ {j : Nat}, j < Q.cl p c → o + i < tb.kind.size →
      SrcBytes tb.kind Q src (src p c + BitVec.ofNat 64 (tb.kind.size * j) + BitVec.ofNat 64 o +
        BitVec.ofNat 64 i) := fun {p c o i} hp hc {j} hj hoi ↦ by
    refine ⟨_, hp, _, hc, .inr (.inl ?_)⟩
    rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]
    exact inRange_off0 (by have := row_off_lt hj hoi; omega) (hsfit hp hc)
  have henv : AppendEnvAt tb.kind (tblLayout F Q start hv.ptr dp C cp src bytes) dP := by
    refine
      { data := hpf.data
        tasks := hpf.tasks
        dst := by
          show WordAt dP (slot F 136 + 8#64) 8 (slot F 104).toNat
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slot_add_eq]
          exact hpf.dst
        tasksBuf := by
          show WordAt dP (slot F 56 + 8#64) 8 hv.ptr.toNat
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slot_add_eq]
          exact hfw (by omega) (by omega) hpfr
        tasksLen := by
          show WordAt dP (slot F 56 + 16#64) 8 (Q.idx Q.P 0)
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, slot_add_eq]
          exact hfw (by omega) (by omega) hnfr
        dstBuf := by
          show WordAt dP (slot F 104 + 8#64) 8 dp.toNat
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slot_add_eq]
          exact hpf.dptr
        dstLen := by
          show WordAt dP (slot F 104 + 16#64) 8 C
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, slot_add_eq]
          exact hpf.dlen
        chunk := fun c hc ↦ (hd.copied c hc).of_agree fun i hi ↦
          have hin : InRange dp (8 * C) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i) :=
            inRange_shift (o := 8 * c) (n := 8) (inRange_off0 hi (by decide))
              (by have hc' : c < C := hc; omega) hdlt
          hP _ (hd.live _ hin) (hnD _ hin)
        taskChunk := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨e0, -, -, -⟩ := hdone p c hc (.inl hp)
          simp only [tblLayout, AppendLayout.te, htk]
          have := htw (o := 0) ht (by omega) (by rwa [Nat.add_zero])
          rwa [Nat.add_zero] at this
        taskOffs := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, e8, -, -⟩ := hdone p c hc (.inl hp)
          simp only [tblLayout, AppendLayout.te, htk]
          rw [add8_eq]
          exact htw ht (by omega) e8
        taskM := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          obtain ⟨-, -, e16, -⟩ := hdone p c hc (.inl hp)
          simp only [tblLayout, AppendLayout.te, htk]
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
          exact htw ht (by omega) e16
        taskPos := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, -⟩ := hent ht
          obtain ⟨-, -, -, e24⟩ := hdone p c hc (.inl hp)
          simp only [tblLayout, AppendLayout.te]
          rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_ofNat_add_ofNat,
            Q.tpos_idx start hp (Nat.le_of_lt hc)]
          exact htw ht (by omega) e24
        srcBuf := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [tblLayout, htk]
          exact hsw' (fun i hi ↦ hvb hp hc (by omega)) (hj.srcW _ hp _ hc)
        srcLen := fun t ht ↦ by
          obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
          simp only [tblLayout, htk, Q.tlen_idx hp hc]
          refine hsw' (fun i hi ↦ ?_) ((hy.parts).cl _ hp _ hc)
          rw [add16_eq, add_ofNat_add_ofNat]
          exact hvb hp hc (by omega)
        rows := fun t ht j hj' ↦ ?_ }
    obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, AppendLayout.srcRow, htk, Q.tlen_idx hp hc, Q.tpos_idx start hp (Nat.le_of_lt hc)] at hj' ⊢
    obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := hj.rows _ hp _ hc j hj'
    refine ⟨pc, br, off, hsw' (fun i hi ↦ hsrw hp hc hj' (by have := tb.kind_pc; omega)) hpc,
      hsw' (fun i hi ↦ hsrw hp hc hj' (by have := tb.kind_br; omega)) hbr, hlt,
      hsw' (fun i hi ↦ ⟨_, hp, _, hc, .inr (.inr ?_)⟩) hoff, fun b hb' ↦ ?_⟩
    · rw [add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (hofit hp hc)
    · rw [hb b hb']
      have hq := hsrw hp hc hj' (o := b) (i := 0) (by have : b < tb.kind.size := hb'; omega)
      rw [add_ofNat_zero] at hq
      rw [(hsrc _ hq).1]
  have hS : ∀ q, SrcBytes tb.kind Q src q → InLive σ q := fun q hq ↦
    (hfix q (hsrc q hq).2 (hsrcB q hq).2.2.1 (hnB q (hsrcIn q hq))).1
  have hfit : ∀ {o n : Nat}, o + n ≤ 176 → o < 176 → NoWrap (slot F o) n := fun {o n} h h' ↦ by
    unfold NoWrap
    rw [hF.slot_toNat (by omega)]
    have := hF.hi
    omega
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  have hrowLive : ∀ i, Q.tpos start 0 ≤ i → i < Q.tpos start (Q.idx Q.P 0) → ∀ q,
      rowReg tb.kind cp i q → InRange (cp (i / 16384)) tb.tab.cb q := fun i h0 hi q hq ↦
    hcb ▸ inBlock_inRange (hrowIn i h0 hi) (hlaP.2.2 _ (hchunk _ (hrowc i h0 hi))).2.1 hq
  have hte : ∀ {t o : Nat}, t < Q.idx Q.P 0 → o + 8 ≤ 32 → ∀ {q : BitVec 64},
      InRange (hv.ptr + BitVec.ofNat 64 (32 * t + o)) 8 q →
      (InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧ ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q) :=
    fun {t o} ht ho {q} hq ↦ htb q (htask ht (inRange_shift hq (by omega) (by omega)))
  refine ⟨henv, fun i h0 hi ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · exact (hrowIn i h0 hi).mapped (hlaP.2.2 _ (hchunk _ (hrowc i h0 hi))).1
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, htk, Q.tlen_idx hp hc]
    intro i hi
    exact (hS _ ⟨_, hp, _, hc, .inr (.inl (inRange_off0 hi (hsfit hp hc)))⟩).mapped hlaP
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, Q.tlen_idx hp hc]
    exact hsfit hp hc
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, htk]
    exact hofit hp hc
  · refine ⟨hfit (by omega) (by omega), hfit (by omega) (by omega), ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun c hc ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun i h0 hi ↦ ?_, hrowc, ?_⟩
    · show NoWrap (slot F 56 + 8#64) 16
      rw [e8, slot_add_eq]
      exact hfit (by omega) (by omega)
    · show NoWrap (slot F 104 + 8#64) 16
      rw [e8, slot_add_eq]
      exact hfit (by omega) (by omega)
    · exact (block_slot hl.live (show t < hv.cap.toNat by have : t < Q.idx Q.P 0 := ht; omega)).2.1
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      simp only [tblLayout, htk]
      exact (hBlt (hj.vecB _ hp _ hc)).2
    · have hc' : c < C := hc
      have hw : dp.toNat + 8 * C ≤ 2 ^ 64 := hd.nw
      show (dp + BitVec.ofNat 64 (8 * c)).toNat + 8 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      simp only [tblLayout, htk, Q.tlen_idx hp hc]
      exact (hBlt (hj.srcB _ hp _ hc)).2
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      simp only [tblLayout, htk]
      exact (hBlt (hj.offsB _ hp _ hc)).2
    · exact (hrowIn i h0 hi).noWrap (hlaP.2.2 _ (hchunk _ (hrowc i h0 hi))).2.1
    · show Q.tpos start (Q.idx Q.P 0) < 2 ^ 64
      rw [hposn]
      exact hEn
  · intro q hq i h0 hi hr
    have hin := hrowLive i h0 hi q hr
    refine hnotrow q ?_ _ (hrowc i h0 hi) hin
    have hsF : SrcBytes tb.kind Q src q → (InLive σT q ∧ ¬ InRegions (hc0.block 24) q ∧
        ∀ c < c0, ¬ InRange (cp0 c) tb.tab.cb q) ∨ InRange dp (8 * C) q ∨ low F S q :=
      fun h ↦ .inl (hsrcB q h).2
    rcases hq with ⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩
    · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
      · exact .inr (.inr (hfrl (o := 96) (by omega) hqa))
      · exact .inr (.inr (hfrl (o := 136) (by omega) hqa))
      · have h' : InRange (slot F 136 + 8#64) 8 q := hqa
        rw [e8, slot_add_eq] at h'
        exact .inr (.inr (hfrl (by omega) h'))
      · have h' : InRange (slot F 56 + 8#64) 8 q := hqa
        rw [e8, slot_add_eq] at h'
        exact .inr (.inr (hfrl (by omega) h'))
      · have h' : InRange (slot F 56 + 16#64) 8 q := hqa
        rw [e16, slot_add_eq] at h'
        exact .inr (.inr (hfrl (by omega) h'))
      · have h' : InRange (slot F 104 + 8#64) 8 q := hqa
        rw [e8, slot_add_eq] at h'
        exact .inr (.inr (hfrl (by omega) h'))
      · have h' : InRange (slot F 104 + 16#64) 8 q := hqa
        rw [e16, slot_add_eq] at h'
        exact .inr (.inr (hfrl (by omega) h'))
      · have hc' : c < C := hc
        exact .inr (.inl (inRange_shift (o := 8 * c) (n := 8) hqa (by omega) hdlt))
      · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c + 0)) 8 q := by
            rw [Nat.add_zero]; exact hqa
          exact .inl (hte ht (by omega) h')
        · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 8#64) 8 q := hqa
          rw [add8_eq] at h'
          exact .inl (hte ht (by omega) h')
        · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 16#64) 8 q := hqa
          rw [e16, add_ofNat_add_ofNat] at h'
          exact .inl (hte ht (by omega) h')
        · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 24#64) 8 q := hqa
          rw [e24, add_ofNat_add_ofNat] at h'
          exact .inl (hte ht (by omega) h')
        · simp only [tblLayout, htk] at hqa
          refine hsF ⟨p, hp, c, hc, .inl (inRange_shift (o := 0) (by rwa [add_ofNat_zero]) (by omega)
            (by decide))⟩
        · simp only [tblLayout, htk] at hqa
          rw [add16_eq] at hqa
          exact hsF ⟨p, hp, c, hc, .inl (inRange_shift hqa (by omega) (by decide))⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      simp only [tblLayout, htk, Q.tlen_idx hp hc] at hq
      exact hsF ⟨p, hp, c, hc, .inr (.inl hq)⟩
    · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
      simp only [tblLayout, htk] at hq
      exact hsF ⟨p, hp, c, hc, .inr (.inr hq)⟩

end


section
variable [Host]

/-- **`drain`'s call for table `tb`'s job, its invariant discharged**: `table_drain` with the job's
layout `tblLayout`, its invariant from the tasks' end, the copy and the publication
(`table_appendInv`). -/
theorem job_drain (tb : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat}
    {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
    {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    (hy : THyp tb.H S m0 F K Z B Q start) (ht : RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0)
    (hj : JobSrc tb m0 B Q start hc0 c0 cp0 src bytes) {σT : RtState} {hv : VecHdr} {dT : DataMem}
    (hl : LoopRt rt S m0 σL dS F K Z B σT hv dT)
    (hfr : WordAt dT (slot F 64) 8 hv.ptr.toNat ∧ WordAt dT (slot F 72) 8 (Q.idx Q.P 0) ∧
      Q.idx Q.P 0 ≤ hv.cap.toNat)
    (hdone : DoneAt dT hv.ptr Q start Q.P 0)
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dC : DataMem}
    (hs : AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT dT hc0) σ hc cp
      (chunksOf (start + Q.rowsBefore Q.P 0)) (chunksOf (start + Q.rowsBefore Q.P 0)) dC)
    (hdst : DstAt tb σ dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp dC)
    (hdO : ∀ q, InRange dp (8 * chunksOf (start + Q.rowsBefore Q.P 0)) q →
      ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q))
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {p wp : BitVec 64} {T w0 : Nat}
    (hr : RowsApart tb.kind cp (Q.tpos start (Q.idx Q.P 0)) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob tb.kind (slot F 96) tb.vt (Q.idx Q.P 0)) cell
      (AppendInv tb.kind (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes))
      ((tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind)
      (fun _ _ ↦ True) (appendEff tb.kind cp bytes (Q.tpos start) Q.tlen (Q.idx Q.P 0)) Eq (fun _ ↦ []))
    (hsw : Sw ≤ S)
    (hoff : ∀ q, pubW tb F Sw tls p wp T dC q → (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
      (low F S q → frameW tb F q ∨ wakeSt F Sw q))
    {st : MachineState}
    (h : PCall tb kp Sd rt σ F tls cell (Q.idx Q.P 0) (chunksOf (start + Q.rowsBefore Q.P 0)) dp p wp T w0 Sw dC st)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoffRt : ∀ q, (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind q ∨
      scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q →
      ¬ (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes).J tb.kind q)
    (hcg : CellsGot T tbs off) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + tb.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost tb.kind cp bytes (Q.tpos start) (Q.idx Q.P 0) Sd σ T lines st.data st'.data) ∨
      AtStop st') st :=
  table_drain tb hd (L := tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes)
    (Q.tpos_consecutive start) hr hjob rfl rfl h
    (table_appendInv tb hy ht hj hl hfr hdone hs hdst hdO hoff hsw h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.1.2.1
      h.2.2.2.2.2.2.1)
    htls hoffRt hJ hcg

end

/-! ## The dispatch -/

/-- The tables whose dispatch `table_dispatch` proves: the `MUL`, `SET`, `DEREF` and `JUMP` tables'
resize, copy and publication are the `SET` table's code (`Tbl.Std`). -/
theorem Tbl.rszOk : ∀ tb : Tbl, tb.Std → tb.tab.RszOk
  | .mul, _ => mulTab_rszOk | .set, _ => setTab_rszOk | .deref, _ => derefTab_rszOk
  | .jump, _ => jumpTab_rszOk | .xor, h | .kec, h => by simp [Tbl.Std] at h

theorem Tbl.copyOk : ∀ tb : Tbl, tb.Std → tb.tab.CopyOk
  | .mul, _ => mulTab_copyOk | .set, _ => setTab_copyOk | .deref, _ => derefTab_copyOk
  | .jump, _ => jumpTab_copyOk | .xor, h | .kec, h => by simp [Tbl.Std] at h

/-- The resize's state at the context with another TLS word (`KECCAK`'s). -/
theorem AState.ofTls [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64}
    {j len : Nat} {d : DataMem} {v : BitVec 64} (h : AState rt S m0 K (X.withTls v) σ hc cp j len d) :
    AState rt S m0 K X σ hc cp j len d :=
  ⟨h.rs, h.frame, h.vec, h.len, h.capC, h.jle, h.cap63, h.live, h.old, h.ptrs, h.fresh, h.chunks,
    h.fixed, h.new, h.blk, h.ownR, h.growR, h.same, h.sep, h.ents⟩

/-- The table's resize and copy segments, placed. -/
theorem Tbl.tab_at [Host] (tb : Tbl) {K : Nat} (hp : Placed code K) : ∃ k k1 k2 k3, tb.tab.At k k1 k2 k3 := by
  cases tb
  exacts [⟨_, _, _, _, xorTab_at hp⟩, ⟨_, _, _, _, mulTab_at hp⟩, ⟨_, _, _, _, setTab_at hp⟩,
    ⟨_, _, _, _, derefTab_at hp⟩, ⟨_, _, _, _, jumpTab_at hp⟩, ⟨_, _, _, _, kecTab_at hp⟩]

section
variable [Host]

/-- The tasks' `Vec`'s words in the frame: capacity, pointer, the `n` tasks. -/
def TasksAt (F : BitVec 64) (hv : VecHdr) (n : Nat) (d : DataMem) : Prop :=
  WordAt d (slot F 56) 8 hv.cap.toNat ∧ WordAt d (slot F 64) 8 hv.ptr.toNat ∧ WordAt d (slot F 72) 8 n

/-- What a table's dispatch leaves for what follows `drain` or the inline path: the tasks' end
(`LoopRt` at `σT`, memory `dT`, the tasks' `Vec` `hv`, its frame's words `TFrame`), the resize's and
the copy's state (`AState` at `σ`, memory `dC`, the chunks' `Vec` `hc`, chunk `c` at `cp c`), `dst` at
`dp` (`DstAt`), and the tasks' `Vec`'s words in memory `d`. -/
structure DState (tb : Tbl) (rt : Runtime) (S : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z Kr : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64)
    (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) (σT : RtState) (hv : VecHdr) (dT : DataMem)
    (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dC d : DataMem) : Prop where
  loop : LoopRt rt S m0 σL dS F K Z B σT hv dT
  tfr : ∃ m : MachineData, m.dmem = dT ∧
    TFrame tb Q F tls sf hv (Q.idx Q.P 0) (start + Q.rowsBefore Q.P 0) m
  done : DoneAt dT hv.ptr Q start Q.P 0
  ast : AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT dT hc0) σ hc cp
    (chunksOf (start + Q.rowsBefore Q.P 0)) (chunksOf (start + Q.rowsBefore Q.P 0)) dC
  dst : DstAt tb σ dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp dC
  tasks : TasksAt F hv (Q.idx Q.P 0) d
  le : Q.idx Q.P 0 ≤ hv.cap.toNat
  dstF : ∀ q, InRange dp (8 * chunksOf (start + Q.rowsBefore Q.P 0)) q →
    σT.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (hc0.block 24) q
  dstOk : ∀ q, InRange dp (8 * chunksOf (start + Q.rowsBefore Q.P 0)) q → ¬ InRegions (hc.block 24) q ∧
    ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q)
  dstLive : chunksOf (start + Q.rowsBefore Q.P 0) ≠ 0 → (dp, 8 * chunksOf (start + Q.rowsBefore Q.P 0)) ∈ σ.live

/-- **Where table `tb`'s dispatch ends**, from the entry `m0`: `drain`'s call (`PCall`), the pool
between two dispatches at the publication's entry (`PoolAt`), `KECCAK`'s R13 `CLOSED`, the job's
invariant (`AppendInv`) for its layout `tblLayout`, the publication's writes (`pubW`) below
`F + 168` in its frame words and the futex wake's stack only, what the dispatch leaves (`DState`); or
the inline path (`PInline`) with the job's invariant and what the dispatch leaves; or a stop. -/
def DEnd (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (m0 : MachineData) (σL : RtState) (dS : DataMem) (F : BitVec 64)
    (K Z Kr : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (tls sf : BitVec 64)
    (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) (src : Nat → Nat → BitVec 64)
    (bytes : Nat → Nat → UInt8) (cell : BitVec 64) (T w0 : Nat) (st : MachineState) : Prop :=
  (∃ σT hv dT σ hc cp dp p wp dC, PCall tb (K0 + tb.pOff) Sd rt σ F tls cell (Q.idx Q.P 0)
      (chunksOf (start + Q.rowsBefore Q.P 0)) dp p wp T w0 Sw dC st ∧ 2 ≤ T ∧ PoolAt p wp T dC ∧
    (tb = .kec → reg st.data .r13 = BitVec.ofNat 64 closedBit) ∧
    AppendInv tb.kind (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes)
      st.data.dmem ∧
    (∀ q, pubW tb F Sw tls p wp T dC q → low F S q → frameW tb F q ∨ wakeSt F Sw q) ∧
    DState tb rt S m0 σL dS F K Z Kr B Q start tls sf c0 cp0 hc0 σT hv dT σ hc cp dp dC st.data.dmem) ∨
  (∃ σT hv dT σ hc cp dp dC, PInline tb F tls (Q.idx Q.P 0) (chunksOf (start + Q.rowsBefore Q.P 0)) dp T dC st ∧
    AppendInv tb.kind (tblLayout F Q start hv.ptr dp (chunksOf (start + Q.rowsBefore Q.P 0)) cp src bytes)
      st.data.dmem ∧
    DState tb rt S m0 σL dS F K Z Kr B Q start tls sf c0 cp0 hc0 σT hv dT σ hc cp dp dC st.data.dmem) ∨
  AtStop st

omit [Host] in
/-- The tasks' `Vec`'s words survive the publication. -/
theorem TasksAt.of_pub {tb : Tbl} {S Sw : Nat} {F : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S)
    {hv : VecHdr} {n : Nat} {d d' : DataMem} {W : BitVec 64 → Prop} (h : TasksAt F hv n d)
    (hW : ∀ q, W q → low F S q → frameW tb F q ∨ wakeSt F Sw q) (hso : SameOutside d d' W) :
    TasksAt F hv n d' := by
  have hk : ∀ {o v : Nat}, 56 ≤ o → o ≤ 72 → WordAt d (slot F o) 8 v → WordAt d' (slot F o) 8 v :=
    fun {o v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ hso _ fun hq ↦ by
      rcases hW _ hq (hF.slot_low (by omega)) with h | h
      · exact not_frameW hF (by omega) (by omega) h
      · exact slot_not_wakeSt hF hsw (by omega) h
  exact ⟨hk (by omega) (by omega) h.1, hk (by omega) (by omega) h.2.1, hk (by omega) (by omega) h.2.2⟩

/-- **Table `tb`'s dispatch, from its entry to `drain`'s call** (all but `XOR`): from the dispatch's
entry (`TEntry`), under `grow_one`'s, `malloc`'s, `do_reserve_and_handle`'s and the futex wake's
contracts, the tasks (`tasks_spec`), the resize (`tend_rstart`, `resize_spec`; `kresize_spec`), the
chunks' pointers (`copy_spec`, `kcopy_spec`, or none with no rows) and the
publication (`publish_at`) reach `drain`'s call with the job's invariant (`table_appendInv`), or the
inline path, or a stop (`DEnd`). The pool's memory `Kp` is kept by the dispatch, live at its start
`σL` and in none of the blocks `B`: the tasks keep it, and the resize and the copy keep every block
live at the tasks' end but the old buffer (`AState.fixed`). -/
theorem table_dispatch (tb : Tbl) (htb : tb ≠ .xor) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime}
    {S Sw Sd : Nat}
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    {m0 : MachineData} {F : BitVec 64} {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    {Q : Parts} {start : Nat} {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
    {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {cell : BitVec 64} {T w0 : Nat}
    {σE σL : RtState} (hy : THyp tb.H S m0 F K Z B Q start)
    (ht : RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0)
    (hj : JobSrc tb m0 B Q start hc0 c0 cp0 src bytes) {Kp : BitVec 64 → Prop}
    (he : PubEntry tb S Sw Sd F tls cell T w0 σE Kr Kp m0.dmem)
    (hKp : ∀ q, Kp q → K q ∧ InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)
    {st : MachineState} (h : TEntry tb (K0 + tb.tOff) rt S m0 σL F K Z B Q start tls sf st) :
    Eventually (step1 Host.exe)
      (DEnd tb K0 rt S Sw Sd m0 σL st.data.dmem F K Z Kr B Q start tls sf c0 cp0 hc0 src bytes cell T w0) st := by
  have hp := tb.tseg_placed hcode
  obtain ⟨ks, k1, k2, k3, hps, hp1, hp2, hp3⟩ := tb.tab_at hcode
  have hpp := Tbl.pseg_placed tb hcode
  have hpw := Tbl.wseg_placed tb hcode
  set C := chunksOf (start + Q.rowsBefore Q.P 0) with hC
  refine Eventually.bind (tasks_spec tb htb hp hy hgrow h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inr (.inr h1))
  obtain ⟨σT, hv, hl, hfr, hdone, hry, hrx, hri, hrs⟩ := tend_rstart tb hp hps hy ht h1
  have hfr3 : WordAt st1.data.dmem (slot F 64) 8 hv.ptr.toNat ∧
      WordAt st1.data.dmem (slot F 72) 8 (Q.idx Q.P 0) ∧ Q.idx Q.P 0 ≤ hv.cap.toNat :=
    ⟨hfr.ptr, hfr.wn, hfr.le⟩
  have htT : TasksAt F hv (Q.idx Q.P 0) st1.data.dmem := ⟨hfr.cap, hfr.ptr, hfr.wn⟩
  -- From the job's start, with the resize's state and `dst`.
  have fin : ∀ {st3 : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64},
      AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT st1.data.dmem hc0) σ hc cp
        C C st3.data.dmem →
      DstAt tb σ dp C cp st3.data.dmem →
      (∀ q, InRange dp (8 * C) q → σT.own q ∨ (m0.dmem.get? q).isNone ∨ InRegions (hc0.block 24) q) →
      (∀ q, InRange dp (8 * C) q → ¬ InRegions (hc.block 24) q ∧
        ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q)) → (C ≠ 0 → (dp, 8 * C) ∈ σ.live) →
      PStart tb (K0 + tb.pOff) F tls (Q.idx Q.P 0) C dp st3.data.dmem st3 →
      Eventually (step1 Host.exe)
        (DEnd tb K0 rt S Sw Sd m0 σL st.data.dmem F K Z Kr B Q start tls sf c0 cp0 hc0 src bytes cell T w0) st3 := by
    intro st3 σ hc cp dp hs hd hdF hdO hdL hst
    have ht3 : TasksAt F hv (Q.idx Q.P 0) st3.data.dmem :=
      ⟨hs.word hy.frame (by omega) hfr.cap, hs.word hy.frame (by omega) hfr.ptr,
        hs.word hy.frame (by omega) hfr.wn⟩
    have hdO' : ∀ q, InRange dp (8 * C) q → ¬ (InLive σT q ∧ ¬ InRegions (hc0.block 24) q) :=
      fun q hq ↦ (hdO q hq).2
    -- The pool's memory at the copy's end: as at the entry, live.
    have hkp3 : ∀ q, Kp q → st3.data.dmem.get? q = m0.dmem.get? q ∧ InLive σ q ∧ ¬ low F S q := fun q hq ↦ by
      obtain ⟨hK, hL, hn⟩ := hKp q hq
      obtain ⟨h1, -, h3⟩ := hs.fixed q (hL.mono hl.liveL) fun ⟨b, hb, hin⟩ ↦ hn b (ht.bBuf b hb) hin
      exact ⟨h3.trans (hl.keep q hK).1, h1, hy.keepLow q hK⟩
    refine Eventually.mono (publish_at tb htb hpp hpw hry he hwake hs.rs hkp3 hst) fun st' h' ↦ ?_
    rcases h' with ⟨p, wp, hT2, hoff, hpc, hpA, hk13⟩ | hin
    · have hW : ∀ q, pubW tb F Sw tls p wp T st3.data.dmem q →
          (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
            (low F S q → frameW tb F q ∨ wakeSt F Sw q) := fun q hq ↦
        ⟨(hoff q hq).1.imp_right fun h ↦ (hKp q h).2, (hoff q hq).2⟩
      exact .inl ⟨σT, hv, st1.data.dmem, σ, hc, cp, dp, p, wp, _, hpc, hT2, hpA, hk13,
        table_appendInv tb hy ht hj hl hfr3 hdone hs hd hdO' hW he.sw hpc.2.2.2.2.2.2.2.2.2.1 hpc.2.2.2.2.2.1.2.1
          hpc.2.2.2.2.2.2.1, fun q hq ↦ (hoff q hq).2,
        ⟨hl, ⟨_, rfl, hfr⟩, hdone, hs, hd,
          ht3.of_pub hy.frame he.sw (fun q hq ↦ (hoff q hq).2) hpc.2.2.2.2.2.2.2.2.2.1, hfr.le, hdF, hdO, hdL⟩⟩
    · -- The inline path: the publication wrote only its frame words and `IN_TASK`.
      have hW : ∀ q, (frameW tb F q ∨ InRange tls 1 q ∨ False) →
          (¬ InLive σ q ∨ (InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q)) ∧
            (low F S q → frameW tb F q ∨ wakeSt F Sw q) := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact ⟨.inl (hs.rs.lowOk q (frameW_low hy.frame hq)).2.2, fun _ ↦ .inl hq⟩
        · exact ⟨.inl (hs.rs.keep q (he.pubK q (.inr (.inl hq)))).2.2.2,
            fun hlq ↦ absurd hlq (hry.keepLow _ (he.pubK _ (.inr (.inl hq))))⟩
        · exact hq.elim
      refine .inr (.inl ⟨σT, hv, st1.data.dmem, σ, hc, cp, dp, _, hin,
        table_appendInv tb hy ht hj hl hfr3 hdone hs hd hdO' hW he.sw hin.2.2.1.2.2.2.2.2
          (LiveApart.of_kept hs.rs.rt.2.1 hin.2.2.1.2.2.2.2.1) hin.2.2.1.2.2.1,
        hl, ⟨_, rfl, hfr⟩, hdone, hs, hd, ?_, hfr.le, hdF, hdO, hdL⟩)
      refine ht3.of_pub (tb := tb) (W := fun q ↦ frameW tb F q ∨ InRange tls 1 q ∨ False) hy.frame he.sw
        (fun q hq hlq ↦ ?_) hin.2.2.1.2.2.2.2.2
      rcases hq with hq | hq | hq
      · exact .inl hq
      · exact absurd hlq (hry.keepLow _ (he.pubK _ (.inr (.inl hq))))
      · exact hq.elim
  have hpcJ : ∀ {st3 : MachineState}, st3.pc = Host.addrOf (ks + tb.tab.iJob) →
      st3.pc = Host.addrOf (K0 + tb.pOff + 0) := fun h3 ↦ by
    obtain ⟨l, hl1, hl2⟩ := Tbl.job_at tb
    exact h3.trans ((hps.label hl1).symm.trans (hpp.label hl2))
  have hwn : ∀ {d : DataMem} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {X : RCtx},
      X.F = F → X.d0 = st1.data.dmem → AState rt S m0 Kr X σ hc cp j len d →
      WordAt d (slot F 72) 8 (Q.idx Q.P 0) ∧ WordAt d (slot F 8) 8 tls.toNat := fun hF hd hs ↦ by
    subst hF
    exact ⟨hs.word hy.frame (by omega) (hd ▸ hfr.wn), hs.word hy.frame (by omega) (hd ▸ hfr.wtls)⟩
  rcases tb.std_or_kec htb with hstd | rfl
  · refine Eventually.bind (resize_spec (tb.rszOk hstd) hps hp1 hp2 hmal hres hry hrx hri hrs) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2 | h2
    · refine Eventually.bind (copy_spec (tb.copyOk hstd) hps hp3 hmal hry h2) fun st3 h3 ↦ ?_
      rcases h3 with ⟨p, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, -, hr12, -⟩ | h3
      · have hC64 : C < 2 ^ 64 := by
          have := hc.cap.isLt
          have : C ≤ hc.cap.toNat := hcs.ast.capC
          omega
        exact fin hcs.ast (hcs.dstAt rfl) (fun q hq ↦ hcs.dstFresh hq)
          (fun q hq ↦ hcs.dstOk q hq) (fun _ ↦ hcs.dst)
          ⟨hpcJ hpc, hrsp, hdf, hstd.itAt hr12, hstd.rC ▸ hr13, hC64, hrax, rfl, (hwn rfl rfl hcs.ast).1⟩
      · exact .done _ (.inr (.inr h3))
    · obtain ⟨hpc, hC0, σ, hc, cp, hs, hrsp, hdf, hrax, hr13, hr12⟩ := h2
      have hC0' : C = 0 := hC0
      have hs' : AState rt S m0 Kr (RTabCtx tb F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT st1.data.dmem hc0)
          σ hc cp C C st2.data.dmem := by
        rw [hC0']
        exact hs
      have hd : DstAt tb σ (BitVec.ofNat 64 8) C cp st2.data.dmem := by
        rw [hC0']
        exact DstAt.zero (tb := tb)
      exact fin hs' hd (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega))
        (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega)) (fun h ↦ absurd hC0' h) ⟨hpcJ hpc, hrsp, hdf, hstd.itAt hr12, by rw [hstd.rC, hC0']; exact hr13, by omega, hrax,
        rfl, (hwn rfl rfl hs).1⟩
    · exact .done _ (.inr (.inr h2))
  · -- `KECCAK`: its resize and copy, `2^63` as the context's TLS word.
    refine Eventually.bind (kresize_spec hps hp1 hp2 hmal hres hry hrx hri hrs) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2 | h2
    · refine Eventually.bind (kcopy_spec hps hp3 hmal ?hy h2) fun st3 h3 ↦ ?_
      case hy => exact hry
      rcases h3 with ⟨p, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hrbx, -, -, -⟩ | h3
      · have hC64 : C < 2 ^ 64 := by
          have := hc.cap.isLt
          have : C ≤ hc.cap.toNat := hcs.ast.capC
          omega
        have hw := hwn rfl rfl hcs.ast
        exact fin hcs.ast.ofTls (hcs.dstAt rfl) (fun q hq ↦ hcs.dstFresh hq)
          (fun q hq ↦ hcs.dstOk q hq) (fun _ ↦ hcs.dst)
          ⟨hpcJ hpc, hrsp, hdf, ItAt.kec hw.2, hrbx, hC64, hrax, rfl, hw.1⟩
      · exact .done _ (.inr (.inr h3))
    · obtain ⟨hpc, hC0, σ, hc, cp, hs, hrsp, hdf, hrax, hrbx, -⟩ := h2
      have hC0' : C = 0 := hC0
      have hs' : AState rt S m0 Kr (RTabCtx .kec F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σT st1.data.dmem hc0)
          σ hc cp C C st2.data.dmem := by
        rw [hC0']
        exact hs.ofTls
      have hd : DstAt .kec σ (BitVec.ofNat 64 8) C cp st2.data.dmem := by
        rw [hC0']
        exact DstAt.zero (tb := .kec)
      have hw := hwn rfl rfl hs
      exact fin hs' hd (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega))
        (fun q hq ↦ absurd hq (by rw [hC0']; unfold InRange; omega)) (fun h ↦ absurd hC0' h) ⟨hpcJ hpc, hrsp, hdf, ItAt.kec hw.2, by rw [hC0']; exact hrbx, by omega, hrax,
        rfl, hw.1⟩
    · exact .done _ (.inr (.inr h2))

/-- **A table's dispatch**, as the whole `RowSet::append` uses it: `table_dispatch`'s statement for
table `tb`. -/
def TableDispatch (tb : Tbl) : Prop :=
  ∀ {K0 : Nat}, Placed code K0 → ∀ {rt : Runtime} {S Sw Sd : Nat},
    GrowOneSpecFor eventGrowOneSym 32 8 rt S → MallocSpec rt S →
    ReserveSpecFor coreReserveSym 24 8 true rt S → FutexWakeSpec Sw →
    ∀ {m0 : MachineData} {F : BitVec 64} {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
      {Q : Parts} {start : Nat} {tls sf : BitVec 64} {c0 : Nat} {cp0 : Nat → BitVec 64} {hc0 : VecHdr}
      {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {cell : BitVec 64} {T w0 : Nat}
      {σE σL : RtState}, THyp tb.H S m0 F K Z B Q start →
      RTab tb m0 Kr Z B start (sf + BitVec.ofNat 64 tb.H) c0 cp0 hc0 →
      JobSrc tb m0 B Q start hc0 c0 cp0 src bytes → ∀ {Kp : BitVec 64 → Prop},
      PubEntry tb S Sw Sd F tls cell T w0 σE Kr Kp m0.dmem →
      (∀ q, Kp q → K q ∧ InLive σL q ∧ ∀ b ∈ B, ¬ InRange b.1 b.2 q) →
      ∀ {st : MachineState}, TEntry tb (K0 + tb.tOff) rt S m0 σL F K Z B Q start tls sf st →
        Eventually (step1 Host.exe)
          (DEnd tb K0 rt S Sw Sd m0 σL st.data.dmem F K Z Kr B Q start tls sf c0 cp0 hc0 src bytes cell T w0) st

theorem mul_dispatch : TableDispatch .mul := fun hc ↦ table_dispatch .mul (by decide) hc
theorem set_dispatch : TableDispatch .set := fun hc ↦ table_dispatch .set (by decide) hc
theorem deref_dispatch : TableDispatch .deref := fun hc ↦ table_dispatch .deref (by decide) hc
theorem jump_dispatch : TableDispatch .jump := fun hc ↦ table_dispatch .jump (by decide) hc
theorem kec_dispatch : TableDispatch .kec := fun hc ↦ table_dispatch .kec (by decide) hc

end

end

end ProverX64V3Clmul.Trace.Append
