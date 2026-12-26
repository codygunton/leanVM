module

public import ProverX64V3Clmul.Trace.Append.Links

/-!
# `RowSet::append`: the appended rows, carried (x86-64)

A table's run writes its own bytes (`Tbl.Own`), the call's stack, `IN_TASK`, the pool's memory and
memory the runtime hands out. So the other tables' bytes (`AOff`) stay:

- `AppendPre.todo0`: at the run's start every table's bytes are the entry's (`Todo`);
- `tabSt_move`: a table's state (`TabSt`, `TabStep`) across a change of memory in the appended rows
  and in bytes that are not `AOff` (`drain`'s run and the join, or the inline path);
- `AppendPre.appended_step`: the step after a table's join, which sets the lengths and frees `dst`
  and the tasks, takes what `n` tables have appended (`Appended`) to what `n + 1` have;
- `link_next`: from a table's join's end to the next table's dispatch, with both.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-! ## The bytes -/

theorem Tbl.cb_pos (tb : Tbl) : 0 < tb.tab.cb := by
  rw [tb.cb_eq]; cases tb <;> decide

theorem Tbl.cb_lt (tb : Tbl) : tb.tab.cb < 2 ^ 64 := by
  rw [tb.cb_eq]; cases tb <;> decide

/-- A `Vec`'s block holds a byte. -/
theorem block_pos {h : VecHdr} {b : BitVec 64 × Nat} (hb : b ∈ h.block 24) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · next h0 =>
    have hc : h.cap.toNat ≠ 0 := fun e ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [List.mem_singleton.mp hb]
    show 0 < 24 * h.cap.toNat
    omega

theorem inRange_base {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  simp [InRange, h]

/-- The byte `b` of the table's row `i` is in chunk `i / 2^14`. -/
theorem row_chunk (tb : Tbl) (cp : Nat → BitVec 64) {i b E : Nat} (hi : i < E) (hb : b < tb.kind.size) :
    i / 16384 < chunksOf E ∧
      InRange (cp (i / 16384)) tb.tab.cb (rowAddr tb.kind cp i + BitVec.ofNat 64 b) := by
  refine ⟨by unfold chunksOf; omega, ?_⟩
  unfold rowAddr
  rw [add_ofNat_add_ofNat]
  refine inRange_off0 ?_ tb.cb_lt
  rw [tb.cb_eq]
  exact row_off_lt (Nat.mod_lt i (by decide)) hb

/-- An entry's byte is the table's. -/
theorem Tbl.Own.ent {tb : Tbl} {sf : BitVec 64} {hc : VecHdr} {cp : Nat → BitVec 64} {C c i : Nat}
    (hc' : c < hc.cap.toNat) (hi : i < 24) (h63 : 24 * hc.cap.toNat < 2 ^ 63) :
    tb.Own sf hc cp C (centry hc.ptr c + BitVec.ofNat 64 i) :=
  .inr (.inl (centry_inBlock hc' hi h63))

theorem Tbl.Own.hdr {tb : Tbl} {sf : BitVec 64} {hc : VecHdr} {cp : Nat → BitVec 64} {C i : Nat} (hi : i < 32) :
    tb.Own sf hc cp C (sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) :=
  .inl (inRange_off0 hi (by decide))

/-- **`TabHdr` survives** a change of memory that keeps its header's first 24 bytes, the entries' bytes
it states and the old chunks' bytes that are no appended row's. -/
theorem TabHdr.of_agree {tb : Tbl} {sf : BitVec 64} {g : TG} {d0 d d' : DataMem} {hc : VecHdr}
    {cp : Nat → BitVec 64} (h : TabHdr tb sf g d0 hc cp d) (h0 : g.c0 ≤ chunksOf g.E)
    (h1 : ∀ i < 24, d'.get? (sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) =
      d.get? (sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i))
    (h2 : ∀ c < chunksOf g.E, ∀ i < 24, (i < 16 ∨ c < g.start / 16384) →
      d'.get? (centry hc.ptr c + BitVec.ofNat 64 i) = d.get? (centry hc.ptr c + BitVec.ofNat 64 i))
    (h3 : ∀ c < g.c0, ∀ q, InRange (cp c) tb.tab.cb q →
      (∀ i, g.start ≤ i → i < g.E → ¬ rowReg tb.kind cp i q) → d'.get? q = d.get? q) :
    TabHdr tb sf g d0 hc cp d' where
  vec := ⟨h.vec.1.of_agree fun i hi ↦ h1 i (by omega), h.vec.2.of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact h1 _ (by omega)⟩
  nch := h.nch.of_agree fun i hi ↦ by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact h1 _ (by omega)
  capC := h.capC
  cap63 := h.cap63
  old := h.old
  ptrs := fun c hc ↦ (h.ptrs c hc).of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact h2 c hc _ (by omega) (.inl (by omega))
  caps := fun c hc0 hc ↦ (h.caps c hc0 hc).of_agree fun i hi ↦ h2 c hc i (by omega) (.inl (by omega))
  ents := fun c hc i hi hs ↦ (h2 c (by omega) i hi hs).trans (h.ents c hc i hi hs)
  oldRows := fun c hc q hq hn ↦ (h3 c hc q hq hn).trans (h.oldRows c hc q hq hn)

/-- The workers' lines are the same where memory keeps their cells. -/
theorem lines_same {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {l l' : Nat → BitVec 64 × Nat} {d d' : DataMem} (h : TlsScratch σ T tbs off l d)
    (h' : TlsScratch σ' T tbs off l' d')
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → d'.get? q = d.get? q)
    {i : Nat} (hi : i < T) : l' i = l i := by
  obtain ⟨-, a8, a16, -⟩ := (h i hi).1
  obtain ⟨-, b8, b16, -⟩ := (h' i hi).1
  have hw : ∀ {o v : Nat}, o + 8 ≤ 40 →
      WordAt d (scratchCell (tbs i) off + BitVec.ofNat 64 o) 8 v →
      WordAt d' (scratchCell (tbs i) off + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_ofNat_add_ofNat]
    exact hc i hi _ (inRange_off0 (show _ < 40 by omega) (by decide))
  have c8 := hw (o := 8) (by omega) a8
  have c16 := hw (o := 16) (by omega) a16
  exact Prod.ext (BitVec.eq_of_toNat_eq (b16.2.symm.trans c16.2)) (b8.2.symm.trans c8.2)

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- `AOff` at another state: the byte still not the runtime's and data memory, the workers' lines the
same. -/
theorem AOff.move {σ σ' : RtState} {d d' : DataMem} {q : BitVec 64} (h : AOff S A m0 σ d q)
    (ho : ¬ σ'.own q) (hm : (d'.get? q).isSome)
    (hl : 2 ≤ A.T → ∀ l', TlsScratch σ' A.T A.tbs A.off l' d' →
      ∃ l, TlsScratch σ A.T A.tbs A.off l d ∧ ∀ i < A.T, l' i = l i) : AOff S A m0 σ' d' q :=
  ⟨ho, hm, h.low, h.it, h.pool, fun h2 l' h' i hi hin ↦ by
    obtain ⟨l, hs, he⟩ := hl h2 l' h'
    rw [he i hi] at hin
    exact h.lines h2 l hs i hi hin⟩

/-- **A table with its rows and its lengths, kept**: where memory keeps its bytes and they are still
`AOff`, its blocks are still live and its `RowSet` words still in no live block. -/
theorem tab_keep {t : Tbl} {σ σ' : RtState} {d d' : DataMem} {hc : VecHdr} {cp : Nat → BitVec 64}
    (h0 : (A.g t).c0 ≤ chunksOf (A.g t).E) (st : TabSt S t A m0 hc cp σ d) (rows : TabRows t (A.g t) cp d)
    (len : TabLen t A.sf (A.g t) hc d)
    (hq : ∀ q, t.Own A.sf hc cp (chunksOf (A.g t).E) q → d'.get? q = d.get? q ∧ AOff S A m0 σ' d' q)
    (hl : ∀ b ∈ σ.live, 0 < b.2 → t.Own A.sf hc cp (chunksOf (A.g t).E) b.1 → b ∈ σ'.live)
    (hN : ∀ q, InRange (A.sf + BitVec.ofNat 64 t.H) 32 q → ¬ InLive σ' q) :
    TabSt S t A m0 hc cp σ' d' ∧ TabRows t (A.g t) cp d' ∧ TabLen t A.sf (A.g t) hc d' := by
  have hcap := st.hdr.capC
  have h63 := st.hdr.cap63
  refine ⟨⟨st.hdr.of_agree h0 (fun i hi ↦ (hq _ (Tbl.Own.hdr (by omega))).1)
    (fun c hc' i hi _ ↦ (hq _ (Tbl.Own.ent (by omega) hi h63)).1)
    (fun c hc' q hin _ ↦ (hq q (.inr (.inr ⟨c, by omega, hin⟩))).1),
    fun b hb ↦ hl b (st.live b hb) (block_pos hb) (.inr (.inl ⟨b, hb, inRange_base (block_pos hb)⟩)),
    fun c hc' ↦ hl _ (st.chunks c hc') t.cb_pos (.inr (.inr ⟨c, hc', inRange_base t.cb_pos⟩)), st.sep, hN,
    st.src, fun q h ↦ (hq q h).2, st.later⟩, fun i h1 h2 b hb ↦ ?_, len.1.of_agree fun i hi ↦ ?_,
    fun c h1 h2 ↦ (len.2 c h1 h2).of_agree fun i hi ↦ ?_⟩
  · obtain ⟨hc', hin⟩ := row_chunk t cp h2 hb
    exact (hq _ (.inr (.inr ⟨_, hc', hin⟩))).1.trans (rows i h1 h2 b hb)
  · refine (hq _ (.inl ?_)).1
    rw [add_ofNat_add_ofNat, show t.H + 24 + i = t.H + (24 + i) by omega, ← add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact (hq _ (Tbl.Own.ent (by omega) (by omega) h63)).1

/-- **A table's state across a change of memory** in its appended rows and in bytes that are not
`AOff`, which keeps the bytes that are, and the live blocks that hold one. -/
theorem tabSt_move {tb : Tbl} {σL σ σ' : RtState} {dS d d' : DataMem} {X : BCtx} {hc : VecHdr}
    {cp : Nat → BitVec 64} (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E) (hs : TabSt S tb A m0 hc cp σ d)
    (ht : TabStep S tb A m0 σL dS X hc cp σ d)
    (hsame : ∀ q, AOff S A m0 σ d q →
      (∀ i, (A.g tb).start ≤ i → i < (A.g tb).E → ¬ rowReg tb.kind cp i q) → d'.get? q = d.get? q)
    (hoff : ∀ q, AOff S A m0 σ d q → AOff S A m0 σ' d' q)
    (hlive : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → AOff S A m0 σ d q → b ∈ σ'.live)
    (hN : ∀ q, AOff S A m0 σ d q → ¬ InLive σ q → ¬ InLive σ' q) :
    TabSt S tb A m0 hc cp σ' d' ∧ TabStep S tb A m0 σL dS X hc cp σ' d' := by
  -- An appended row's byte is a chunk's.
  have hrow : ∀ q i, i < (A.g tb).E → rowReg tb.kind cp i q →
      ∃ c < chunksOf (A.g tb).E, InRange (cp c) tb.tab.cb q := fun q i hi hr ↦ by
    have := row_chunk tb cp hi (b := (q - rowAddr tb.kind cp i).toNat) hr
    rw [addr_of_sub'] at this
    exact ⟨_, this.1, this.2⟩
  have hcap := hs.hdr.capC
  have h63 := hs.hdr.cap63
  have hhdr : TabHdr tb A.sf (A.g tb) m0.dmem hc cp d' := by
    refine hs.hdr.of_agree h0 (fun i hi ↦ ?_) (fun c hc' i hi _ ↦ ?_) (fun c hc' q hq hn ↦ ?_)
    · have hq := inRange_off0 (a := A.sf + BitVec.ofNat 64 tb.H) (show i < 32 by omega) (by decide)
      refine hsame _ (hs.off _ (.inl hq)) fun j _ hj hr ↦ ?_
      obtain ⟨c, hc', hin⟩ := hrow _ j hj hr
      exact hs.hdrN _ hq ⟨_, hs.chunks c hc', hin⟩
    · have hq := centry_inBlock (h := hc) (c := c) (o := i) (by omega) hi h63
      refine hsame _ (hs.off _ (.inr (.inl hq))) fun j _ hj hr ↦ ?_
      obtain ⟨c', hc'', hin⟩ := hrow _ j hj hr
      exact (hs.sep c' hc'' _ hin).1 hq
    · exact hsame q (hs.off q (.inr (.inr ⟨c, by omega, hq⟩))) hn
  refine ⟨⟨hhdr, fun b hb ↦ ?_, fun c hc' ↦ ?_, hs.sep, fun q hq ↦ hN q (hs.off q (.inl hq)) (hs.hdrN q hq),
    hs.src, fun q hq ↦ hoff q (hs.off q hq), hs.later⟩, ⟨ht.ctx, ht.freed, fun q ha hw ↦ ?_,
    fun b hb q hq ha hw ↦ ?_, fun q ha hw hn ↦ ?_⟩⟩
  · have hb1 := inRange_base (a := b.1) (block_pos hb)
    exact hlive b (hs.live b hb) b.1 hb1 (hs.off _ (.inr (.inl ⟨b, hb, hb1⟩)))
  · have hb1 := inRange_base (a := cp c) tb.cb_pos
    exact hlive _ (hs.chunks c hc') (cp c) hb1 (hs.off _ (.inr (.inr ⟨c, hc', hb1⟩)))
  · obtain ⟨h1, h2, h3, h4⟩ := ht.keep q ha hw
    refine ⟨(hsame q h2 fun i _ hi hr ↦ ?_).trans h1, hoff q h2, h3, h4⟩
    obtain ⟨c, hc', hin⟩ := hrow q i hi hr
    exact h3 (.inr (.inr ⟨c, hc', hin⟩))
  · exact hlive b (ht.keepL b hb q hq ha hw) q hq (ht.keep q ha hw).2.1
  · exact hN q (ht.keep q ha hw).2.1 (ht.keepN q ha hw hn)

namespace AppendPre

variable (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- A byte of table `tb`'s old chunks' buffer is one the table's dispatch keeps. -/
theorem hc0_kd (tb : Tbl) {q : BitVec 64} (hq : InRegions ((A.g tb).hc0.block 24) q) : A.Kd tb q := by
  obtain ⟨b, hb, hin⟩ := hq
  have := ((hpre.thyp tb).bKeep b ((hpre.rtab tb).bBuf b hb)).2 _ hin
  rwa [addr_of_sub' b.1 q] at this

/-- What table `tb`'s run writes that a later table may not hold, the table keeps: its `RowSet`
words, its old chunks' buffer and its old chunks. -/
theorem wr_kd (tb : Tbl) {q : BitVec 64} (h : (A.g tb).Wr tb A.sf q) : A.Kd tb q := by
  rcases h with h | h | ⟨c, hc, h⟩
  · exact ⟨tb, le_rfl, hpre.fpK tb q (hpre.fpHdr tb q h)⟩
  · exact hpre.hc0_kd tb h
  · exact (hpre.thyp tb).k_of_B ((hpre.rtab tb).bChunks c hc) h

/-- A table's old chunks are among the chunks its rows fill. -/
theorem c0_le (tb : Tbl) : (A.g tb).c0 ≤ chunksOf (A.g tb).E :=
  (hpre.rtab tb).c0le.trans (chunksOf_mono (Nat.le_add_right _ _))

/-- **No byte of a block the run keeps** (`AGhost.KeepBlk`), live at the entry, is one the runtime may
have handed out since (`AGhost.FreshN`). -/
theorem keep_fresh {n : Nat} {b : BitVec 64 × Nat} (hb : b ∈ A.σ0.live) (hk : A.KeepBlk b) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) : ¬ A.FreshN n m0 q := by
  have hla : LiveApart A.σ0 m0.dmem := hpre.pro.pre.2.2.1
  have hL : InLive A.σ0 q := ⟨b, hb, hin⟩
  rintro ((h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, b', hb', h⟩)
  · exact hL.not_own hla h
  · exact isSome_not_isNone (hL.mapped hla) h
  · have hpos : 0 < (A.lines0 i).2 := by
      by_contra hz
      simp only [lineBlock, lineBytes] at h
      unfold InRange at h
      omega
    exact inRange_live_apart hla hb (((hpre.scratch h2).1 i hi).2.1 hpos) (hk.2.2 h2 i hi) hin h
  · obtain ⟨t', -, hbt⟩ := A.of_mem_Bd ((hpre.rtab t).bBuf b' hb')
    exact inRange_live_apart hla hb (hpre.pro.bLive b' (A.mem_Bd (Nat.zero_le _) hbt))
      (fun e ↦ hk.2.1 t (e ▸ hb')) hin h

/-- **What `RowSet::append` has appended stays** over a later step of the caller's (its frees): a
runtime frame from `m` to `m'` that writes bytes `W` of the call's stack (none the run wrote for its
caller, none the runtime's at the entry, data memory then) and gives back bytes `G` of blocks live at
the entry that the run keeps, none a table's then; the live blocks but those of `G` still live, and no
new one; the workers' cells in no block live at the entry. -/
theorem appended_after {n : Nat} {σ σ' : RtState} {W G : BitVec 64 → Prop} {m m' : MachineData}
    (h : Appended S n A m0 σ m.dmem) (hfr : KeccakGkr.Frame rt σ σ' W G m m')
    (hW : ∀ q, W q → ¬ AppW A m0 q ∧ ¬ A.σ0.own q ∧ (m0.dmem.get? q).isSome)
    (hG : ∀ q, G q → (∃ b ∈ A.σ0.live, A.KeepBlk b ∧ InRange b.1 b.2 q) ∧ ∀ t : Tbl, ¬ (A.g t).Wr t A.sf q)
    (hl : ∀ b ∈ σ.live, 0 < b.2 → ¬ G b.1 → b ∈ σ'.live) (hN : ∀ b ∈ σ'.live, b ∈ σ.live)
    {lines : Nat → BitVec 64 × Nat} (hts : 2 ≤ A.T → TlsScratch σ A.T A.tbs A.off lines m.dmem)
    (hcell : 2 ≤ A.T → ∀ i < A.T, ∀ q, InRange (scratchCell (A.tbs i) A.off) scratchCellBytes q →
      ¬ InLive A.σ0 q) : Appended S n A m0 σ' m'.dmem := by
  obtain ⟨hc, cp, hst, hap⟩ := h
  refine ⟨hc, cp, fun t ht ↦ ?_, hap⟩
  obtain ⟨st, rows, len⟩ := hst t ht
  have hlin : 2 ≤ A.T → ∀ l', TlsScratch σ' A.T A.tbs A.off l' m'.dmem →
      ∃ l, TlsScratch σ A.T A.tbs A.off l m.dmem ∧ ∀ i < A.T, l' i = l i := fun h2 l' h' ↦
    ⟨lines, hts h2, fun i hi ↦ lines_same (hts h2) h' (fun j hj q hq ↦
      hfr.get_eq ((hts h2 j hj).2.2.2 q hq).1
        (fun hw ↦ (hW q hw).1 (.inr (.inr ⟨h2, j, hj, .inl hq⟩)))
        (fun hg ↦ by
          obtain ⟨b, hb, -, hin⟩ := (hG q hg).1
          exact hcell h2 j hj q hq ⟨b, hb, hin⟩)
        (mapped_of_inRange (hts h2 j hj).1.2.2.2.2.2.2.2.2.1 hq)) hi⟩
  have hoff : ∀ q, t.Own A.sf (hc t) (cp t) (chunksOf (A.g t).E) q → ¬ W q ∧ ¬ G q := fun q hq ↦ by
    refine ⟨fun hw ↦ ?_, fun hg ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hW q hw
      rcases st.src q hq with h' | (h' | h' | ⟨h2', i, hi, h'⟩) | ⟨t', -, h'⟩
      · exact h1 (.inl ⟨t, h'⟩)
      · exact h2 h'
      · exact isSome_not_isNone h3 h'
      · exact h1 (.inr (.inr ⟨h2', i, hi, .inr h'⟩))
      · exact h1 (.inl ⟨t', .inr (.inl h')⟩)
    · obtain ⟨⟨b, hb, hk, hin⟩, hw⟩ := hG q hg
      exact (st.src q hq).elim (hw t) (hpre.keep_fresh hb hk hin)
  refine tab_keep (hpre.c0_le t) st rows len (fun q hq ↦ ?_) (fun b hb hp ho ↦ hl b hb hp (hoff _ ho).2)
    fun q hq ⟨b, hb, hin⟩ ↦ st.hdrN q hq ⟨b, hN b hb, hin⟩
  have a := st.off q hq
  obtain ⟨o1, o2⟩ := hoff q hq
  refine ⟨hfr.get_eq a.own o1 o2 a.mapped, a.move (fun ho ↦ ?_) (hfr.1 q a.mapped) hlin⟩
  rcases hfr.2.2.2.2.1 q ho with h' | h' | h'
  · exact a.own h'
  · exact isSome_not_isNone a.mapped h'
  · exact o2 h'

/-- **At the run's start**, after the prologue (which writes only the frame through the return
address), every table's bytes are the entry's (`Todo`), and none has been appended to. -/
theorem todo0 {d : DataMem} (hl : Link rt S 0 A m0 A.σ0 d)
    (hso : SameOutside m0.dmem d (InRange (A.F - 8#64) 232)) :
    Todo S 0 A m0 A.σ0 d ∧ Appended S 0 A m0 A.σ0 d := by
  refine ⟨fun t _ q hq ↦ ?_, fun t ↦ (A.g t).hc0, fun t ↦ (A.g t).cp0, fun t ht ↦ absurd ht (by omega),
    fun t t' _ ht ↦ absurd ht (by omega)⟩
  have hK := hpre.wr_kd t hq
  obtain ⟨h1, h2⟩ := hpre.k_off hK
  -- A byte of the old buffer or an old chunk: in a block the table keeps live.
  have hblk : InRange (A.sf + BitVec.ofNat 64 t.H) 32 q ∨ ∃ b ∈ A.Bd t, InRange b.1 b.2 q := by
    rcases hq with h | ⟨b, hb, h⟩ | ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr ⟨b, (hpre.rtab t).bBuf b hb, h⟩
    · exact .inr ⟨_, (hpre.rtab t).bChunks c hc, h⟩
  refine ⟨hso q h1, h2, hl.kept q ((hpre.thyp t).keepMapped q hK), (hpre.thyp t).keepLow q hK, fun hit ↦ ?_,
    fun h2 hp ↦ ?_, fun h2 l hts i hi hin ↦ ?_⟩
  · rcases hblk with h | ⟨b, hb, h⟩
    · exact hpre.fpIt t q (hpre.fpHdr t q h) hit
    · obtain ⟨t', ht', hz⟩ := (hpre.rtab t).zKr A.it ((hpre.pub t).pubK A.it (.inr (.inl (by simp [InRange]))))
      rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hit] at h
      obtain ⟨t2, -, hbt⟩ := A.of_mem_Bd hb
      exact hpre.pro.zLive A.it ⟨t', Nat.zero_le _, hz⟩
        ⟨b, hpre.pro.bLive b (A.mem_Bd (Nat.zero_le _) hbt), h⟩
  · rcases hblk with h | ⟨b, hb, h⟩
    · exact hpre.fpPool h2 t q (hpre.fpHdr t q h) hp
    · exact (hpre.kp0 t ⟨h2, hp⟩).2.2 b hb h
  · obtain ⟨l0, hts0, hoff, -⟩ := hl.scratch h2
    rw [lines_same hts0 hts (fun _ _ _ _ ↦ rfl) hi] at hin
    obtain ⟨t', -, hK'⟩ := hK
    exact (hoff i hi q (.inr hin)).2.2.1 t' (Nat.zero_le _) hK'

end AppendPre

end

/-! ## The step after a table's join -/

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **What `n + 1` tables have appended**: from table `tb`'s join's end `m` (`BJoin`'s facts, the
runtime at `σ`), where the tables before it had been appended to at its run's start (`Appended`, the
runtime at `σL`, memory `dS`) and the ones from it on held the entry's bytes (`Todo`), after the step
that sets the lengths and frees `dst` and the tasks (`between_spec`, `epilogue_spec`). -/
theorem AppendPre.appended_step (hpre : AppendPre rt S Sw Sd A m0) {tb : Tbl} {σL σ σ' : RtState}
    {dS : DataMem} {X : BCtx} (hXH : X.H = tb.H) (hXF : X.F = A.F) (hXsf : X.sf = A.sf) (hXt : X.tls = A.it)
    {m d : MachineData} (hb : BHyp rt S σ X m) {n : Nat} (hl : Link rt S n A m0 σ m.dmem)
    (hW : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → 2 ≤ A.T →
      ∀ lines, TlsScratch σ A.T A.tbs A.off lines m.dmem → ∀ i < A.T,
        ¬ InScratch (scratchCell (A.tbs i) A.off) (lines i) q)
    {hcT : VecHdr} {cpT : Nat → BitVec 64} (hs : TabSt S tb A m0 hcT cpT σ m.dmem)
    (hr : TabRows tb (A.g tb) cpT m.dmem) (ht : TabStep S tb A m0 σL dS X hcT cpT σ m.dmem)
    (ha : Appended S tb.idx A m0 σL dS) (hT : Todo S tb.idx A m0 σL dS)
    (hfr : KeccakGkr.Frame rt σ σ' (X.W1 S m) X.Freed m d) (hlive : σ'.live = X.liveAfter σ.live)
    (hmem : BMem X m.dmem d.dmem) :
    Appended S (tb.idx + 1) A m0 σ' d.dmem ∧ Todo S (tb.idx + 1) A m0 σ' d.dmem := by
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hFlo := hFF.lo
  have hsf := hpre.sfNw tb
  have h0 := hpre.c0_le tb
  obtain ⟨hXcp, hXC, hXE, hXst⟩ := ht.ctx
  have hcap := hs.hdr.capC
  have h63 := hs.hdr.cap63
  have hrspm : (rspOf m).toNat = A.F.toNat := by
    rw [show rspOf m = reg m .rsp from rfl, hb.rsp, hXF]
  have hscr : ∀ q, ProverAsm.Runtime.scratch m (S + 8) q → low A.F S q := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by omega)] at hq
    have := hFF.lowBase
    have := hFF.hi
    unfold low
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  -- A byte the step neither writes nor frees.
  have hsame : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low A.F S q → ¬ X.W q → ¬ X.Freed q →
      d.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hfr.2.2.2.1 q fun h ↦ by
      rcases h with h | (h | h) | h | h
      · exact h1 h
      · exact h4 h
      · exact h3 (hscr q h)
      · exact h5 h
      · exact KeccakGkr.not_isNone_of_isSome h2 h
  -- The workers' cells, so their lines.
  have hlin : 2 ≤ A.T → ∀ l', TlsScratch σ' A.T A.tbs A.off l' d.dmem →
      ∃ l, TlsScratch σ A.T A.tbs A.off l m.dmem ∧ ∀ i < A.T, l' i = l i := fun h2 l' h' ↦ by
    obtain ⟨l0, hts0, hoff, -⟩ := hl.scratch h2
    refine ⟨l0, hts0, fun i hi ↦ lines_same hts0 h' (fun j hj q hq ↦ ?_) hi⟩
    have hL := hoff j hj q (.inl hq)
    exact hsame q ((hts0 j hj).2.2.2 q hq).1 (mapped_of_inRange (hts0 j hj).1.2.2.2.2.2.2.2.2.1 hq) hL.1
      (fun h ↦ hW q (.inl ⟨h, hL.2.2.2.2.1⟩) h2 l0 hts0 j hj (.inl hq))
      fun h ↦ hW q (.inr h) h2 l0 hts0 j hj (.inl hq)
  have hoff : ∀ q, AOff S A m0 σ m.dmem q → ¬ X.Freed q → AOff S A m0 σ' d.dmem q := fun q h hf ↦
    h.move (fun ho ↦ by
      rcases hfr.2.2.2.2.1 q ho with h1 | h1 | h1
      · exact h.own h1
      · exact KeccakGkr.not_isNone_of_isSome h.mapped h1
      · exact hf h1) (hfr.1 q h.mapped) hlin
  have hliveT : ∀ b ∈ σ.live, ¬ X.Freed b.1 → b ∈ σ'.live := fun b hb' hf ↦ by
    rw [hlive]; exact X.mem_liveAfter hb' fun _ ↦ hf
  have hliveN : ∀ q, ¬ InLive σ q → ¬ InLive σ' q := fun q hn ⟨b, hb', hin⟩ ↦
    hn ⟨b, X.mem_of_liveAfter (hlive ▸ hb'), hin⟩
  -- What the step writes: `IN_TASK`, the table's length, its chunks' lengths from `start / 2^14` on.
  have hWc : ∀ q, X.W q → InRange A.it 1 q ∨ InRange (A.sf + BitVec.ofNat 64 (tb.H + 24)) 8 q ∨
      ∃ c, (A.g tb).start / 16384 ≤ c ∧ c < chunksOf (A.g tb).E ∧ InRange (centry hcT.ptr c + 16#64) 8 q := by
    intro q h
    unfold BCtx.W BCtx.j0 BCtx.lenA BCtx.lenW at h
    rwa [hXt, hXsf, hXH, hXcp, hXC, hXst] at h
  have hWhdr : ∀ q, InRange (A.sf + BitVec.ofNat 64 (tb.H + 24)) 8 q →
      InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q := fun q h ↦ by
    rw [← add_ofNat_add_ofNat] at h
    exact inRange_shift h (by omega) (by decide)
  have hWbuf : ∀ c < chunksOf (A.g tb).E, ∀ q, InRange (centry hcT.ptr c + 16#64) 8 q →
      InRegions (hcT.block 24) q := fun c hc q h ↦ by
    rw [← addr_of_sub' (centry hcT.ptr c + 16#64) q,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    have h' : (q - (centry hcT.ptr c + 16#64)).toNat < 8 := h
    exact centry_inBlock (by omega) (by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] at h'; omega) h63
  have hWOwn : ∀ q, X.W q → ¬ InRange A.it 1 q → tb.Own A.sf hcT cpT (chunksOf (A.g tb).E) q :=
    fun q h hit ↦ by
      rcases hWc q h with h1 | h1 | ⟨c, -, hc, h1⟩
      · exact absurd h1 hit
      · exact .inl (hWhdr q h1)
      · exact .inr (.inl (hWbuf c hc q h1))
  -- A byte off the table at its run's start, and off what it writes: as then.
  have hK : ∀ q, AOff S A m0 σL dS q → ¬ (A.g tb).Wr tb A.sf q →
      d.dmem.get? q = dS.get? q ∧ AOff S A m0 σ' d.dmem q := fun q h1 h2 ↦ by
    obtain ⟨e, a, hno, hnf⟩ := ht.keep q h1 h2
    exact ⟨(hsame q a.own a.mapped a.low (fun hw ↦ hno (hWOwn q hw a.it)) hnf).trans e, hoff q a hnf⟩
  -- The table's own bytes the step does not write.
  have hO : ∀ q, tb.Own A.sf hcT cpT (chunksOf (A.g tb).E) q → ¬ X.W q → d.dmem.get? q = m.dmem.get? q :=
    fun q hq hw ↦ hsame q (hs.off q hq).own (hs.off q hq).mapped (hs.off q hq).low hw
      fun hf ↦ ht.freed q hf hq
  -- A chunk's byte is not written.
  have hWch : ∀ c < chunksOf (A.g tb).E, ∀ q, InRange (cpT c) tb.tab.cb q → ¬ X.W q := fun c hc q hq hw ↦ by
    rcases hWc q hw with h1 | h1 | ⟨c', -, hc', h1⟩
    · exact (hs.off q (.inr (.inr ⟨c, hc, hq⟩))).it h1
    · exact hs.hdrN q (hWhdr q h1) ⟨_, hs.chunks c hc, hq⟩
    · exact (hs.sep c hc q hq).1 (hWbuf c' hc' q h1)
  have hdT : TabHdr tb A.sf (A.g tb) m0.dmem hcT cpT d.dmem := by
    refine hs.hdr.of_agree h0 (fun i hi ↦ ?_) (fun c hc i hi hci ↦ ?_) (fun c hc q hq _ ↦ ?_)
    · have hq := inRange_off0 (a := A.sf + BitVec.ofNat 64 tb.H) (show i < 32 by omega) (by decide)
      refine hO _ (.inl hq) fun hw ↦ ?_
      rcases hWc _ hw with h1 | h1 | ⟨c', -, hc', h1⟩
      · exact (hs.off _ (.inl hq)).it h1
      · have e1 : (A.sf + BitVec.ofNat 64 (tb.H + 24)).toNat = A.sf.toNat + (tb.H + 24) :=
          toNat_add_ofNat _ _ (by omega)
        have e2 : (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i).toNat = A.sf.toNat + (tb.H + i) := by
          rw [add_ofNat_add_ofNat]; exact toNat_add_ofNat _ _ (by omega)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2] at h1
        omega
      · obtain ⟨b, hb', hin⟩ := hWbuf c' hc' _ h1
        exact hs.hdrN _ hq ⟨b, hs.live b hb', hin⟩
    · have hq := centry_inBlock (h := hcT) (c := c) (o := i) (by omega) hi h63
      refine hO _ (.inr (.inl hq)) fun hw ↦ ?_
      rcases hWc _ hw with h1 | h1 | ⟨c', hj, hc', h1⟩
      · exact (hs.off _ (.inr (.inl hq))).it h1
      · obtain ⟨b, hb', hin⟩ := hq
        exact hs.hdrN _ (hWhdr _ h1) ⟨b, hs.live b hb', hin⟩
      · have hnw := hb.cpNw
        rw [hXcp, hXC] at hnw
        have e1 : (centry hcT.ptr c' + 16#64).toNat = hcT.ptr.toNat + (24 * c' + 16) := by
          unfold centry
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
          exact toNat_add_ofNat _ _ (by omega)
        have e2 : (centry hcT.ptr c + BitVec.ofNat 64 i).toNat = hcT.ptr.toNat + (24 * c + i) := by
          unfold centry
          rw [add_ofNat_add_ofNat]
          exact toNat_add_ofNat _ _ (by omega)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1, e2] at h1
        omega
    · exact hO q (.inr (.inr ⟨c, by omega, hq⟩)) (hWch c (by omega) q hq)
  -- The table after the step.
  have hTab : TabSt S tb A m0 hcT cpT σ' d.dmem ∧ TabRows tb (A.g tb) cpT d.dmem ∧
      TabLen tb A.sf (A.g tb) hcT d.dmem := by
    refine ⟨⟨hdT, fun b hb' ↦ hliveT b (hs.live b hb') fun hf ↦ ?_, fun c hc ↦ hliveT _ (hs.chunks c hc)
      fun hf ↦ ?_, hs.sep, fun q hq ↦ hliveN q (hs.hdrN q hq), hs.src,
      fun q hq ↦ hoff q (hs.off q hq) fun hf ↦ ht.freed q hf hq, hs.later⟩, fun i h1 h2 b hb' ↦ ?_, ?_, ?_⟩
    · exact ht.freed _ hf (.inr (.inl ⟨b, hb', inRange_base (block_pos hb')⟩))
    · exact ht.freed _ hf (.inr (.inr ⟨c, hc, inRange_base tb.cb_pos⟩))
    · obtain ⟨hc, hin⟩ := row_chunk tb cpT h2 hb'
      exact (hO _ (.inr (.inr ⟨_, hc, hin⟩)) (hWch _ hc _ hin)).trans (hr i h1 h2 b hb')
    · have h := hmem.len
      unfold BCtx.lenA at h
      rwa [hXsf, hXH, hXE] at h
    · intro c h1 h2
      have h := hmem.chunks c (by unfold BCtx.j0; rw [hXst]; exact h1) (by rw [hXC]; exact h2)
      unfold BCtx.lenW at h
      rwa [hXcp, hXE] at h
  have hne : ∀ {t : Tbl}, t.idx < tb.idx → t ≠ tb := fun h e ↦ by subst e; omega
  have hlt : ∀ {t : Tbl}, t.idx < tb.idx + 1 → t = tb ∨ t.idx < tb.idx := fun {t} h ↦ by
    by_cases e : t.idx = tb.idx
    · exact .inl (Tbl.idx_inj e)
    · exact .inr (by omega)
  refine ⟨?_, fun t ht' q hq ↦ ?_⟩
  swap
  · obtain ⟨e, a⟩ := hT t (by omega) q hq
    obtain ⟨e', a'⟩ := hK q a (hpre.wrApart t tb q (fun e ↦ by subst e; omega) hq)
    exact ⟨e'.trans e, a'⟩
  obtain ⟨hcs, cps, hst, hap⟩ := ha
  -- An earlier table: its bytes are off this one.
  have hold : ∀ t : Tbl, t.idx < tb.idx → TabSt S t A m0 (hcs t) (cps t) σ' d.dmem ∧
      TabRows t (A.g t) (cps t) d.dmem ∧ TabLen t A.sf (A.g t) (hcs t) d.dmem := fun t htt ↦ by
    obtain ⟨st, rows, len⟩ := hst t htt
    exact tab_keep (hpre.c0_le t) st rows len (fun q h ↦ hK q (st.off q h) (st.later tb htt q h))
      (fun b hbL hp h ↦ hliveT b
        (ht.keepL b hbL b.1 (inRange_base hp) (st.off _ h) (st.later tb htt _ h))
        (ht.keep _ (st.off _ h) (st.later tb htt _ h)).2.2.2)
      fun q h ↦ hliveN q (ht.keepN q (st.off q (.inl h)) (st.later tb htt q (.inl h)) (st.hdrN q h))
  refine ⟨fun t ↦ if t = tb then hcT else hcs t, fun t ↦ if t = tb then cpT else cps t, fun t htt ↦ ?_,
    fun t t' h1 h2 q hq ↦ ?_⟩
  · rcases hlt htt with rfl | h
    · simp only [↓reduceIte]; exact hTab
    · simp only [hne h, ↓reduceIte]; exact hold t h
  · have htt : t.idx < tb.idx := by omega
    simp only [hne htt, ↓reduceIte] at hq
    rcases hlt h2 with rfl | h
    · simp only [↓reduceIte]
      obtain ⟨st, -, -⟩ := hst t htt
      exact (ht.keep q (st.off q hq) (st.later _ htt q hq)).2.2.1
    · simp only [hne h, ↓reduceIte]
      exact hap t t' h1 h q hq

/-- **At table `tb`'s join's end, with what the tables before it have appended**: `BJoin` from some
start of its run, where they had been appended to (`Appended`) and the ones from it on held the
entry's bytes (`Todo`). -/
@[expose] def BJoinA (tb : Tbl) (K0 : Nat) (rt : Runtime) (S : Nat) (A : AGhost) (m0 : MachineData)
    (st : MachineState) : Prop :=
  ∃ σL dS, Appended S tb.idx A m0 σL dS ∧ Todo S tb.idx A m0 σL dS ∧ BJoin tb K0 rt S A m0 σL dS st

/-- **From a table's join's end to the next table's dispatch**: `between_spec`, then the next
table's hypotheses with the canonical ghosts, the link before it (`link_step`) and what the tables so
far have appended (`AppendPre.appended_step`). -/
theorem link_next (hcode : Placed code K0) (hfree : FreeSpec rt S) (hpre : AppendPre rt S Sw Sd A m0)
    {tb : Tbl} (hk : tb ≠ .kec) {st : MachineState} (h : BJoinA tb K0 rt S A m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ, Link rt S tb.next.idx A m0 σ st'.data.dmem ∧
      Appended S tb.next.idx A m0 σ st'.data.dmem ∧ Todo S tb.next.idx A m0 σ st'.data.dmem ∧
      DEntry tb.next K0 rt S Sw Sd (A.dg tb.next st'.data) σ st') st := by
  obtain ⟨σL, dS, ha, hT, hpc, σ, X, hH, hXF, hXsf, hXtls, hb, hl, hW, hWm, hFr, hc, cp, hs, hr, ht⟩ := h
  refine (between_spec hfree (tb.bt_ok hk) hcode (by rw [hH, tb.bt_H hk]) hb (by rw [hpc, tb.bt_off hk])).mono
    fun st1 ⟨hpc1, hat⟩ ↦ ?_
  obtain ⟨σ', hfr, hlive, hL, hE⟩ := link_step hpre hk hXF hXsf hXtls hb hl hW hWm hFr hpc1 hat
  have := hpre.appended_step hH hXF hXsf hXtls hb hl (fun q h ↦ (hW q h).2.2) hs hr ht ha hT hfr hlive hat.mem
  rw [← tb.idx_next hk] at this
  exact ⟨σ', hL, this.1, this.2, hE⟩

end

end

end ProverX64V3Clmul.Trace.Append
