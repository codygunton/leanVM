module

public import ProverX64V3Clmul.Trace.Append.DLinkNP

/-!
# The job's bytes at a dispatch's end (x86-64)

`JPre` asks, at table `tb`'s dispatch's end, what its job's bytes are apart from: the table's rows
apart (`RowsApart`) and off what the join keeps (`rows`), the workers' scratches off the job's bytes
(`lines`), the bytes the runtime may hand out off the later tables (`lineSrc`), the bytes the step
reads off the GOT (`got`), the job's bytes off the runtime, `drain`'s stack and the spill slot
(`jOwn`, `jStack`, `jSpill`). `DRows` states those fields; `AppendPre.drows` proves them from the link
before the table, what the dispatch leaves (`DState`) and its move (`DMove`).

Each proof splits a byte of the job (`tblLayout_J`) into the frame's words, `dst`, the tasks' block,
the sources and the table's chunks. A chunk's byte is one the runtime handed out during the dispatch
or one of a block live at its entry; the latter are the table's old chunks or, new chunks being
fresh at the tasks' end, its old chunks' buffer (`(A.g tb).Wr`), bytes the table keeps.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

section
variable [Kraken.Labels]

/-- A byte of a run apart from the GOT's slots is apart from them. -/
theorem GotApart.byte {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 :=
  fun l hl i hi hin ↦ h l hl i hi (by rw [eq_of_inRange_one hin]; exact hq)

/-- A byte that is none of the GOT's slots' bytes is apart from them. -/
theorem gotApart_one {q : BitVec 64} (h : ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ q) :
    GotApart q 1 :=
  fun l hl i hi hin ↦ h l hl i hi (eq_of_inRange_one hin)

/-- A byte of a live block is apart from the GOT's slots. -/
theorem InLive.gotApart {σ : RtState} {d : DataMem} (hg : GotSlots σ d) {q : BitVec 64} (h : InLive σ q) :
    GotApart q 1 := by
  obtain ⟨b, hb, hin⟩ := h
  exact GotApart.byte (hg.2.1 b hb) hin

end

/-- **A byte of table `tb`'s job** (its layout `tblLayout`, `n` tasks in the tasks' block, `dst` of
`C` words, the rows in the table's `C` chunks): a frame word from `F + 56` to `F + 152`, a word of
`dst`, a byte of the tasks' block, of the sources (`SrcBytes`) or of a chunk. -/
theorem tblLayout_J {k : RowKind} {F : BitVec 64} {Q : Parts} {start : Nat} {hv : VecHdr} {dp : BitVec 64}
    {C : Nat} {cp : Nat → BitVec 64} {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    (hcap : Q.idx Q.P 0 ≤ hv.cap.toNat) (hcap63 : 32 * hv.cap.toNat < 2 ^ 63) (hdlt : 8 * C < 2 ^ 64)
    (hrow : ∀ i, Q.tpos start 0 ≤ i → i < Q.tpos start (Q.idx Q.P 0) →
      i / 16384 < C ∧ ∀ q, rowReg k cp i q → InRange (cp (i / 16384)) (k.size * 16384) q)
    {q : BitVec 64} (h : (tblLayout F Q start hv.ptr dp C cp src bytes).J k q) :
    InRange (slot F 56) 96 q ∨ InRange dp (8 * C) q ∨ InRegions (hv.block 32) q ∨ SrcBytes k Q src q ∨
      ∃ c < C, InRange (cp c) (k.size * 16384) q := by
  have hent : ∀ {t : Nat}, t < Q.idx Q.P 0 →
      ∃ p c, p < Q.P ∧ c < Q.nc p ∧ t = Q.idx p c ∧ Q.task t = (p, c) := fun ht ↦ by
    obtain ⟨p, c, hp, hc, rfl⟩ := Q.idx_surj (show _ < Q.chunksBefore Q.P from ht)
    exact ⟨p, c, hp, hc, rfl, Q.task_idx hp hc⟩
  -- A frame word from `F + 56` to `F + 152`.
  have hfr : ∀ {o : Nat}, 56 ≤ o → o + 8 ≤ 152 → InRange (slot F o) 8 q → InRange (slot F 56) 96 q :=
    fun {o} h1 h2 h ↦ by
      rw [show o = 56 + (o - 56) by omega, ← slot_add_eq] at h
      exact inRange_shift h (by omega) (by decide)
  -- A word of task `t`'s entry.
  have hcap0 : ∀ {t : Nat}, t < Q.idx Q.P 0 → hv.cap ≠ 0 := fun ht e ↦ by
    rw [e] at hcap; simp at hcap; omega
  have htask : ∀ {t o : Nat}, t < Q.idx Q.P 0 → o + 8 ≤ 32 →
      InRange (hv.ptr + BitVec.ofNat 64 (32 * t + o)) 8 q → InRegions (hv.block 32) q := fun {t o} ht ho h ↦
    ⟨(hv.ptr, 32 * hv.cap.toNat), by simp only [VecHdr.block, hcap0 ht, ↓reduceIte, List.mem_singleton],
      inRange_shift h (by omega) (by omega)⟩
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  rcases h with (⟨a, ha, hqa⟩ | ⟨t, ht, hq | hq⟩) | ⟨i, h0, hi, hr⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, hc, rfl⟩ | ⟨t, ht, ha⟩
    · exact .inl (hfr (o := 96) (by omega) (by omega) hqa)
    · exact .inl (hfr (o := 136) (by omega) (by omega) hqa)
    · have h' : InRange (slot F 136 + 8#64) 8 q := hqa
      rw [e8, slot_add_eq] at h'
      exact .inl (hfr (by omega) (by omega) h')
    · have h' : InRange (slot F 56 + 8#64) 8 q := hqa
      rw [e8, slot_add_eq] at h'
      exact .inl (hfr (by omega) (by omega) h')
    · have h' : InRange (slot F 56 + 16#64) 8 q := hqa
      rw [e16, slot_add_eq] at h'
      exact .inl (hfr (by omega) (by omega) h')
    · have h' : InRange (slot F 104 + 8#64) 8 q := hqa
      rw [e8, slot_add_eq] at h'
      exact .inl (hfr (by omega) (by omega) h')
    · have h' : InRange (slot F 104 + 16#64) 8 q := hqa
      rw [e16, slot_add_eq] at h'
      exact .inl (hfr (by omega) (by omega) h')
    · have hc' : c < C := hc
      exact .inr (.inl (inRange_shift (o := 8 * c) (n := 8) hqa (by omega) hdlt))
    · have ht' : t < Q.idx Q.P 0 := ht
      obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht'
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c + 0)) 8 q := by
          rw [Nat.add_zero]; exact hqa
        exact .inr (.inr (.inl (htask ht' (by omega) h')))
      · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 8#64) 8 q := hqa
        rw [add8_eq] at h'
        exact .inr (.inr (.inl (htask ht' (by omega) h')))
      · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 16#64) 8 q := hqa
        rw [e16, add_ofNat_add_ofNat] at h'
        exact .inr (.inr (.inl (htask ht' (by omega) h')))
      · have h' : InRange (hv.ptr + BitVec.ofNat 64 (32 * Q.idx p c) + 24#64) 8 q := hqa
        rw [e24, add_ofNat_add_ofNat] at h'
        exact .inr (.inr (.inl (htask ht' (by omega) h')))
      · simp only [tblLayout, htk] at hqa
        exact .inr (.inr (.inr (.inl ⟨p, hp, c, hc, .inl (inRange_shift (o := 0) (by rwa [add_ofNat_zero])
          (by omega) (by decide))⟩)))
      · simp only [tblLayout, htk] at hqa
        rw [add16_eq] at hqa
        exact .inr (.inr (.inr (.inl ⟨p, hp, c, hc, .inl (inRange_shift hqa (by omega) (by decide))⟩)))
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, htk, Q.tlen_idx hp hc] at hq
    exact .inr (.inr (.inr (.inl ⟨p, hp, c, hc, .inr (.inl hq)⟩)))
  · obtain ⟨p, c, hp, hc, rfl, htk⟩ := hent ht
    simp only [tblLayout, htk] at hq
    exact .inr (.inr (.inr (.inl ⟨p, hp, c, hc, .inr (.inr hq)⟩)))
  · obtain ⟨hc, hin⟩ := hrow i h0 hi
    exact .inr (.inr (.inr (.inr ⟨_, hc, hin q hr⟩)))

section
variable [Kraken.Labels]

/-- **`JPre`'s clauses on the job's bytes** at table `tb`'s dispatch's end, memory `d`, the runtime at
`σd`, the step's context `X`, the job's layout `L`: its fields' statements. -/
structure DRows (S Sd : Nat) (tb : Tbl) (A : AGhost) (m0 : MachineData) (σd : RtState) (X : BCtx)
    (L : AppendLayout) (d : DataMem) : Prop where
  apart : RowsApart tb.kind L.chunkPtr (L.pos L.n) A.cell
  rows : ∀ q, L.Rows tb.kind q → ¬ JKeep (tb.idx + 1) A X q ∧ (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q) ∧
    ¬ low A.F S q ∧ ¬ InRange A.it 1 q ∧ AppMay S A m0 q
  lines : 2 ≤ A.T → ∀ lines, TlsScratch σd A.T A.tbs A.off lines d → ∀ i < A.T,
    (∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → ¬ L.J tb.kind q ∧
      ¬ JKeep (tb.idx + 1) A X q ∧ ¬ X.Freed q ∧ ¬ low A.F S q ∧ ¬ PoolMem A.p A.wp A.T m0.dmem q ∧
      ¬ InRange A.it 1 q ∧ AppMay S A m0 q) ∧
    (∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → A.FreshN (tb.idx + 1) m0 q) ∧
    (∀ t, tb.idx < t.idx → lineBlock (lines i) ∉ (A.g t).B) ∧
    (lineBlock (lines i) ∈ A.σ0.live → ¬ A.KeepBlk (lineBlock (lines i))) ∧
    (∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → ∀ t, tb.idx < t.idx → ¬ (A.g t).K q)
  lineSrc : 2 ≤ A.T → ∀ q, σd.own q ∨ (d.get? q).isNone → LineOff S (tb.idx + 1) A m0 q
  got : ∀ q, X.R q ∨ L.J tb.kind q ∨ low A.F S q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T m0.dmem q) ∨ Statics q →
    GotApart q 1
  jOwn : ∀ q, L.J tb.kind q → ¬ σd.own q
  jStack : ∀ q, wakeSt A.F (Sd + drainFrame) q → ¬ L.J tb.kind q
  jSpill : ∀ q, InRange (slot A.F 32) 24 q → ¬ L.J tb.kind q

/-- A byte the runtime may own after some tables is one the run may write. -/
theorem AGhost.FreshN.appMay {S n : Nat} {A : AGhost} {m0 : MachineData} {q : BitVec 64}
    (h : A.FreshN n m0 q) : AppMay S A m0 q := by
  rcases h with (h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl (.inr (.inr ⟨h2, i, hi, .inr h⟩)))))
  · exact .inr (.inr (.inr (.inl (.inl ⟨t, .inr (.inl h)⟩))))

end

section
variable [Host]

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- A block live at the entry whose bytes the runtime may have handed out is not one the run keeps
live: its first byte is the runtime's, unmapped, a worker's line's or an old chunks' buffer's, each
a live block's it then is, or in no live block. -/
theorem not_keepBlk {n : Nat} {b : BitVec 64 × Nat} (hb : b ∈ A.σ0.live)
    (hf : ∀ q, InRange b.1 b.2 q → A.FreshN n m0 q) : ¬ A.KeepBlk b := by
  rintro ⟨hpos, hbuf, hlin⟩
  have la : LiveApart A.σ0 m0.dmem := hpre.pro.pre.2.2.1
  have h0 : InRange b.1 b.2 b.1 := inRange_self hpos
  rcases hf _ h0 with (h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, h⟩
  · exact not_own_of_live la hb h0 h
  · exact isSome_not_isNone (InLive.mapped la ⟨b, hb, h0⟩) h
  · have hpos' : 0 < (A.lines0 i).2 := Nat.pos_of_ne_zero fun e ↦ by
      simp only [lineBlock, InRange, e, Nat.mul_zero] at h
      exact absurd h (Nat.not_lt_zero _)
    have hl0 := ((hpre.scratch h2).1 i hi).2.1 hpos'
    by_cases e : b = lineBlock (A.lines0 i)
    · exact hlin h2 i hi e
    · exact inRange_live_apart la hb hl0 e h0 h
  · obtain ⟨b', hb', hin⟩ := h
    have hbl : b' ∈ A.σ0.live := by
      obtain ⟨t', -, hbt⟩ := A.of_mem_Bd ((hpre.rtab t).bBuf b' hb')
      exact hpre.pro.bLive b' (A.mem_Bd (Nat.zero_le _) hbt)
    by_cases e : b = b'
    · exact hbuf t (e ▸ hb')
    · exact inRange_live_apart la hb hbl e h0 hin

/-- What table `tb`'s run writes that a later table may not hold, the table keeps: its `RowSet`
words, its old chunks' buffer and its old chunks. -/
theorem wr_kd (tb : Tbl) {q : BitVec 64} (h : (A.g tb).Wr tb A.sf q) : A.Kd tb q := by
  rcases h with h | h | ⟨c, hc, h⟩
  · exact ⟨tb, le_rfl, hpre.fpK tb q (hpre.fpHdr tb q h)⟩
  · exact hpre.hc0_kd tb h
  · exact (hpre.thyp tb).k_of_B ((hpre.rtab tb).bChunks c hc) h

/-- **The job's bytes at table `tb`'s dispatch's end** (`DRows`), from the link before the table at
the tasks' start `dS` (the runtime at `σL`, its GOT slots in place, the bytes unmapped at the
dispatch's entry `mE` still unmapped), what the dispatch leaves (`DState`: the tasks' end at `σT`,
the resize's and the copy's at `σ`, `C` chunks at `cp`, `dst` at `dp`) and its move to `d` (the
runtime at `σd`, live as `σ`, owning only what `σ` owns or the unmapped), the step's context `X` the
dispatch's. -/
theorem drows (tb : Tbl) {mE : MachineData} {dS : DataMem} {σL σT σ σd : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dT dC d : DataMem} {C : Nat} {X : BCtx} {tls : BitVec 64}
    (hC : C = chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0))
    (hl : Link rt S tb.idx A m0 σL dS)
    (hs : DState tb rt S mE σL dS A.F (A.Kd tb) (A.Zd tb) (A.Krd tb) (A.Bd tb) (A.g tb).Q
      (A.g tb).start tls A.sf (A.g tb).c0 (A.g tb).cp0 (A.g tb).hc0 σT hv dT σ hc cp dp dC d)
    (hm : DMove S A tb σL dS σd d) (hS : ∀ q, (mE.dmem.get? q).isNone → (dS.get? q).isNone)
    (gsL : GotSlots σL dS)
    (hσ : σd.live = σ.live ∧ ∀ q, σd.own q → σ.own q ∨ (dC.get? q).isNone)
    (hX : X.H = tb.H ∧ X.F = A.F ∧ X.sf = A.sf ∧ X.tls = A.it)
    (hXv : X.cp = hc.ptr ∧ X.C = C ∧ X.dcap = C ∧ X.dptr = dp ∧ X.tcap = hv.cap.toNat ∧ X.tptr = hv.ptr) :
    DRows S Sd tb A m0 σd X
      (tblLayout A.F (A.g tb).Q (A.g tb).start hv.ptr dp C cp (A.g tb).src (A.g tb).bytes) d := by
  obtain ⟨hXH, hXF, hXsf, hXt⟩ := hX
  have hz := hpre.zRows tb
  have hgot := hpre.gotFP tb
  obtain ⟨hXcp, hXC, hXdc, hXdp, hXtc, hXtp⟩ := hXv
  obtain ⟨eF, hF224, hlo, -⟩ := hpre.pro.nums
  have hF : FrameFit S A.F := (hpre.thyp tb).frame
  have hy := hpre.thyp tb
  have ht := hpre.rtab tb
  have hlp := hs.loop
  have ha := hs.ast
  set Q := (A.g tb).Q with hQ
  set start := (A.g tb).start with hstart
  set E := start + Q.rowsBefore Q.P 0 with hE
  have laσ : LiveApart σ dC := ha.rs.rt.2.1
  have laT : LiveApart σT dT := hlp.rt.2.1
  have laL : LiveApart σL mE.dmem := hlp.laL
  have hnone : ∀ {o : Option UInt8}, o.isSome → o.isNone → False := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none] at h2; rw [h2] at h1; cases h1
  -- What the resize keeps (`Krd`): `IN_TASK`, the cell, the statics, the pool's memory.
  have hKrdL : ∀ q, A.Krd tb q → ¬ InLive σ q := fun q h ↦ (ha.rs.keep q h).2.2.2
  have hitK : ∀ q, InRange A.it 1 q → A.Krd tb q := fun q h ↦ (hpre.pub tb).pubK q (.inr (.inl h))
  have hstK : ∀ q, Statics q → A.Krd tb q := fun q h ↦ (hpre.pub tb).pubK q (.inl h)
  have hlowL : ∀ q, low A.F S q → ¬ InLive σ q := fun q h ↦ (ha.rs.lowOk q h).2.2
  -- The pool's memory: live at the entry, in none of the table's blocks.
  have hpL : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T m0.dmem q →
      InLive σL q ∧ ∀ b ∈ A.Bd tb, ¬ InRange b.1 b.2 q := fun h2 q hp ↦ by
    obtain ⟨b0, hb0, hin0, hn⟩ := hpre.pool_live h2 hl hp
    refine ⟨⟨b0, hb0, hin0⟩, fun b hb ↦ ?_⟩
    obtain ⟨t, htt, hbt⟩ := A.of_mem_Bd hb
    exact notB_of_pool laL hb0 hin0 hn hb (hl.bLive t htt b hbt)
  -- A byte table `tb` keeps: not `σL`'s, data memory at the entry.
  have hKdL : ∀ q, A.Kd tb q → ¬ σL.own q ∧ (dS.get? q).isSome := fun q ⟨t, htt, hK⟩ ↦
    ⟨hl.own t htt q hK, hl.kept q (hy.keepMapped q ⟨t, htt, hK⟩)⟩
  -- The old chunks' buffer: live at the entry.
  have hbuf : ∀ q, InRegions ((A.g tb).hc0.block 24) q → InLive σL q := fun q ⟨b, hb, hin⟩ ↦ by
    obtain ⟨t, htt, hbt⟩ := A.of_mem_Bd (ht.bBuf b hb)
    exact ⟨b, hl.bLive t htt b hbt, hin⟩
  -- The chunks.
  have hposn : Q.tpos start (Q.idx Q.P 0) = E := Q.tpos_idx0 start Q.P (Nat.le_refl _)
  have hchunk : ∀ c < C, (cp c, tb.kind.size * 16384) ∈ σ.live := fun c hc ↦ by
    have h : (cp c, tb.tab.cb) ∈ σ.live := ha.chunks c (by rw [← hC]; exact hc)
    rwa [tb.cb_eq] at h
  have hrow : ∀ i, i < Q.tpos start (Q.idx Q.P 0) →
      i / 16384 < C ∧ ∀ q, rowReg tb.kind cp i q → InRange (cp (i / 16384)) (tb.kind.size * 16384) q := by
    intro i hi
    rw [hposn] at hi
    have hc : i / 16384 < C := by rw [hC]; unfold chunksOf; omega
    exact ⟨hc, fun q hq ↦ inBlock_inRange (row_inBlock tb.kind cp i (laσ.2.2 _ (hchunk _ hc)).2.1)
      (laσ.2.2 _ (hchunk _ hc)).2.1 hq⟩
  -- The chunks are apart from each other and from the chunks' `Vec`'s buffer.
  have hsep : ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q → ¬ InRegions (hc.block 24) q ∧
      ∀ c' < C, c' ≠ c → ¬ InRange (cp c') (tb.kind.size * 16384) q := fun c hc q hin ↦ by
    rw [← tb.cb_eq] at hin ⊢
    rw [hC] at hc ⊢
    exact ha.sep c hc q hin
  -- A chunk's byte live at the entry is one the table's run writes.
  have hchWr : ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q → InLive σL q →
      (A.g tb).Wr tb A.sf q := fun c hc q hin hL ↦ by
    rw [← tb.cb_eq] at hin
    by_cases hc0 : c < (A.g tb).c0
    · have e : cp c = (A.g tb).cp0 c := ha.old c hc0
      rw [e] at hin
      exact .inr (.inr ⟨c, hc0, hin⟩)
    · exact .inr (.inl (ha.new c (by simp only [RTabCtx]; omega) (by rw [← hC]; exact hc) q hin
        (InLive.mono hlp.liveL hL)))
  -- A chunk's byte: live at the entry, the runtime's or unmapped there, or the old buffer's.
  have hchSrc : ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q →
      InLive σL q ∨ σL.own q ∨ (dS.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q := by
    intro c hc q hin
    have hb : (cp c, tb.kind.size * 16384) ∈ σd.live := hσ.1 ▸ hchunk c hc
    by_cases hbL : (cp c, tb.kind.size * 16384) ∈ σL.live
    · exact .inl ⟨_, hbL, hin⟩
    · exact .inr (hm.grow _ hb hbL q hin)
  -- So no chunk holds a byte off `σL`, data memory at the entry, in no block live then or not kept.
  have hnch : ∀ q, ¬ σL.own q → (dS.get? q).isSome → (¬ InLive σL q ∨ ¬ A.Kd tb q) →
      ∀ c < C, ¬ InRange (cp c) (tb.kind.size * 16384) q := by
    intro q h1 h2 h3 c hc hin
    rcases hchSrc c hc q hin with h | h | h | h
    · rcases h3 with h3 | h3
      · exact h3 h
      · exact h3 (hpre.wr_kd tb (hchWr c hc q hin h))
    · exact h1 h
    · exact hnone h2 h
    · rcases h3 with h3 | h3
      · exact h3 (hbuf q h)
      · exact h3 (hpre.hc0_kd tb h)
  -- A byte of the table's `Rows`: in no live block at the entry, not `σL`'s, data memory.
  have hzOff : ∀ q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q →
      ¬ InLive σL q ∧ ¬ σL.own q ∧ (dS.get? q).isSome := fun q h ↦
    ⟨hl.zLive tb le_rfl q (hz q h), hKdL q (hy.zKeep q ⟨tb, le_rfl, hz q h⟩)⟩
  -- No chunk holds a byte of the pool's memory: it is live at the entry in a block none of the
  -- table's, mapped, not `σL`'s.
  have hchP : 2 ≤ A.T → ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q →
      ¬ PoolMem A.p A.wp A.T m0.dmem q := fun h2 c hc q hin hp ↦ by
    obtain ⟨hL, hnB⟩ := hpL h2 q hp
    rcases hchSrc c hc q hin with h | h | h | ⟨b, hb, h⟩
    · rcases hchWr c hc q hin h with h' | ⟨b, hb, h'⟩ | ⟨c', hc', h'⟩
      · exact (hzOff q h').1 hL
      · exact hnB b (ht.bBuf b hb) h'
      · exact hnB _ (ht.bChunks c' hc') h'
    · exact hL.not_own laL h
    · exact isSome_not_isNone (hl.kept q ((hpre.pool h2).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hp)) h
    · exact hnB b (ht.bBuf b hb) h
  have hhdr : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 32 → InRange (A.sf + BitVec.ofNat 64 (tb.H + o)) n q →
      InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q := fun hon h ↦ by
    rw [← add_ofNat_add_ofNat] at h
    exact inRange_shift h hon (by decide)
  -- The chunks' `Vec`'s bytes `between_spec` reads: its buffer's.
  have hcpBlk : ∀ q, InRange X.cp (24 * X.C) q → InRegions (hc.block 24) q := by
    intro q h
    rw [hXcp, hXC] at h
    have hCc : C ≤ hc.cap.toNat := by have := ha.capC; rw [hC]; exact this
    have hcap : hc.cap ≠ 0 := fun e ↦ by
      rw [e] at hCc; simp at hCc; subst hCc; unfold InRange at h; omega
    exact ⟨(hc.ptr, 24 * hc.cap.toNat), by simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton],
      Nat.lt_of_lt_of_le h (by omega)⟩
  -- A byte the chunks' `Vec`'s buffer holds is not `σL`'s, unmapped or a live non-buffer byte.
  have hnhc : ∀ q, ¬ σL.own q → (dS.get? q).isSome → ¬ InRegions ((A.g tb).hc0.block 24) q →
      ¬ InRegions (hc.block 24) q := by
    intro q h1 h2 h3 ⟨b, hb, hin⟩
    have hbl : b ∈ σd.live := hσ.1 ▸ (ha.live b hb).1
    by_cases hbL : b ∈ σL.live
    · exact (ha.fixed q (InLive.mono hlp.liveL ⟨b, hbL, hin⟩) h3).2.1 ⟨b, hb, hin⟩
    · rcases hm.grow b hbl hbL q hin with h | h | h
      · exact h1 h
      · exact hnone h2 h
      · exact h3 h
  -- The tasks' block: live after the resize, the runtime's or unmapped at the entry.
  have htk : ∀ q, InRegions (hv.block 32) q → InLive σ q ∧ (σL.own q ∨ (dS.get? q).isNone) := by
    intro q hq
    have hnb : ¬ InRegions ((A.g tb).hc0.block 24) q := fun ⟨b, hb, hin⟩ ↦
      (hlp.keep q (hy.k_of_B (ht.bBuf b hb) hin)).2.2 hq
    exact ⟨(ha.fixed q (inLive_of_block hlp.live hq) hnb).1, (hlp.freshT q hq).imp_right (hS q)⟩
  -- The sources: live after the resize, bytes the table keeps.
  have hsrc : ∀ q, SrcBytes tb.kind Q (A.g tb).src q → InLive σ q ∧ A.Kd tb q := by
    intro q hq
    have hj := hpre.job tb
    have hBin : ∀ {a : BitVec 64} {n : Nat},
        (∃ b ∈ A.Bd tb, InBlock b a n ∧ OtherBlk tb (A.g tb).hc0 (A.g tb).c0 (A.g tb).cp0 b) →
        InRange a n q → InLive σ q := fun ⟨b, hb, hi, hnb, _⟩ hq ↦ by
      have hbl := hlp.bLive b hb
      have hq' := inBlock_inRange hi (laT.2.2 b hbl).2.1 hq
      refine (ha.fixed q ⟨b, hbl, hq'⟩ fun ⟨b', hb', hin⟩ ↦ ?_).1
      exact inRange_live_apart laT hbl (hlp.bLive b' (ht.bBuf b' hb')) (by rintro rfl; exact hnb hb') hq' hin
    refine ⟨?_, ⟨tb, le_rfl, hpre.fpK tb q (hpre.fpSrc tb q hq)⟩⟩
    obtain ⟨p, hp, c, hc, h | h | h⟩ := hq
    · exact hBin (hj.vecB p hp c hc) h
    · exact hBin (hj.srcB p hp c hc) h
    · exact hBin (hj.offsB p hp c hc) h
  -- `dst`: live after the copy, the runtime's or unmapped at the entry, or the old buffer's.
  have hdst : ∀ q, InRange dp (8 * C) q → InLive σ q ∧
      (σL.own q ∨ (dS.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q) := by
    intro q hq
    rw [hC] at hq
    refine ⟨hs.dst.live q hq, ?_⟩
    rcases hs.dstF q hq with h | h | h
    · rcases hlp.ownL q h with h | h
      · exact .inl h
      · exact .inr (.inl (hS q h))
    · exact .inr (.inl (hS q h))
    · exact .inr (.inr h)
  have hdlt : 8 * C < 2 ^ 64 := by have := hs.dst.lt; rw [hC]; exact this
  -- **The job's bytes, by kind.**
  have hJ : ∀ q, (tblLayout A.F Q start hv.ptr dp C cp (A.g tb).src (A.g tb).bytes).J tb.kind q →
      InRange (slot A.F 56) 96 q ∨ InRange dp (8 * C) q ∨ InRegions (hv.block 32) q ∨
        SrcBytes tb.kind Q (A.g tb).src q ∨ ∃ c < C, InRange (cp c) (tb.kind.size * 16384) q :=
    fun q h ↦ tblLayout_J hs.le hlp.cap hdlt (fun i _ hi ↦ hrow i hi) h
  have hfrLow : ∀ q, InRange (slot A.F 56) 96 q → low A.F S q := fun q h ↦
    hF.low_of_frame (frame_of_inRange hF (inRange_shift h (by omega) (by decide)))
  -- A byte of the job but the frame's is live after the copy.
  have hJL : ∀ q, (tblLayout A.F Q start hv.ptr dp C cp (A.g tb).src (A.g tb).bytes).J tb.kind q →
      InRange (slot A.F 56) 96 q ∨ InLive σ q := fun q h ↦ by
    rcases hJ q h with h | h | h | h | ⟨c, hc, h⟩
    · exact .inl h
    · exact .inr (hdst q h).1
    · exact .inr (htk q h).1
    · exact .inr (hsrc q h).1
    · exact .inr ⟨_, hchunk c hc, h⟩
  -- A byte live after the copy is not `σd`'s.
  have hLd : ∀ q, InLive σ q → ¬ σd.own q := fun q h ho ↦ by
    rcases hσ.2 q ho with h' | h'
    · exact h.not_own laσ h'
    · exact hnone (h.mapped laσ) h'
  -- A frame word `between_spec` reads is `low`.
  have hbS : ∀ q, (∃ o ∈ bSlots, InRange (slot X.F o) 8 q) → low A.F S q := fun q ⟨o, ho, h⟩ ↦ by
    rw [hXF] at h
    obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
    simp only [bSlots, List.mem_cons, List.not_mem_nil, or_false] at ho
    exact hF.slot_low (by omega)
  -- A chunk's byte: none `JKeep` holds, ... (for `rows`).
  have hchK : ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q → ¬ JKeep (tb.idx + 1) A X q := by
    intro c hc q hin hk
    have hLq : InLive σ q := ⟨_, hchunk c hc, hin⟩
    rcases hk with hR | ⟨t, htt, hFP⟩ | hu | h | h | ⟨h2, h⟩ | h
    · rcases hR with h | h | h | h | h
      · exact hlowL q (hbS q h) hLq
      · rw [BCtx.r1, hXsf, hXH] at h
        obtain ⟨a1, a2, a3⟩ := hzOff q (hhdr (o := 8) (n := 24) (by omega) h)
        exact hnch q a2 a3 (.inl a1) c hc hin
      · rw [BCtx.lenA, hXsf, hXH] at h
        obtain ⟨a1, a2, a3⟩ := hzOff q (hhdr (o := 24) (n := 8) (by omega) h)
        exact hnch q a2 a3 (.inl a1) c hc hin
      · rw [hXt] at h
        exact hKrdL q (hitK q h) hLq
      · exact (hsep c hc q hin).1 (hcpBlk q h)
    · rcases hpre.fpKr tb t q (by omega) hFP with h | ⟨b, hb, hbq⟩
      · exact hKrdL q h hLq
      · obtain ⟨t', htt', hbt⟩ := A.of_mem_Bd hb
        exact hpre.fpWr tb t q (by omega) hFP (hchWr c hc q hin ⟨b, hl.bLive t' htt' b hbt, hbq⟩)
    · have hfr := hl.frame q (.inr hu)
      have := upper_nums hF224 hu
      exact hnch q hfr.1 (hl.kept q (hpre.pro.mapped (by omega) this.2)) (.inl hfr.2) c hc hin
    · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
      exact hlowL _ (hF.slot_low (by omega)) hLq
    · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
      exact hlowL _ (hF.slot_low (by omega)) hLq
    · exact hchP h2 c hc q hin ⟨h2, .inr (.inl h)⟩
    · exact hKrdL q (hstK q h) hLq
  -- A chunk's byte the run may write.
  have hchMay : ∀ c < C, ∀ q, InRange (cp c) (tb.kind.size * 16384) q → AppMay S A m0 q := by
    intro c hc q hin
    rcases hchSrc c hc q hin with h | h | h | h
    · exact .inr (.inr (.inr (.inl (.inl ⟨tb, hchWr c hc q hin h⟩))))
    · exact (hl.ownSub q h).appMay
    · exact .inr (.inl (kept_isNone hl.kept h))
    · exact .inr (.inr (.inr (.inl (.inl ⟨tb, .inr (.inl h)⟩))))
  -- The rows' addresses.
  have hrowN : ∀ i, i < Q.tpos start (Q.idx Q.P 0) →
      (rowAddr tb.kind cp i).toNat = (cp (i / 16384)).toNat + tb.kind.size * (i % 16384) ∧
        (cp (i / 16384)).toNat + tb.kind.size * 16384 ≤ 2 ^ 64 ∧
        tb.kind.size * (i % 16384) + tb.kind.size ≤ tb.kind.size * 16384 := by
    intro i hi
    have hw : (cp (i / 16384)).toNat + tb.kind.size * 16384 ≤ 2 ^ 64 :=
      (laσ.2.2 _ (hchunk _ (hrow i hi).1)).2.1
    have h1 : tb.kind.size * (i % 16384) + tb.kind.size ≤ tb.kind.size * 16384 := by
      have := Nat.mul_le_mul_left tb.kind.size (show i % 16384 + 1 ≤ 16384 by omega)
      rwa [Nat.mul_succ] at this
    refine ⟨?_, hw, h1⟩
    unfold rowAddr
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hs4 := tb.kind_pc
    have : tb.kind.size * (i % 16384) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩, fun q ⟨i, h0, hi, hr⟩ ↦ ?_,
    fun h2 lines hts i hi ↦ ?_, fun h2 q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq hJq ↦ ?_,
    fun q hq hJq ↦ ?_⟩
  · -- apart: two rows of one chunk at different offsets, or of two chunks.
    have hi1 : i < Q.tpos start (Q.idx Q.P 0) := hi
    have hi1' : i' < Q.tpos start (Q.idx Q.P 0) := hi'
    obtain ⟨hc, hin⟩ := hrow i hi1
    obtain ⟨hc', hin'⟩ := hrow i' hi1'
    change InRange (rowAddr tb.kind cp i) tb.kind.size q at hq
    change InRange (rowAddr tb.kind cp i') tb.kind.size q at hq'
    by_cases e : i / 16384 = i' / 16384
    · obtain ⟨a1, a2, a3⟩ := hrowN i hi1
      obtain ⟨b1, b2, b3⟩ := hrowN i' hi1'
      rw [e] at a1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq hq'
      have hm' : i % 16384 ≠ i' % 16384 := fun h ↦ hne (by omega)
      rcases Nat.lt_or_gt_of_ne hm' with h | h
      · have := Nat.mul_le_mul_left tb.kind.size (show i % 16384 + 1 ≤ i' % 16384 by omega)
        rw [Nat.mul_succ] at this
        omega
      · have := Nat.mul_le_mul_left tb.kind.size (show i' % 16384 + 1 ≤ i % 16384 by omega)
        rw [Nat.mul_succ] at this
        omega
    · exact (hsep _ hc q (hin q hq)).2 _ hc' (Ne.symm e) (hin' q hq')
  · -- The cell is a byte the resize keeps, in no live block.
    obtain ⟨hc, hin⟩ := hrow i hi
    exact hKrdL _ ((hpre.pub tb).pubK _ (.inr (.inr (inRange_off0 hj (by decide)))))
      ⟨_, hchunk _ hc, hin _ hq⟩
  · -- rows
    obtain ⟨hc, hin⟩ := hrow i hi
    have hq := hin q hr
    have hLq : InLive σ q := ⟨_, hchunk _ hc, hq⟩
    exact ⟨hchK _ hc q hq, fun h2 hp ↦ hchP h2 _ hc q hq hp, fun h ↦ hlowL q h hLq,
      fun h ↦ hKrdL q (hitK q h) hLq, hchMay _ hc q hq⟩
  · -- lines: the workers' lines are the entry's, whose cells the dispatch does not write.
    obtain ⟨l0, hts0, hlo0, hfr0⟩ := hl.scratch h2
    have hcell : ∀ j < A.T, ∀ q, InRange (scratchCell (A.tbs j) A.off) scratchCellBytes q →
        ¬ DW S A tb σL dS q := by
      intro j hj q hq hw
      obtain ⟨a1, -, a3, a4, a5, -⟩ := hlo0 j hj q (.inl hq)
      have hm' : (dS.get? q).isSome := mapped_of_inRange (hts0 j hj).1.2.2.2.2.2.2.2.2.1 hq
      rcases hw with h | h | h | h | h | h | ⟨-, h⟩
      · exact a1 h
      · exact ((hts0 j hj).2.2.2 q hq).1 h
      · exact hnone hm' h
      · obtain ⟨t, htt, hK⟩ := hpre.hdr_kd tb h; exact a3 t htt hK
      · obtain ⟨t, htt, hK⟩ := hpre.hc0_kd tb h; exact a3 t htt hK
      · exact a5 h
      · exact a4 ((poolMem_congr (hl.poolArr h2) q).mp h)
    have e : lines i = l0 i := TlsScratch.unique hts (TlsScratch.keep hts0 hm.kept hm.same hcell) hi
    -- A byte of the scratch: off `σL`, data memory at the entry, not one the table keeps.
    have hoff : ∀ q, InScratch (scratchCell (A.tbs i) A.off) (l0 i) q →
        ¬ σL.own q ∧ (dS.get? q).isSome ∧ ¬ A.Kd tb q ∧ LineOff S tb.idx A m0 q := by
      intro q hq
      have hlo := hlo0 i hi q hq
      refine ⟨?_, ?_, fun ⟨t, htt, hK⟩ ↦ hlo.2.2.1 t htt hK, hlo⟩
      · rcases hq with hq | hq
        · exact ((hts0 i hi).2.2.2 q hq).1
        · have hpos : 0 < (l0 i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            simp only [lineBlock, InRange, h0, Nat.mul_zero] at hq
            exact absurd hq (Nat.not_lt_zero _)
          exact InLive.not_own laL ⟨_, (hts0 i hi).2.1 hpos, hq⟩
      · rcases hq with hq | hq
        · exact mapped_of_inRange (hts0 i hi).1.2.2.2.2.2.2.2.2.1 hq
        · exact mapped_of_inRange (hts0 i hi).1.2.2.2.2.2.2.2.1 hq
    have hf1 := hfr0 i hi
    have hf2 : lineBlock (l0 i) ∈ A.σ0.live → ¬ A.KeepBlk (lineBlock (l0 i)) := fun hb ↦
      hpre.not_keepBlk hb (hf1 · ·)
    rw [e]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ (hf1 q hq).succ, fun t htt hb ↦ ?_, hf2,
      fun q hq t htt ↦ (hoff q hq).2.2.2.2.2.1 t (by omega)⟩
    · obtain ⟨h1, h2', h3, b1, b2, b3, b4, b5, -⟩ := hoff q hq
      have hdstOff : InRange dp (8 * C) q → False := fun h ↦ by
        rcases (hdst q h).2 with h | h | h
        · exact h1 h
        · exact hnone h2' h
        · exact h3 (hpre.hc0_kd tb h)
      have htkOff : InRegions (hv.block 32) q → False := fun h ↦ by
        rcases (htk q h).2 with h | h
        · exact h1 h
        · exact hnone h2' h
      refine ⟨fun hJq ↦ ?_, fun hk ↦ ?_, fun hf ↦ ?_, b1, b4, b5, ?_⟩
      · rcases hJ q hJq with h | h | h | h | ⟨c, hc, h⟩
        · exact b1 (hfrLow q h)
        · exact hdstOff h
        · exact htkOff h
        · exact h3 (hsrc q h).2
        · exact hnch q h1 h2' (.inr h3) c hc h
      · rcases hk with hR | ⟨t, htt, hFP⟩ | hu | h | h | ⟨hT, h⟩ | h
        · rcases hR with h | h | h | h | h
          · exact b1 (hbS q h)
          · rw [BCtx.r1, hXsf, hXH] at h
            exact h3 ⟨tb, le_rfl, hpre.fpK tb q (hpre.fpHdr tb q (hhdr (o := 8) (n := 24) (by omega) h))⟩
          · rw [BCtx.lenA, hXsf, hXH] at h
            exact h3 ⟨tb, le_rfl, hpre.fpK tb q (hpre.fpHdr tb q (hhdr (o := 24) (n := 8) (by omega) h))⟩
          · rw [hXt] at h
            exact b5 h
          · exact hnhc q h1 h2' (fun h ↦ h3 (hpre.hc0_kd tb h)) (hcpBlk q h)
        · exact b3 t (by omega) (hpre.fpK t q hFP)
        · exact b2 hu
        · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
          exact b1 (hF.slot_low (by omega))
        · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
          exact b1 (hF.slot_low (by omega))
        · exact b4 ⟨hT, .inr (.inl h)⟩
        · exact h3 (hpre.kd_of_krd (hstK q h))
      · rcases hf with ⟨-, h⟩ | ⟨ht', h⟩
        · rw [hXdc, hXdp] at h
          exact hdstOff h
        · rw [hXtc] at ht'
          rw [hXtc, hXtp] at h
          have hcap : hv.cap ≠ 0 := fun e ↦ ht' (by rw [e]; rfl)
          exact htkOff ⟨(hv.ptr, 32 * hv.cap.toNat),
            by simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton], h⟩
      · rcases hq with hq | hq
        · exact .inr (.inr (.inr (.inl (.inr (.inr ⟨h2, i, hi, .inl hq⟩)))))
        · exact (hf1 q hq).appMay
    · -- No later table keeps the lines' block live: its first byte would be kept.
      obtain ⟨hpos, hk⟩ := (hpre.thyp t).bKeep _ (A.mem_Bd le_rfl hb)
      obtain ⟨t', htt', hK⟩ := hk 0 hpos
      have hin : InScratch (scratchCell (A.tbs i) A.off) (l0 i)
          ((lineBlock (l0 i)).1 + BitVec.ofNat 64 0) := .inr (by rw [add_ofNat_zero]; exact inRange_self hpos)
      exact (hoff _ hin).2.2.2.2.2.1 t' (by omega) hK
  · -- lineSrc: a byte the runtime owns or unmapped is the runtime's or unmapped at the entry, or
    -- the old buffer's.
    have hsr : σL.own q ∨ (dS.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q := by
      rcases hq with h | h
      · exact hm.own q h
      · exact .inr (.inl (kept_isNone hm.kept h))
    rcases hsr with h | h | h
    · exact ⟨fun hl' ↦ (hl.frame q (.inl hl')).1 h, fun hu ↦ (hl.frame q (.inr hu)).1 h,
        fun t htt hK ↦ hl.own t (by omega) q hK h,
        fun hp ↦ (hKdL q (hpre.pool_kd h2 tb hp)).1 h,
        fun hi' ↦ (hKdL q (hpre.kd_of_krd (hitK q hi'))).1 h,
        gotApart_one fun l hl' j hj e ↦ (gsL.1 l hl').2.2 j hj (by rw [e]; exact h)⟩
    · refine ⟨fun hl' ↦ ?_, fun hu ↦ ?_, fun t htt hK ↦ hnone (hKdL q ⟨t, by omega, hK⟩).2 h,
        fun hp ↦ hnone (hKdL q (hpre.pool_kd h2 tb hp)).2 h,
        fun hi' ↦ hnone (hKdL q (hpre.kd_of_krd (hitK q hi'))).2 h,
        gotApart_one fun l hl' j hj e ↦ hnone (by rw [← e]; exact (gsL.1 l hl').1.1 j hj) h⟩
      · have := low_nums hF hl'
        exact hnone (hl.kept q (hpre.pro.mapped this.1 (by omega))) h
      · have := upper_nums hF224 hu
        exact hnone (hl.kept q (hpre.pro.mapped (by omega) this.2)) h
    · have hK := hpre.hc0_kd tb h
      exact ⟨hy.keepLow q hK, fun hu ↦ (hpre.k_off hK).1 (hpre.upper_232 hu),
        fun t htt hK' ↦ hpre.kBuf tb t q (by omega) hK' h,
        fun hp ↦ by obtain ⟨b, hb, h'⟩ := h; exact (hpL h2 q hp).2 b (ht.bBuf b hb) h',
        fun hi' ↦ by obtain ⟨t, htt, hZ⟩ := ht.zKr q (hitK q hi'); exact hl.zLive t htt q hZ (hbuf q h),
        InLive.gotApart gsL (hbuf q h)⟩
  · -- got
    have gsσ : GotSlots σ dC := ha.rs.rt.2.2
    rcases hq with hR | hJq | hlw | ⟨h2, hp⟩ | hst
    · rcases hR with h | h | h | h | h
      · exact GotApart.byte hy.got (hbS q h)
      · rw [BCtx.r1, hXsf, hXH] at h
        exact hgot q (hpre.fpHdr tb q (hhdr (o := 8) (n := 24) (by omega) h))
      · rw [BCtx.lenA, hXsf, hXH] at h
        exact hgot q (hpre.fpHdr tb q (hhdr (o := 24) (n := 8) (by omega) h))
      · rw [hXt] at h
        rw [eq_of_inRange_one h]
        exact (hpre.pub tb).pub.itGot
      · obtain ⟨b, hb, hin⟩ := hcpBlk q h
        exact InLive.gotApart gsσ ⟨b, (ha.live b hb).1, hin⟩
    · rcases hJ q hJq with h | h | h | h | ⟨c, hc, h⟩
      · exact GotApart.byte hy.got (hfrLow q h)
      · exact InLive.gotApart gsσ (hdst q h).1
      · obtain ⟨b, hb, hin⟩ := h
        exact InLive.gotApart hlp.rt.2.2 ⟨b, (hlp.live b hb).1, hin⟩
      · exact hgot q (hpre.fpSrc tb q h)
      · exact InLive.gotApart gsσ ⟨_, hchunk c hc, h⟩
    · exact GotApart.byte hy.got hlw
    · exact gotApart_one fun l hl' j hj e ↦ (hpre.pool h2).got l hl' j hj (by rw [e]; exact hp)
    · exact hgot q (hpre.fpPub tb q (.inl hst))
  · -- jOwn
    rcases hJL q hq with h | h
    · exact (hm.low q (hfrLow q h)).1
    · exact hLd q h
  · -- jStack: the frame's words are above `drain`'s stack, the rest live.
    rcases hJL q hJq with h | h
    · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
      exact slot_not_wakeSt hF (hpre.pub tb).sd (by omega) hq
    · exact hlowL q (wakeSt_low hF (hpre.pub tb).sd hq) h
  · -- jSpill: the spill slot is below the frame's words `F + 56`, and `low`.
    rcases hJL q hJq with h | h
    · have hhi := hF.hi
      have a := toNat_of_inRange (by rw [hF.slot_toNat (by omega)]; omega) hq
      have b := toNat_of_inRange (by rw [hF.slot_toNat (by omega)]; omega) h
      rw [hF.slot_toNat (by omega)] at a b
      omega
    · exact hlowL q (hF.low_of_frame (frame_of_inRange hF (inRange_shift hq (by omega) (by decide)))) h

end AppendPre

end

end

end ProverX64V3Clmul.Trace.Append
