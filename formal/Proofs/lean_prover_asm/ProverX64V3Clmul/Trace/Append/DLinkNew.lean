module

public import ProverX64V3Clmul.Trace.Append.DLinkB

/-!
# What a table's dispatch has made of the table (x86-64)

`AppendPre.jnew`: at table `tb`'s dispatch's end (`DFin`), from a start where the table's bytes were the
entry's (`Todo`), the table's chunks' `Vec` and chunks (`TabSt`), and what the dispatch kept
(`TabStep`). The resize and the copy leave the table's state (`AState`); its bytes, the step's frees
and every new block are the table's at the start or bytes that the runtime owned then or that were
unmapped (`hsrc`), so none of them is a byte the other tables or the frame hold.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

public section

section
variable [Host]

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- **The table at its dispatch's end** (`DFin`): `TabSt` and, with the step's context `AGhost.bctx`,
`TabStep` from the dispatch's start. -/
theorem tabSt_end (tb : Tbl) {mE : MachineData} {dS : DataMem} {σL : RtState} {tls : BitVec 64} {σT : RtState}
    {hv : VecHdr} {dT : DataMem} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dC : DataMem} {W : BitVec 64 → Prop} {σd : RtState} {d : DataMem}
    (h : DFin rt S Sw A m0 tb mE dS σL tls σT hv dT σ hc cp dp dC W σd d)
    (hT : Todo S tb.idx A m0 σL dS) (pp : BitVec 64) :
    TabSt S tb A m0 hc cp σd d ∧ TabStep S tb A m0 σL dS (A.bctx tb pp hv hc dp) hc cp σd d := by
  have hl := h.link
  have hlp := h.ds.loop
  have ha := h.ds.ast
  have hr := hpre.rtab tb
  have h0 := hpre.c0_le tb
  have hWr := hT tb le_rfl
  have hF : FrameFit S A.F := (hpre.thyp tb).frame
  have laL : LiveApart σL mE.dmem := hlp.laL
  have laT : LiveApart σT dT := hlp.rt.2.1
  have laC : LiveApart σ dC := ha.rs.rt.2.1
  have lad : LiveApart σd d := h.rt.2.1
  have hcapC : chunksOf (A.g tb).E ≤ hc.cap.toNat := ha.capC
  have h63 : 24 * hc.cap.toNat < 2 ^ 63 := ha.cap63
  have hnone : ∀ {o : Option UInt8}, o.isSome → o.isNone → False := fun h1 h2 ↦ isSome_not_isNone h1 h2
  have hnS : ∀ {q : BitVec 64}, (mE.dmem.get? q).isNone → (dS.get? q).isNone := fun {q} hq ↦ by
    cases e : dS.get? q with
    | none => rfl
    | some v =>
      have := (h.mapped q).mp (by rw [e]; rfl)
      exact (hnone this hq).elim
  -- The workers' array, at the copy's end as at the start.
  have hpa : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → dC.get? q = dS.get? q := fun h2 q hq ↦
    have hp := hpre.pool_ds tb h2 hl h.ds ⟨h2, .inr (.inl hq)⟩
    (hp.2.2.2.2.2.trans hp.2.2.1).trans ((h.arrE h2 q hq).trans (hl.poolArr h2 q hq).symm)
  have hm : DMove S A tb σL dS σd d := dmove_of_dstate h.ds h.mapped h.kept h.same h.w hpa h.hσ
  -- The old buffer and the old chunks are live at the start.
  have hbL : ∀ {b : BitVec 64 × Nat}, b ∈ A.Bd tb → b ∈ σL.live := fun hb ↦ by
    obtain ⟨t, ht, hbt⟩ := A.of_mem_Bd hb
    exact hl.bLive t ht _ hbt
  have hbufL : ∀ q, InRegions ((A.g tb).hc0.block 24) q → InLive σL q := fun q ⟨b, hb, hin⟩ ↦
    ⟨b, hbL (hr.bBuf b hb), hin⟩
  have hhdrL : ∀ q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q → ¬ InLive σL q := fun q hq ↦
    hl.zLive tb le_rfl q (hpre.zRows tb q hq)
  -- What the resize and the copy take as fresh.
  have hgr : ∀ q, σT.own q ∨ (mE.dmem.get? q).isNone ∨ InRegions ((A.g tb).hc0.block 24) q →
      InRegions ((A.g tb).hc0.block 24) q ∨ σL.own q ∨ (dS.get? q).isNone := fun q hq ↦ by
    rcases hq with h1 | h1 | h1
    · rcases hlp.ownL q h1 with h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr (hnS h2))
    · exact .inr (.inr (hnS h1))
    · exact .inl h1
  -- The table's bytes: its own at the start, or the runtime's or unmapped then.
  have hsrc : ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q →
      (A.g tb).Wr tb A.sf q ∨ σL.own q ∨ (dS.get? q).isNone := by
    rintro q (hq | ⟨b, hb, hin⟩ | ⟨c, hc', hq⟩)
    · exact .inl (.inl hq)
    · have hbσ := (ha.live b hb).1
      by_cases hbT : b ∈ σT.live
      · by_cases ho : InRegions ((A.g tb).hc0.block 24) q
        · exact .inl (.inr (.inl ho))
        · exact absurd ⟨b, hb, hin⟩ (ha.fixed q ⟨b, hbT, hin⟩ ho).2.1
      · exact (hgr q (ha.growR b hbσ hbT q hin)).imp_left fun h1 ↦ .inr (.inl h1)
    · have hbσ : (cp c, tb.tab.cb) ∈ σ.live := ha.chunks c hc'
      by_cases hc0 : c < (A.g tb).c0
      · have e : cp c = (A.g tb).cp0 c := ha.old c hc0
        rw [e] at hq
        exact .inl (.inr (.inr ⟨c, hc0, hq⟩))
      · by_cases hbT : (cp c, tb.tab.cb) ∈ σT.live
        · exact .inl (.inr (.inl (ha.new c (Nat.le_of_not_lt hc0) hc' q hq ⟨_, hbT, hq⟩)))
        · exact (hgr q (ha.growR _ hbσ hbT q hq)).imp_left fun h1 ↦ .inr (.inl h1)
  -- The step's frees: the same.
  have hcapv : ∀ q, (A.bctx tb pp hv hc dp).tcap ≠ 0 → InRange hv.ptr (32 * hv.cap.toNat) q →
      InRegions (hv.block 32) q := fun q hcap hq ↦ by
    have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by show hv.cap.toNat = 0; rw [e]; rfl)
    exact ⟨(hv.ptr, 32 * hv.cap.toNat), by
      simp only [VecHdr.block, hcap', ↓reduceIte, List.mem_singleton], hq⟩
  have hfr : ∀ q, (A.bctx tb pp hv hc dp).Freed q →
      InRegions ((A.g tb).hc0.block 24) q ∨ σL.own q ∨ (dS.get? q).isNone := by
    rintro q (⟨-, hq⟩ | ⟨hcap, hq⟩)
    · exact hgr q (h.ds.dstF q hq)
    · exact .inr ((hlp.freshT q (hcapv q hcap hq)).imp_right hnS)
  -- Such bytes are off the frame, `IN_TASK`, the pool, the workers' lines and the later tables.
  have hKl : ∀ q, (∃ t : Tbl, tb.idx ≤ t.idx ∧ (A.g t).K q) → ¬ (σL.own q ∨ (dS.get? q).isNone) :=
    fun q ⟨t, ht, hK⟩ ho ↦ ho.elim (hl.own t ht q hK) fun h1 ↦
      hnone (hl.kept q ((hpre.thyp .xor).keepMapped q ⟨t, Nat.zero_le _, hK⟩)) h1
  have hsoff : ∀ q, (A.g tb).Wr tb A.sf q ∨ σL.own q ∨ (dS.get? q).isNone → ¬ low A.F S q ∧
      ¬ InRange A.it 1 q ∧ (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q) ∧
      (2 ≤ A.T → ∀ l, TlsScratch σL A.T A.tbs A.off l dS → ∀ i < A.T,
        ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) ∧
      ∀ t, tb.idx < t.idx → ¬ (A.g t).Wr t A.sf q := fun q hq ↦ by
    rcases hq with hq | hq
    · have a := (hWr q hq).2
      exact ⟨a.low, a.it, a.pool, a.lines, fun t ht ↦ hpre.wrApart tb t q (fun e ↦ by subst e; omega) hq⟩
    · refine ⟨fun hlo ↦ ?_, fun hit ↦ ?_, fun h2 hp ↦ ?_, fun h2 l hts i hi hin ↦ ?_, fun t ht hw ↦ ?_⟩
      · have hn := low_nums hF hlo
        have hmS : (dS.get? q).isSome := hl.kept q (hpre.pro.mapped hn.1 (by omega))
        exact hq.elim (hl.frame q (.inl hlo)).1 fun h1 ↦ hnone hmS h1
      · rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hit] at hq
        exact hKl _ (hpre.it_kd tb) hq
      · obtain ⟨b, hb, hin, -⟩ := hpre.pool_live h2 hl hp
        have hL : InLive σL q := ⟨b, hb, hin⟩
        exact hq.elim (hL.not_own laL) fun h1 ↦ hnone ((h.mapped q).mpr (hL.mapped laL)) h1
      · have hpos : 0 < (l i).2 := by
          by_contra hz
          simp only [lineBlock, lineBytes] at hin
          unfold InRange at hin
          omega
        have hL : InLive σL q := ⟨_, (hts i hi).2.1 hpos, hin⟩
        exact hq.elim (hL.not_own laL) fun h1 ↦ hnone ((h.mapped q).mpr (hL.mapped laL)) h1
      · obtain ⟨t', ht', hK⟩ := hpre.wr_kd t hw
        exact hKl q ⟨t', by omega, hK⟩ hq
  -- A byte the dispatch does not write.
  have hsame : ∀ q, ¬ σL.own q → (dS.get? q).isSome → ¬ low A.F S q → ¬ InRange A.it 1 q →
      (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q) → ¬ (A.g tb).Wr tb A.sf q → d.get? q = dS.get? q :=
    fun q h1 h2 h3 h4 h5 h6 ↦ hm.same q fun hw ↦ by
      rcases hw with h' | h' | h' | h' | h' | h' | ⟨h2', h'⟩
      · exact h3 h'
      · exact h1 h'
      · exact hnone h2 h'
      · exact h6 (.inl (hdr_wr h'))
      · exact h6 (.inr (.inl h'))
      · exact h4 h'
      · exact h5 h2' ((poolMem_congr (hl.poolArr h2') q).mp h')
  -- The workers' cells, so their lines.
  have hlin : 2 ≤ A.T → ∀ l', TlsScratch σd A.T A.tbs A.off l' d →
      ∃ l, TlsScratch σL A.T A.tbs A.off l dS ∧ ∀ i < A.T, l' i = l i := fun h2 l' h' ↦ by
    obtain ⟨l0, hts0, hoff, -⟩ := hl.scratch h2
    refine ⟨l0, hts0, fun i hi ↦ lines_same hts0 h' (fun j hj q hq ↦ ?_) hi⟩
    have hL := hoff j hj q (.inl hq)
    refine hsame q ((hts0 j hj).2.2.2 q hq).1 (mapped_of_inRange (hts0 j hj).1.2.2.2.2.2.2.2.2.1 hq) hL.1
      hL.2.2.2.2.1 (fun _ ↦ hL.2.2.2.1) fun hw ↦ ?_
    obtain ⟨t', ht', hK⟩ := hpre.wr_kd tb hw
    exact hL.2.2.1 t' ht' hK
  -- A byte off the runtime at the start, data memory, none of the old buffer's: off it at the end.
  have hown : ∀ q, ¬ σL.own q → (dS.get? q).isSome → ¬ InRegions ((A.g tb).hc0.block 24) q → ¬ σd.own q :=
    fun q h1 h2 h3 ho ↦ (hm.own q ho).elim h1 fun h' ↦ h'.elim (hnone h2) h3
  have hnl : ∀ q, ¬ σL.own q → (dS.get? q).isSome → ¬ InRegions ((A.g tb).hc0.block 24) q →
      ¬ InLive σL q → ¬ InLive σd q := fun q h1 h2 h3 h4 ⟨b, hb, hin⟩ ↦ by
    by_cases hbL' : b ∈ σL.live
    · exact h4 ⟨b, hbL', hin⟩
    · exact (hm.grow b hb hbL' q hin).elim h1 fun h' ↦ h'.elim (hnone h2) h3
  -- The table's header: in no live block.
  have hdrOff : ∀ q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q →
      ¬ σd.own q ∧ (d.get? q).isSome ∧ ¬ InLive σd q := fun q hq ↦ by
    have a := (hWr q (.inl hq)).2
    have hno : ¬ InRegions ((A.g tb).hc0.block 24) q := fun ho ↦ hhdrL q hq (hbufL q ho)
    exact ⟨hown q a.own a.mapped hno, hm.kept q a.mapped, hnl q a.own a.mapped hno (hhdrL q hq)⟩
  -- The table's blocks, live.
  have hblk : ∀ q, InRegions (hc.block 24) q ∨ (∃ c < chunksOf (A.g tb).E, InRange (cp c) tb.tab.cb q) →
      InLive σ q := by
    rintro q (⟨b, hb, hin⟩ | ⟨c, hc', hq⟩)
    · exact ⟨b, (ha.live b hb).1, hin⟩
    · exact ⟨_, ha.chunks c hc', hq⟩
  have hOff : ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q → AOff S A m0 σd d q := fun q hq ↦ by
    obtain ⟨o1, o2, o3, o4, -⟩ := hsoff q (hsrc q hq)
    have h1 : ¬ σd.own q ∧ (d.get? q).isSome := by
      rcases hq with hq | hq
      · exact ⟨(hdrOff q hq).1, (hdrOff q hq).2.1⟩
      · have hL : InLive σd q := (inLive_congr h.hσ.1).mpr (hblk q hq)
        exact ⟨hL.not_own lad, hL.mapped lad⟩
    refine ⟨h1.1, h1.2, o1, o2, o3, fun h2 l' h' i hi hin ↦ ?_⟩
    obtain ⟨l, hts, he⟩ := hlin h2 l' h'
    rw [he i hi] at hin
    exact o4 h2 l hts i hi hin
  -- From the copy's end, the table's bytes are kept.
  have hdC : ∀ q, tb.Own A.sf hc cp (chunksOf (A.g tb).E) q → ¬ σ.own q → (dC.get? q).isSome →
      d.get? q = dC.get? q := fun q hq h1 h2 ↦ h.same q fun hw ↦ by
    obtain ⟨o1, o2, o3, -, -⟩ := hsoff q (hsrc q hq)
    rcases h.w q hw with h' | h' | ⟨h2', h'⟩ | h' | h'
    · exact o1 h'
    · exact o2 h'
    · exact o3 h2' ((poolMem_congr (fun q hq ↦ (hpa h2' q hq).trans (hl.poolArr h2' q hq)) q).mp h')
    · exact h1 h'
    · exact hnone h2 h'
  have hdH : ∀ i < 24, d.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) =
      dC.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := ha.rs.hdrOk (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) (inRange_off0 hi (by decide))
    exact hdC _ (Tbl.Own.hdr (by omega)) hq.2.1 hq.1
  have hdB : ∀ q, InRegions (hc.block 24) q ∨ (∃ c < chunksOf (A.g tb).E, InRange (cp c) tb.tab.cb q) →
      d.get? q = dC.get? q := fun q hq ↦
    hdC q (.inr hq) ((hblk q hq).not_own laC) ((hblk q hq).mapped laC)
  have hdE : ∀ c < chunksOf (A.g tb).E, ∀ i < 24, d.get? (centry hc.ptr c + BitVec.ofNat 64 i) =
      dC.get? (centry hc.ptr c + BitVec.ofNat 64 i) := fun c hc' i hi ↦
    hdB _ (.inl (centry_inBlock (by omega) hi h63))
  -- The tasks' loop keeps the old buffer and the old chunks.
  have hdT : ∀ q, (A.g tb).Wr tb A.sf q → dT.get? q = m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨e, a⟩ := hWr q hq
    exact (hlp.same q fun hw ↦ hw.elim a.low fun h' ↦ h'.elim a.own fun h' ↦
      hnone a.mapped (hnS h')).trans e
  have hhdr : TabHdr tb A.sf (A.g tb) m0.dmem hc cp d :=
    { vec := ⟨ha.vec.1.of_agree fun i hi ↦ hdH i (by omega), ha.vec.2.of_agree fun i hi ↦ by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
        show d.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) =
          dC.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
        rw [add_ofNat_add_ofNat]
        exact hdH _ (by omega)⟩
      nch := ha.len.of_agree fun i hi ↦ by
        show d.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
          dC.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
        rw [add_ofNat_add_ofNat]
        exact hdH _ (by omega)
      capC := hcapC
      cap63 := h63
      old := ha.old
      ptrs := fun c hc' ↦ (ha.ptrs c hc').of_agree fun i hi ↦ by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
        exact hdE c hc' _ (by omega)
      caps := fun c hc0 hc' ↦ (ha.fresh c hc0 hc').1.of_agree fun i hi ↦ hdE c hc' i (by omega)
      ents := fun c hc0 i hi _ ↦ (hdE c (by omega) i hi).trans ((ha.ents c hc0 (Nat.lt_of_lt_of_le hc0 h0) i hi).trans
        (hdT _ (.inr (.inl (centry_inBlock (Nat.lt_of_lt_of_le hc0 hr.c0cap) hi hr.cap63)))))
      oldRows := fun c hc0 q hq _ ↦ by
        refine (hdB q (.inr ⟨c, by omega, hq⟩)).trans ?_
        have e : cp c = (A.g tb).cp0 c := ha.old c hc0
        rw [e] at hq
        have hwr : (A.g tb).Wr tb A.sf q := .inr (.inr ⟨c, hc0, hq⟩)
        have hbc := hbL (hr.bChunks c hc0)
        have hL : InLive σL q := ⟨_, hbc, hq⟩
        have hLT : InLive σT q := hL.mono hlp.liveL
        have a := (hWr q hwr).2
        refine (ha.same q fun hw ↦ ?_).trans (hdT q hwr)
        rcases hw with h' | h' | h' | h' | ⟨b, hb, h'⟩
        · exact a.low h'
        · exact hhdrL q (hdr_wr h') hL
        · exact hLT.not_own laT h'
        · exact hnone a.mapped (hnS h')
        · exact inRange_live_apart laL hbc (hbL (hr.bBuf b hb))
            (fun e ↦ hr.chunkNe c hc0 (e.trans (mem_block24 hb))) hq h' }
  -- The step's frees are none of the table's bytes.
  have hfO : ∀ q, (A.bctx tb pp hv hc dp).Freed q → ¬ tb.Own A.sf hc cp (chunksOf (A.g tb).E) q := by
    intro q hf hq
    rcases hq with hq | hq
    · have a := (hWr q (.inl hq)).2
      exact (hfr q hf).elim (fun h' ↦ hhdrL q hq (hbufL q h')) fun h' ↦ h'.elim a.own (hnone a.mapped)
    · rcases hf with ⟨-, hf⟩ | ⟨hcap, hf⟩
      · rcases hq with hq | ⟨c, hc', hq⟩
        · exact (h.ds.dstOk q hf).1 hq
        · exact h.ds.dst.noChunk q hf c hc' hq
      · have hin := hcapv q hcap hf
        have hLT : InLive σT q := by
          obtain ⟨b, hb, h'⟩ := hin
          exact ⟨b, (hlp.live b hb).1, h'⟩
        have hfs := (hlp.freshT q hin).imp_right hnS
        have hnL : ¬ InLive σL q := fun hL ↦ hfs.elim (hL.not_own laL) fun h' ↦
          hnone ((h.mapped q).mpr (hL.mapped laL)) h'
        have hno : ¬ InRegions ((A.g tb).hc0.block 24) q := fun ho ↦ hnL (hbufL q ho)
        rcases hq with hq | ⟨c, hc', hq⟩
        · exact (ha.fixed q hLT hno).2.1 hq
        · by_cases hc0 : c < (A.g tb).c0
          · have e : cp c = (A.g tb).cp0 c := ha.old c hc0
            rw [e] at hq
            exact hnL ⟨_, hbL (hr.bChunks c hc0), hq⟩
          · exact hno (ha.new c (Nat.le_of_not_lt hc0) hc' q hq hLT)
  refine ⟨⟨hhdr, fun b hb ↦ by rw [h.hσ.1]; exact (ha.live b hb).1, fun c hc' ↦ by
      rw [h.hσ.1]; exact ha.chunks c hc', ha.sep, fun q hq ↦ (hdrOff q hq).2.2, fun q hq ↦ ?_, hOff,
      fun t ht q hq ↦ (hsoff q (hsrc q hq)).2.2.2.2 t ht⟩,
    ⟨⟨rfl, rfl, rfl, rfl⟩, hfO, fun q a hw ↦ ?_, fun b hb q hq a hw ↦ ?_, fun q a hw hn ↦ ?_⟩⟩
  · rcases hsrc q hq with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (hl.ownSub q h1).succ
    · exact .inr (.inl (.inr (.inl (kept_isNone hl.kept h1))))
  · have hn : ¬ (σL.own q ∨ (dS.get? q).isNone) := fun h' ↦ h'.elim a.own (hnone a.mapped)
    exact ⟨hsame q a.own a.mapped a.low a.it a.pool hw,
      a.move (hown q a.own a.mapped fun ho ↦ hw (.inr (.inl ho))) (hm.kept q a.mapped) hlin,
      fun hq ↦ (hsrc q hq).elim hw hn, fun hf ↦ (hfr q hf).elim (fun ho ↦ hw (.inr (.inl ho))) hn⟩
  · exact hm.live b hb fun ho ↦ hw (.inr (.inl ⟨b, ho, hq⟩))
  · exact hnl q a.own a.mapped (fun ho ↦ hw (.inr (.inl ho))) hn

/-- **`JNew` at table `tb`'s dispatch's end** (`DFin`), for the step's context `AGhost.bctx` and the
job's layout `tblLayout`. -/
theorem jnew (tb : Tbl) {mE : MachineData} {dS : DataMem} {σL : RtState} {tls : BitVec 64} {σT : RtState}
    {hv : VecHdr} {dT : DataMem} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dC : DataMem} {W : BitVec 64 → Prop} {σd : RtState} {d : DataMem}
    (h : DFin rt S Sw A m0 tb mE dS σL tls σT hv dT σ hc cp dp dC W σd d)
    (hT : Todo S tb.idx A m0 σL dS) (pp : BitVec 64) :
    JNew S tb A m0 σL dS σd (A.bctx tb pp hv hc dp)
      (tblLayout A.F (A.g tb).Q (A.g tb).start hv.ptr dp
        (chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0)) cp (A.g tb).src (A.g tb).bytes) d := by
  obtain ⟨h1, h2⟩ := hpre.tabSt_end tb h hT pp
  refine ⟨hc, cp, h1, h2, rfl, rfl, ?_, (A.g tb).Q.tpos_idx0 (A.g tb).start _ (Nat.le_refl _)⟩
  show (A.g tb).Q.tpos (A.g tb).start 0 = _
  simp [Parts.tpos]

end AppendPre

end

end

end ProverX64V3Clmul.Trace.Append
