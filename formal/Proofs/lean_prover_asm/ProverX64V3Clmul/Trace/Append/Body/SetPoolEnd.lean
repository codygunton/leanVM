module

public import ProverX64V3Clmul.Trace.Append.Body.SetAfter
public import ProverX64V3Clmul.Trace.Append.Body.XPoolEnd

/-!
# The pooled `SET` dispatch's end at `.LRowSetAppend_311`: the rows done, and the fix-up (x86-64)

`drow_poolEnd` for the `SET` table. At `.LRowSetAppend_311` after the release (`XRelW`), every byte of the job (`L.J .srow` for
`L = tLayout .set C hv dp cp`) is as in `doneTo .srow L 0 n 0` of the view of `drain`'s call (`DrainEnd.run` over its tiling,
`appendEff_tilesK`): it is in none of `DrainEnd.run`'s exceptions (`drain`'s stack, the counter and the counts, `LateFree`, the
runtime's memory) and not written by the release. So are the frame's words, the `SET` table's `RowSet` words, `IN_TASK` and the
chunks' entries; the frame's words (but the guard's at `F + 160`) and the header's are `POOL`'s test's (`SOpened.same`), where the
job's facts (`SRaw.clG`) give what the fix-up reads (`XClG`). `sf_run` then reaches the test before `dst`'s `free`
(`XJEndGC setFC`, directive 43 of `setEndSeg`).

- `appendEff_tilesK`: `appendEff_tiles` for rows of any kind.
- `SRaw.clG`: what the fix-up reads (`XClG`, the header `64` above the `RowSet`) and the parts' array at `F + 88`, at `POOL`'s test.
- `sbuf_ssrc`: a byte of the chunks' buffer is `DSrc` (the old buffer's, or `Fresh` at the resize).
- `set_poolKeep`: a byte off the exceptions is as in `doneTo` of the view.
- `set_poolEnd`: the rows done and the fix-up's end.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A table's claims over a tiling are its tasks in order**, for rows of any kind `k` (`appendEff_tiles` is the `.drow` one):
`runClaims (appendEff …)` over the contract's tiling of tasks `0` to `n` is `doneTo k L 0 n 0`. -/
theorem appendEff_tilesK {k : RowKind} {L : AppendLayout} {T : Nat} {cs : List Claim} (ht : Tiles T 0 L.n cs) (d : DataMem) :
    runClaims (appendEff k L.chunkPtr L.bytes L.pos L.len L.n) cs d = doneTo k L 0 L.n 0 d := by
  have e : appendEff k L.chunkPtr L.bytes L.pos L.len L.n = loopEff (fun t d ↦ taskW k L t d) := by
    funext c d
    rfl
  rw [e, ht.runClaims_loop]
  rfl

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **What the `SET` table's end reads at `POOL`'s test** (`XClG`, its header `64` above the `RowSet`) and the parts' array's
address at `F + 88`: `setClG` on the job (`SRaw`), the frame's words the tasks' loop's end's (`TRaw.frameW`). -/
theorem SRaw.clG (h : AppendCallPre rt S Sw Sd C m) (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {md : MachineData}
    (r : SRaw rt S C m σT d0 σ hc cp dp dJ md) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it 64 (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)
      (C.start .set) (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) md.dmem ∧
      WordAt md.dmem (slot C.F 88) 8 (C.Q .set).pp.toNat := by
  have hF : FrameFit S C.F := h.frameFit
  have rT := r.toT h hE
  obtain ⟨hl, -, -, -, -, g, -, -, hwtls, hwsf, hwend, hwpp, hhdrM, -, -, -, -⟩ := id hE
  exact ⟨setClG h r.a hl g hhdrM r.kept
    (fun q hlo hit ↦ r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦
      h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit)
    r.it1 rT.job.la rT.itNL rT.hdrNL (rT.frameW h (by omega) hwtls) (rT.frameW h (by omega) hwsf)
    (rT.frameW h (by omega) hwend), rT.frameW h (by omega) hwpp⟩

/-- **A byte of the chunks' buffer is `DSrc`**: the old buffer's, or `Fresh` at the resize (`TRaw.loose`'s case). -/
theorem sbuf_ssrc (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT d0) σ hc cp (chunksOf (tblCtx C .set σT d0).E) (chunksOf (tblCtx C .set σT d0).E) dJ)
    {q : BitVec 64} (hq : InRange hc.ptr (24 * hc.cap.toNat) q) : DSrc .set C m0 σL q := by
  have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
  have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
    simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
  have oldM : InRegions ((C.hc0 .set).block 24) q → DSrc .set C m0 σL q := fun hold ↦
    src_of_fresh hE.jobLoop (.inr (.inr hold))
  by_cases hbT : (hc.ptr, 24 * hc.cap.toNat) ∈ σT.live
  · by_cases hold : InRegions ((C.hc0 .set).block 24) q
    · exact oldM hold
    · exact absurd ⟨_, hmem, hq⟩ (hA.fixed q ⟨_, hbT, hq⟩ hold).2.1
  · exact src_of_fresh hE.jobLoop (hA.growR _ (hA.live _ hmem).1 hbT q hq)

/-- **A byte off `DrainEnd.run`'s exceptions and the release's writes** (`drain`'s stack, the `Pool`, `LateFree`, `RtMem` at the
view) is, after the release, as in `doneTo` of the view. -/
theorem set_poolKeep {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2)
    {s' : MachineState} (hR : XRelW C.p C.F s.data.dmem s'.data) {q : BitVec 64}
    (hs : ¬ scratch (sview K0 C Sd o) (Sd + drainFrame) q) (hp : ¬ InRange C.p ProverAsm.Runtime.poolBytes q)
    (hl : ¬ LateFree σ C.wp C.T C.tbs q) (hrm : ¬ RtMem σ C.T l (sview K0 C Sd o).dmem q) :
    s'.data.dmem.get? q =
      (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 (sview K0 C Sd o).dmem).get? q := by
  have hrdi := w.rdi
  obtain ⟨cs, ht, hso⟩ := dd.drain.run
  have e := appendEff_tilesK (k := .srow) (L := tLayout .set C hv dp cp) ht (sview K0 C Sd o).dmem
  simp only [show (tLayout .set C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  refine (hR.same q fun hw ↦ hp ?_).trans (hso q fun hx ↦ ?_)
  · rcases hw with hw | hw | hw <;> exact BarFix.sub hw (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  · rcases hx with hx | (hx | hx) | hx | ⟨hx, -⟩
    · exact hs hx
    · rw [hrdi] at hx
      exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) (by decide))
    · rw [hrdi] at hx
      rcases hx with hx | hx
      · exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) (by decide))
      · exact hp (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) (by decide))
    · exact hl hx
    · exact hrm hx

/-- **The pooled `SET` dispatch's end at `.LRowSetAppend_311`** (x86-64): from the opening with its job (`SOpened`) and the
dispatch's result at the wait's `out` `s` (`SDispatched`), with the release's writes (`XRelW`) to the state `s'` at
`.LRowSetAppend_311`: each byte of the job is `doneTo .srow L 0 n 0` of the view's; the frame's words from `F + 8` to the guard's at
`F + 160` are `POOL`'s test's; the fix-up runs (`sf_run`) to `XJEndGC setFC`. -/
theorem set_poolEnd (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2) {s' : MachineState}
    (hR : XRelW C.p C.F s.data.dmem s'.data) (hpc : s'.pc = Kraken.label! ".LRowSetAppend_311") :
    (∀ q, (tLayout .set C hv dp cp).J .srow q → s'.data.dmem.get? q =
      (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 (sview K0 C Sd o).dmem).get? q) ∧
    (∀ {o' : Nat}, 8 ≤ o' → o' + 8 ≤ 160 → ∀ i < 8,
      s'.data.dmem.get? (slot C.F o' + BitVec.ofNat 64 i) = st.data.dmem.get? (slot C.F o' + BitVec.ofNat 64 i)) ∧
    Eventually (step1 Host.exe) (XJEndGC setFC (K0 + b381Offset) C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it
      (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) (C.start .set)
      (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) s'.data.dmem (C.Q .set).pp) s' := by
  have keepW := fun {q} ↦ set_poolKeep w dd hR (q := q)
  obtain ⟨hE, hs, r, hKv, hst, hway, hrsp, -, -, -⟩ := w
  generalize sview K0 C Sd o = md at keepW hKv hst hway hrsp ⊢
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpre := h.pool hT
  have hsd := hP.sd
  have hflo := hP.frameLo
  have hfhi := hP.frameHi
  have rT := r.toT hP hE
  have J := rT.job
  have offOf : ∀ q, ¬ InLive σ q → OffRows .srow (tLayout .set C hv dp cp) q := rT.off
  obtain ⟨c, hpp⟩ := r.clG hP hE
  have hcon := (tabCtxK (k := .srow) rfl (by decide) (by decide) hP J).hc
  have hlo : LinesOff C l .set := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  have poolOf : ∀ {q : BitVec 64}, InRange C.p ProverAsm.Runtime.poolBytes q →
      PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := fun hq ↦ Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have lateOf : ∀ {q : BitVec 64}, LateFree σ C.wp C.T C.tbs q → PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := by
    intro q hq
    have hthr : σ.thr = C.σ.thr := hway.since.threads.2
    rcases hq with (hs | ⟨i, hi0, hi, hw⟩) | ⟨i, hi0, hi, ha⟩
    · refine Or.inr (.inr ⟨hT, ?_⟩)
      unfold StartMem at hs ⊢
      rwa [hthr] at hs
    · exact Or.inr (.inl ⟨i, hi, .inr hw⟩)
    · refine Or.inl (Or.inl ⟨hT, .inr (.inl ?_)⟩)
      have hnw := (PoolAt.array hpre.pool).2
      unfold NoWrap at hnw
      unfold InRange workerBytes at *
      bv_omega
  -- Off the exceptions, off the release's writes: `doneTo` of the view.
  have keep311 : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ C.T l md.dmem q →
      s'.data.dmem.get? q = (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 md.dmem).get? q :=
    fun _ hs hpb hrm ↦ keepW hs (fun hp ↦ hpb (poolOf hp)) (fun hl ↦ hpb (lateOf hl)) hrm
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → scratchRet m (S + 224) q := fun hq ↦
    (drain_sub hP hrsp (scratchRet_of_scratch hq)).1
  -- A line's block is live at `σ`.
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → InLive σ q :=
    fun {i q} hi hl ↦ by
      have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hl
        omega
      exact ⟨_, (hway.tls i hi).2.1 hp, hl⟩
  -- A frame byte: off everything.
  have frameCls : ∀ q, InRange (C.F - 8#64) 176 q →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ RtMem σ C.T l md.dmem q := by
    intro q hq
    have hscr := hP.frame_scr (inRange_le hq (by omega))
    have hlow : low C.F S q := low_of_frame hF hq
    refine ⟨fun hs ↦ ?_, fun hp ↦ (E.shared.2.2.2.1 q hp).1 hscr, ?_⟩
    · have e2 : drainFrame = 128 := rfl
      rw [e2] at hs hsd
      unfold scratch at hs
      rw [hrsp] at hs
      unfold InRange at hs hq
      bv_omega
    · rintro (ho | hn | ⟨i, hi, hl⟩)
      · exact (r.a.rs.lowOk q hlow).2.1 ho
      · exact isSome_not_isNone (hKv q (J.lowOk q hlow).1) hn
      · exact (J.lowOk q hlow).2 (lineLive hi hl)
  -- `IN_TASK` and the `SET` table's `RowSet` words: off everything.
  have fixedCls : ∀ q, C.Hdr .set q ∨ InRange C.it 1 q → InRegions C.regs q → (st.data.dmem.get? q).isSome →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ RtMem σ C.T l md.dmem q := by
    intro q hq hrg hm
    have hfx := hP.fixed q (.inl (hq.elim (fun hH ↦ .inl ⟨.set, .inl hH⟩) fun hi ↦ .inr (.inr (.inl hi))))
    have fo := rT.fixedOff hP hE hq
    refine ⟨fun hs ↦ hfx.2.2.2.1 (dsub hs), fun hp ↦ (E.shared.2.2.2.1 q hp).2.2.2 ?_, ?_⟩
    · obtain ⟨b, hb, hin⟩ := hrg
      exact ⟨b, List.mem_append_right _ hb, hin⟩
    · rintro (ho | hn | ⟨i, hi, hl⟩)
      · exact fo.1 ho
      · exact isSome_not_isNone (hKv q hm) hn
      · exact fo.2.1 (lineLive hi hl)
  -- A live byte of `DSrc`: off everything.
  have srcCls : ∀ q, InLive σ q → DSrc .set C m0 σL q →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ RtMem σ C.T l md.dmem q := by
    intro q ⟨b, hb, hin⟩ hq
    have lo := src_apart .set h hT (tsrc_loose hT hE.jobLoop hq)
    have off := src_off h hT hE.jobLoop hlo hway.rt hb hin hq
    refine ⟨fun hs ↦ lo.2.1 (dsub hs), lo.1, ?_⟩
    rintro (ho | hn | ⟨i, hi, hl⟩)
    · exact off.1 ho
    · exact isSome_not_isNone (hKv q (BarFix.mapped (J.la.2.2 b hb).1 hin)) hn
    · exact off.2.2 i hi (.inr hl)
  -- The job's bytes: a frame word or a live `DSrc` byte.
  have rowsDone : ∀ q, (tLayout .set C hv dp cp).J .srow q →
      s'.data.dmem.get? q = (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 md.dmem).get? q := by
    intro q hq
    rcases (job_jWhere hP hE.jobLoop r.a r.dst J hq).imp_left (JobFr.wide hP.frameFit) with hf | ⟨hl, hm⟩
    · have hfr : InRange (C.F - 8#64) 176 q := by
        have := hF.lo
        have := hF.hi
        unfold InRange slot at *
        bv_omega
      have k := frameCls q hfr
      exact keep311 q k.1 k.2.1 k.2.2
    · have k := srcCls q hl hm
      exact keep311 q k.1 k.2.1 k.2.2
  -- The values at `.LRowSetAppend_311`: `POOL`'s test's, where neither the rows nor the `Pool`, the return slot or the guard are.
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  have frameV : ∀ {o : Nat}, 8 ≤ o → o + 8 ≤ 160 → ∀ i < 8,
      s'.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = st.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) := by
    intro o h8 ho i hi
    have hin : InRange (slot C.F o) 8 (slot C.F o + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) hin
    have hfr : InRange (C.F - 8#64) 176 (slot C.F o + BitVec.ofNat 64 i) := by
      have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
    have k := frameCls _ hfr
    rw [keep311 _ k.1 k.2.1 k.2.2, doneTo_out hcon (offOf _ (J.lowOk _ hlow).2)]
    refine hst _ (fun hp ↦ poolLow _ hp hlow) (fun h8' ↦ ?_) fun h160 ↦ ?_
    · have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
    · have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
  have hdrRg : ∀ {q : BitVec 64}, C.Hdr .set q → InRegions C.regs q := fun {q} hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, by
      have hq' : InRange (C.sf + BitVec.ofNat 64 64) 32 q := hq
      have hnw := c.hdrNw
      rw [c.hbE] at hnw
      unfold NoWrap at hnw
      unfold InRange at hq' ⊢
      bv_omega⟩
  have hdrV : ∀ q, C.Hdr .set q → s'.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    have fo := rT.fixedOff hP hE (.inl hq)
    have hm : (st.data.dmem.get? q).isSome := by
      have hq' : InRange (C.sf + BitVec.ofNat 64 64) 32 q := hq
      exact BarFix.mapped c.hdrM hq'
    have k := fixedCls q (.inl hq) (hdrRg hq) hm
    have hfx := hP.fixed q (.inl (.inl ⟨.set, .inl hq⟩))
    rw [keep311 _ k.1 k.2.1 k.2.2, doneTo_out hcon (offOf _ fo.2.1)]
    refine hst _ (fun hp ↦ (E.shared.2.2.2.1 q (poolOf hp)).2.2.2 ?_)
      (fun hr ↦ fo.2.2.2 (low_of_frame hF (inRange_le hr (by omega)))) fun hg ↦ fo.2.2.2 (slot_range_low hF (by omega) hg)
    obtain ⟨b, hb, hin⟩ := hdrRg hq
    exact ⟨b, List.mem_append_right _ hb, hin⟩
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      WordAt st.data.dmem a 8 v → WordAt s'.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrV _ (by
    show InRange (C.sf + BitVec.ofNat 64 64) 32 _
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have frameW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 160 → WordAt st.data.dmem (slot C.F o) 8 v →
      WordAt s'.data.dmem (slot C.F o) 8 v := fun h1 h2 hw ↦ hw.of_agree (frameV h1 h2)
  -- Mapped at `.LRowSetAppend_311`: mapped at `POOL`'s test and in none of the exceptions.
  have mapAt : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ C.T l md.dmem q → (st.data.dmem.get? q).isSome → (s'.data.dmem.get? q).isSome := by
    intro q h1 h2 h3 hm
    rw [keep311 q h1 h2 h3]
    exact doneTo_kept _ _ _ _ _ (hKv q hm)
  have itRg : ∀ {q : BitVec 64}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  have c' : XClG C.F C.sf (C.sf + BitVec.ofNat 64 64) hc.ptr C.it 64
      (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) (C.start .set)
      (chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) s'.data.dmem :=
    { fIt := frameW (by omega) (by omega) c.fIt
      fSf := frameW (by omega) (by omega) c.fSf
      fE := frameW (by omega) (by omega) c.fE
      hPtr := hdrW rfl (by omega) c.hPtr
      hCn := hdrW rfl (by omega) c.hCn
      hLen := hdrW rfl (by omega) c.hLen
      frameM := fun i hi ↦ by
        have hq : InRange (C.F - 8#64) 176 (C.F - 8#64 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := frameCls _ hq
        exact mapAt _ k.1 k.2.1 k.2.2 (c.frameM i hi)
      frameNw := c.frameNw
      hdrM := fun i hi ↦ by
        have hq : C.Hdr .set (C.sf + BitVec.ofNat 64 64 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := fixedCls _ (.inl hq) (hdrRg hq) (c.hdrM i hi)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.hdrM i hi)
      hdrNw := c.hdrNw
      itM := fun i hi ↦ by
        have hq : InRange C.it 1 (C.it + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := fixedCls _ (.inr hq) (itRg hq) (c.itM i hi)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.itM i hi)
      itNw := c.itNw
      itFrame := c.itFrame
      itHdr := c.itHdr
      entM := fun c' hc' i hi ↦ by
        have hcap : chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) ≤ hc.cap.toNat := r.a.capC
        have hc0 : hc.cap ≠ 0 := fun e0 ↦ by
          have : hc.cap.toNat = 0 := by rw [e0]; rfl
          omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hnw := c.entNw
        have hin : InRange hc.ptr (24 * hc.cap.toNat) (centry hc.ptr c' + 16#64 + BitVec.ofNat 64 i) := by
          unfold InRange centry
          bv_omega
        have k := srcCls _ ⟨_, (r.a.live _ hmem).1, hin⟩ (sbuf_ssrc hE r.a hin)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.entM c' hc' i hi)
      entNw := c.entNw
      itEnt := c.itEnt
      lenEnt := c.lenEnt
      cn := c.cn
      eLt := c.eLt
      start := c.start
      hbE := c.hbE }
  have hp := setEndSeg_placed hcode
  exact ⟨rowsDone, frameV, sf_run hp (set403Seg_placed hcode) c' (frameW (by omega) (by omega) hpp)
    (hpc.trans (hp.label rfl)) hR.rsp hR.df⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.appendEff_tilesK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.clG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sbuf_ssrc
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_poolKeep
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_poolEnd
