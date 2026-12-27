module

public import ProverX64V3Clmul.Trace.Append.Body.MulRelJoin
public import ProverX64V3Clmul.Trace.Append.Body.MulDrop
public import ProverX64V3Clmul.Trace.Append.Body.XPoolEnd

/-!
# The pooled `MUL` dispatch's end at `.LBB507_203`: the rows done, and the fix-up (x86-64)

`XHead.poolEnd` for the `MUL` table. At `.LBB507_203` after the release (`XRelW`), every byte of the job (`L.J .drow` for
`L = tLayout .mul C hv dp cp`) is as in `doneTo .drow L 0 n 0` of the view `md` of `drain`'s call (`DrainEnd.run` over its tiling,
`appendEff_tiles`): it is in none of `DrainEnd.run`'s exceptions (`drain`'s stack, the counter and the counts, `LateFree`, the
runtime's memory) and not written by the release. So are the frame's words, the `MUL` table's `RowSet` words, `IN_TASK` and the
chunks' entries; the frame's words and the header's are `POOL`'s test's (the view's, `mview_st`), where the job's facts
(`MRaw.jobSt`) give what the fix-up reads (`XClG`). `mf_run` then reaches the test before `dst`'s `free` (`XJEndG`).

- `mbuf_msrc`: a byte of the chunks' buffer is `MSrc` (the old buffer's, or `Fresh` at the resize).
- `mul_poolKeep`: a byte off the exceptions is as in `doneTo` of the view.
- `mul_poolEnd`: the rows done and the fix-up's end.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **A byte of the chunks' buffer is `MSrc`**: the old buffer's, or `Fresh` at the resize (`TRaw.loose`'s case). -/
theorem mbuf_msrc (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    {q : BitVec 64} (hq : InRange hc.ptr (24 * hc.cap.toNat) q) : MSrc C m0 σL q := by
  have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
  have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
    simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
  have oldM : InRegions ((C.hc0 .mul).block 24) q → MSrc C m0 σL q := fun hold ↦
    msrc_of_fresh hE (.inr (.inr hold))
  by_cases hbT : (hc.ptr, 24 * hc.cap.toNat) ∈ σT.live
  · by_cases hold : InRegions ((C.hc0 .mul).block 24) q
    · exact oldM hold
    · exact absurd ⟨_, hmem, hq⟩ (hA.fixed q ⟨_, hbT, hq⟩ hold).2.1
  · exact msrc_of_fresh hE (hA.growR _ (hA.live _ hmem).1 hbT q hq)

/-- **A byte off `DrainEnd.run`'s exceptions and the release's writes** (`drain`'s stack, the `Pool`, `LateFree`, `RtMem` at the
view `md`) is, after the release, as in `doneTo` of the view. -/
theorem mul_poolKeep {md : MachineData} (hrdi : reg md .rdi = C.p) {job : Job}
    (hjob : job.tasks = (tLayout .mul C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout .mul C hv dp cp).bytes (tLayout .mul C hv dp cp).pos
      (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s : MachineState} (hR : XRelW C.p C.F dout s.data) {q : BitVec 64} (hs : ¬ scratch md (Sd + drainFrame) q)
    (hp : ¬ InRange C.p ProverAsm.Runtime.poolBytes q) (hl : ¬ LateFree σ C.wp C.T C.tbs q)
    (hrm : ¬ RtMem σ C.T l md.dmem q) :
    s.data.dmem.get? q = (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem).get? q := by
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := tLayout .mul C hv dp cp) ht md.dmem
  simp only [show (tLayout .mul C hv dp cp).chunkPtr = cp from rfl] at e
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

/-- **The pooled `MUL` dispatch's end at `.LBB507_203`** (x86-64): for `drain`'s view `md` (kept from `POOL`'s test `st`, its
memory `st`'s but for the `Pool`, `F - 8` and `F + 24`, `PoolWay` there for the job's runtime `σ` and the loop's lines `l`), the
contract's `DrainEnd` from `md` to `dout` with the `MUL` job's effect, and the release's writes (`XRelW`) to the state `s` at
`.LBB507_203`: each byte of the job is `doneTo .drow L 0 n 0` of `md`'s; the frame's words from `F + 8` (but the guard's)
are `POOL`'s test's; the fix-up runs (`mf_run`) to `XJEndG`. -/
theorem mul_poolEnd (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) {st : MachineState} (r : MRaw rt S C m σT d0 σ hc cp dp dJ st.data)
    {md : MachineData} (hKv : Kept st.data.dmem md.dmem)
    (hst : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
      md.dmem.get? q = st.data.dmem.get? q)
    (hway : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout .mul C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout .mul C hv dp cp).bytes (tLayout .mul C hv dp cp).pos
      (tLayout .mul C hv dp cp).len (tLayout .mul C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s : MachineState} (hR : XRelW C.p C.F dout s.data) (hpc : s.pc = Kraken.label! ".LRowSetAppend_203") :
    (∀ q, (tLayout .mul C hv dp cp).J .drow q →
      s.data.dmem.get? q = (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem).get? q) ∧
    (∀ {o : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → ∀ i < 8,
      s.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = st.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i)) ∧
    Eventually (step1 Host.exe) (XJEndG (K0 + b250Offset) C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it
      (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) s.data.dmem (C.Q .mul).pp) s := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpre := h.pool hT
  have hsd := hP.sd
  have hflo := hP.frameLo
  have hfhi := hP.frameHi
  obtain ⟨J, offOf, itNL, hdrNL, c, hpp⟩ := r.jobSt hP hE
  have rT := r.toT hP hE
  have hcon := (tabCtx rfl hP J).hc
  have hlo : LinesOff C l .mul := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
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
  have keep203 : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ C.T l md.dmem q →
      s.data.dmem.get? q = (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem).get? q :=
    fun _ hs hpb hrm ↦ mul_poolKeep hrdi hjob hD hR hs (fun hp ↦ hpb (poolOf hp)) (fun hl ↦ hpb (lateOf hl)) hrm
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
  -- `IN_TASK` and the `MUL` table's `RowSet` words: off everything.
  have fixedCls : ∀ q, C.Hdr .mul q ∨ InRange C.it 1 q → InRegions C.regs q → (st.data.dmem.get? q).isSome →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ RtMem σ C.T l md.dmem q := by
    intro q hq hrg hm
    have hfx := hP.fixed q (.inl (hq.elim (fun hH ↦ .inl ⟨.mul, .inl hH⟩) fun hi ↦ .inr (.inr (.inl hi))))
    have fo := rT.fixedOff hP hE hq
    refine ⟨fun hs ↦ hfx.2.2.2.1 (dsub hs), fun hp ↦ (E.shared.2.2.2.1 q hp).2.2.2 ?_, ?_⟩
    · obtain ⟨b, hb, hin⟩ := hrg
      exact ⟨b, List.mem_append_right _ hb, hin⟩
    · rintro (ho | hn | ⟨i, hi, hl⟩)
      · exact fo.1 ho
      · exact isSome_not_isNone (hKv q hm) hn
      · exact fo.2.1 (lineLive hi hl)
  -- A live byte of `MSrc`: off everything.
  have srcCls : ∀ q, InLive σ q → MSrc C m0 σL q →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧ ¬ RtMem σ C.T l md.dmem q := by
    intro q ⟨b, hb, hin⟩ hq
    have lo := loose_off h hT (msrc_loose hT hE hq)
    have off := msrc_off h hT hE hlo hway.rt hb hin hq
    refine ⟨fun hs ↦ lo.2.1 (dsub hs), lo.1, ?_⟩
    rintro (ho | hn | ⟨i, hi, hl⟩)
    · exact off.1 ho
    · exact isSome_not_isNone (hKv q (BarFix.mapped (J.la.2.2 b hb).1 hin)) hn
    · exact off.2.2 i hi (.inr hl)
  -- The job's bytes: a frame word or a live `MSrc` byte.
  have rowsDone : ∀ q, (tLayout .mul C hv dp cp).J .drow q →
      s.data.dmem.get? q = (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 md.dmem).get? q := by
    intro q hq
    rcases mul_jWhere hP hE r.a r.dst J hq with hf | ⟨hl, hm⟩
    · have hfr : InRange (C.F - 8#64) 176 q := by
        have := hF.lo
        have := hF.hi
        unfold InRange slot at *
        bv_omega
      have k := frameCls q hfr
      exact keep203 q k.1 k.2.1 k.2.2
    · have k := srcCls q hl hm
      exact keep203 q k.1 k.2.1 k.2.2
  -- The values at `.LBB507_203`: `POOL`'s test's, where neither the rows nor the `Pool`, the return slot or the guard are.
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  have frameV : ∀ {o : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → ∀ i < 8,
      s.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = st.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) := by
    intro o h8 ho ho' i hi
    have hin : InRange (slot C.F o) 8 (slot C.F o + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) hin
    have hfr : InRange (C.F - 8#64) 176 (slot C.F o + BitVec.ofNat 64 i) := by
      have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
    have k := frameCls _ hfr
    rw [keep203 _ k.1 k.2.1 k.2.2, doneTo_out hcon (offOf _ (J.lowOk _ hlow).2)]
    refine hst _ (fun hp ↦ poolLow _ hp hlow) (fun h8' ↦ ?_) fun h24 ↦ ?_
    · have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
    · have := hF.lo
      have := hF.hi
      unfold InRange slot at *
      bv_omega
  have hdrRg : ∀ {q : BitVec 64}, C.Hdr .mul q → InRegions C.regs q := fun {q} hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, by
      have hq' : InRange (C.sf + BitVec.ofNat 64 32) 32 q := hq
      have hnw := c.hdrNw
      rw [c.hbE] at hnw
      unfold NoWrap at hnw
      unfold InRange at hq' ⊢
      bv_omega⟩
  have hdrV : ∀ q, C.Hdr .mul q → s.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    have fo := rT.fixedOff hP hE (.inl hq)
    have hm : (st.data.dmem.get? q).isSome := by
      have hq' : InRange (C.sf + BitVec.ofNat 64 32) 32 q := hq
      exact BarFix.mapped c.hdrM hq'
    have k := fixedCls q (.inl hq) (hdrRg hq) hm
    have hfx := hP.fixed q (.inl (.inl ⟨.mul, .inl hq⟩))
    rw [keep203 _ k.1 k.2.1 k.2.2, doneTo_out hcon (offOf _ fo.2.1)]
    refine hst _ (fun hp ↦ (E.shared.2.2.2.1 q (poolOf hp)).2.2.2 ?_)
      (fun hr ↦ fo.2.2.2 (low_of_frame hF (inRange_le hr (by omega)))) fun hg ↦ fo.2.2.2 (slot_range_low hF (by omega) hg)
    obtain ⟨b, hb, hin⟩ := hdrRg hq
    exact ⟨b, List.mem_append_right _ hb, hin⟩
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 o → o + 8 ≤ 32 →
      WordAt st.data.dmem a 8 v → WordAt s.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrV _ (by
    show InRange (C.sf + BitVec.ofNat 64 32) 32 _
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  have frameW : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v →
      WordAt s.data.dmem (slot C.F o) 8 v := fun h1 h2 h3 hw ↦ hw.of_agree (frameV h1 h2 h3)
  -- Mapped at `.LBB507_203`: mapped at `POOL`'s test and in none of the exceptions.
  have mapAt : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ C.T l md.dmem q → (st.data.dmem.get? q).isSome → (s.data.dmem.get? q).isSome := by
    intro q h1 h2 h3 hm
    rw [keep203 q h1 h2 h3]
    exact doneTo_kept _ _ _ _ _ (hKv q hm)
  have itRg : ∀ {q : BitVec 64}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  have c' : XClG C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it 32
      (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
      (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) s.data.dmem :=
    { fIt := frameW (by omega) (by omega) (by omega) c.fIt
      fSf := frameW (by omega) (by omega) (by omega) c.fSf
      fE := frameW (by omega) (by omega) (by omega) c.fE
      hPtr := hdrW rfl (by omega) c.hPtr
      hCn := hdrW rfl (by omega) c.hCn
      hLen := hdrW rfl (by omega) c.hLen
      frameM := fun i hi ↦ by
        have hq : InRange (C.F - 8#64) 176 (C.F - 8#64 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := frameCls _ hq
        exact mapAt _ k.1 k.2.1 k.2.2 (c.frameM i hi)
      frameNw := c.frameNw
      hdrM := fun i hi ↦ by
        have hq : C.Hdr .mul (C.sf + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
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
        have hcap : chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) ≤ hc.cap.toNat := r.a.capC
        have hc0 : hc.cap ≠ 0 := fun e0 ↦ by
          have : hc.cap.toNat = 0 := by rw [e0]; rfl
          omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hnw := c.entNw
        have hin : InRange hc.ptr (24 * hc.cap.toNat) (centry hc.ptr c' + 16#64 + BitVec.ofNat 64 i) := by
          unfold InRange centry
          bv_omega
        have k := srcCls _ ⟨_, (r.a.live _ hmem).1, hin⟩ (mbuf_msrc hE r.a hin)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.entM c' hc' i hi)
      entNw := c.entNw
      itEnt := c.itEnt
      lenEnt := c.lenEnt
      cn := c.cn
      eLt := c.eLt
      start := c.start
      hbE := c.hbE }
  have hp := mulEndSeg_placed hcode
  exact ⟨rowsDone, frameV, mf_run hp (mul295Seg_placed hcode) c' (frameW (by omega) (by omega) (by omega) hpp)
    (hpc.trans (hp.label rfl)) hR.rsp hR.df⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `MUL` dispatch from its opening `o` to the fix-up's end** (`xor_end` for the `MUL` table): `AtMOpen.release`
(the one dispatch, its `Woken`, `Waited` and `DrainEnd`, and the release to `.LBB507_203`), then `mul_poolEnd`: the job's rows
done (`doneTo` of the view) and the fix-up's end (`XJEndG`). -/
theorem AtMOpen.cleared {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) (hrf : ResultFree C o.data.dmem) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (mview K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (mview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWay rt C m σ l (mview K0 C Sd o.data).dmem ∧
      Eventually (step1 Host.exe) (fun s'' ↦ ∃ s s' : MachineState, s'.pc = Kraken.label! ".LRowSetAppend_203" ∧
        MOut K0 C.p C.F s ∧ XRelW C.p C.F s.data.dmem s'.data ∧
        ProverAsm.Runtime.Woken C.T C.wp σ.thr (mview K0 C Sd o.data).dmem s.data.dmem ∧
        (∃ j, Waited C.p j s.data.dmem) ∧
        (∃ σ'' l', DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt .mul) (tLayout .mul C hv dp cp).n) 0
          (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
            (tLayout .mul C hv dp cp).n)
          (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (mview K0 C Sd o.data)
          { mview K0 C Sd o.data with dmem := s.data.dmem } σ'' l') ∧
        (∀ q, (tLayout .mul C hv dp cp).J .drow q → s'.data.dmem.get? q =
          (doneTo .drow (tLayout .mul C hv dp cp) 0 (tLayout .mul C hv dp cp).n 0 (mview K0 C Sd o.data).dmem).get? q) ∧
        XJEndG (K0 + b250Offset) C.F C.sf (C.sf + BitVec.ofNat 64 32) hc.ptr C.it
          (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) (C.start .mul)
          (chunksOf (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0)) s'.data.dmem (C.Q .mul).pp s'') o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev⟩ :=
    AtMOpen.release (Sw := Sw) hd h hcode hpT h56 hbud ho hrf
  have hT : 2 ≤ C.T := hs.2.2.1
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hev.bind fun s' hs' ↦ ?_⟩
  obtain ⟨hpc, s, hout, hR, hwk, hWt, σ'', l', hD⟩ := hs'
  have P := mul_poolEnd hcode h hT hE r hKv hst hW hrsp hrdi (job := appendJob .drow (slot C.F 96) (Tbl.vt .mul)
    (tLayout .mul C hv dp cp).n) rfl hD hR hpc
  exact P.2.2.mono fun s'' hx ↦ ⟨s, s', hpc, hout, hR, hwk, hWt, ⟨σ'', l', hD⟩, P.1, hx⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mbuf_msrc
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_poolKeep
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_poolEnd
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.cleared
