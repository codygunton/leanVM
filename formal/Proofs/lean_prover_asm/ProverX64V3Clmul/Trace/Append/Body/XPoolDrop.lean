module

public import ProverX64V3Clmul.Trace.Append.Body.XPoolEnd
public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd

/-!
# The pooled `XOR` dispatch's frees, to `.LBB507_105` (x86-64)

`XHead.poolDrop`: from the pooled `.LBB507_95` (after the release, `XRelW`), through the fix-up (`XHead.poolEnd`, to `XJEnd`) and
the frees (`xd_44`, `xd_103`, `free`'s contract `FreeSpec`) to `.LBB507_105`, as the inline path's `append_xdrop` does from
`AtXCleared`. The runtime's state for the frees is the one `DrainEnd` returns (`σ2`, its `RtStep`), not the head's.

- `RsRt` at the fix-up's end for `σ2`: `RtAt` from `RtStep` at the dispatch's end, through the release's writes (the `Pool`'s words
  from `p + 536`) and the fix-up's (`IN_TASK`, the table's length, the chunks' entries), none of them `σ2`'s: a byte `σ2` owns is
  `RtMem` of the head's `σ'` at the view (`RtStep`), and these are not. The frame and the header: mapped (`DrainEnd.saved`, their
  bytes not `RtMem`), not `σ2`'s, in no block live at `σ2` (a block live at `σ2` is live at `σ'`, or new and made of `RtMem`).
- `dst` and the tasks' block are live at `σ2` (`RtStep`: live at `σ'`, and no worker's line, their bytes fresh at the entry).
- The frame's words that the tests read (`F + 104`, `F + 112`, `F + 56`, `F + 64`) are the head's (`XHead.poolEnd`, then the fix-up
  writes none).
- The `XOR` table's bytes (`XTab`: `IN_TASK`, its `RowSet` words, its chunks, its chunks' buffer) at `.LBB507_105` are the fix-up
  end's: mapped, not `σ2`'s (not `RtMem` at the view), off the stack, off `dst`'s and the tasks' blocks (`XHead.tabOff`).

The trust boundary: everything after the dispatch rests on the pool's contract's `DrainEnd` (`run`, `step`, `saved`), here a premise
as `ClaimRunIn.dispatch` gives it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The pooled dispatch's frees** (x86-64): from `.LBB507_95` after the release, with `DrainEnd` from the view `md` to `dout`
returning the runtime `σ2`, the fix-up and `free`'s contract take the code to `.LBB507_105`: `dst` freed from `σ2` to `σ1` (or its
capacity `0`), the tasks freed from `σ1` to `σF` (or their capacity `0`), RSP `F`, RBX the `RowSet`, R14 the parts' array, the
runtime's state at `σF`, the `XOR` table's bytes as at the fix-up's end. -/
theorem XHead.poolDrop (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hfree : FreeSpec rt S)
    {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {st : MachineState} (hR : XRelW C.p C.F dout st.data) (hpc : st.pc = Kraken.label! ".LRowSetAppend_95") :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (stE : MachineState) (σ1 : RtState) (d1 : DataMem) (σF : RtState),
      XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) st.data.dmem (C.Q .xor).pp stE ∧
      ((chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
        (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≠ 0 ∧
          XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)))) ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      stD.pc = Host.addrOf (K0 + b129Offset) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧ reg stD.data .rbx = C.sf ∧
      reg stD.data .r14 = (C.Q .xor).pp ∧ RtAt rt σF stD.data.dmem ∧
      ∀ q, XTab C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q) st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hpre := h.pool hT
  have E := h.entry hT .xor
  have hK := xview_kept x w hk
  have hE0 : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have w0 : PoolWayNew rt C m σ' C.lines mL.dmem := hE0.way h hT
  obtain ⟨-, frameV, hrun⟩ := r.poolEnd hcode h hT x w hk hsm hrsp hrdi hjob hE hR hpc
  obtain ⟨hrt2, -, -, hlive2, hown2, hnew2, -⟩ := hE.step
  have hkept := hE.saved.2
  -- A line of a worker at the entry: a live block there, of one byte at least.
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T →
      InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q → lineBlock (C.lines i) ∈ C.σ.live := fun {i q} hi hq ↦ by
    have hp0 : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [lineBlock, lineBytes, InRange, h0] at hq
      omega
    exact (hP.scratch hT i hi).2.1 hp0
  -- `RtMem` of the head's state at the view: not of what is mapped at the head, not `σ'`'s and in no line.
  have offRt : ∀ q, (mL.dmem.get? q).isSome → ¬ σ'.own q →
      (∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q) → ¬ RtMem σ' C.T C.lines md.dmem q := by
    rintro q hm ho hl (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hK q hm) h1
    · exact hl i hi h1
  have lineFixed : ∀ q, C.Fixed m.dmem q → ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q :=
    fun q hq i hi hin ↦ (hP.fixed q (.inl hq)).2.2.1 ⟨_, lineLive hi hin, hin⟩
  have lineLoose : ∀ q, (C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) →
      ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := by
    intro q hq i hi hin
    rcases hq with h1 | h1 | ⟨b', hb', hin'⟩
    · exact (fresh_off hP (.inl h1)).2 ⟨hT, i, hi, .inr hin⟩
    · exact (fresh_off hP (.inr (.inl h1))).2 ⟨hT, i, hi, .inr hin⟩
    · have hb'' := List.mem_append_left C.Bp hb'
      exact inRange_live_apart hP.la (lineLive hi hin) (hP.blk_live hb'') (fun e ↦ hP.linesB hT i hi (e ▸ hb'')) hin hin'
  -- The `XOR` table's bytes: not `RtMem` at the view.
  have tabRt : ∀ q, XTab C hc cp q → ¬ RtMem σ' C.T C.lines md.dmem q := by
    intro q hq
    obtain ⟨h1, h2, -, -, -⟩ := r.tabOff hP (fun _ h ↦ h) hq
    refine offRt q h1 h2 ?_
    rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
    · exact lineFixed q (.inr (.inr (.inl hq)))
    · exact lineFixed q (.inl ⟨.xor, .inl hq⟩)
    · exact lineLoose q (r.chunkLoose hcN hq)
    · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      exact lineLoose q (r.bufLoose hc0 hq)
  -- The pool's bytes: not `RtMem` at the view.
  have poolRt : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ RtMem σ' C.T C.lines md.dmem q := by
    intro q hq
    have hm0 : (m.dmem.get? q).isSome := (hpre.pool.2.2.2.2.2.2.2.2.2.2.2.1) q hq
    refine offRt q (by rw [r.poolMem h hT q hq]; exact hm0) (fun ho ↦ ?_) fun i hi hin ↦
      hP.scrPool q ⟨hT, i, hi, .inr hin⟩ ⟨hT, hq⟩
    rcases hE0.own q ho with h1 | h1 | ⟨b, hb, hin⟩
    · exact hpre.own q hq h1
    · exact isSome_not_isNone hm0 h1
    · exact hP.pool_apart hT hq (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))) hin
  -- What is not `RtMem` at the view: not `σ2`'s, and mapped from the view through the release.
  have notOwn2 : ∀ q, ¬ RtMem σ' C.T C.lines md.dmem q → ¬ σ2.own q := fun q hq ho ↦ hq (hown2 q ho)
  have notLive2 : ∀ q, ¬ RtMem σ' C.T C.lines md.dmem q → ¬ InLive σ' q → ¬ InLive σ2 q := by
    rintro q hq hl ⟨b, hb, hin⟩
    by_cases hb0 : b ∈ σ'.live
    · exact hl ⟨b, hb0, hin⟩
    · exact hq (hnew2 b hb hb0 q hin)
  have map95 : ∀ q, ¬ RtMem σ' C.T C.lines md.dmem q → (md.dmem.get? q).isSome → (st.data.dmem.get? q).isSome :=
    fun q hq hm ↦ hR.kept q (hkept q hq hm)
  -- The release's and the fix-up's writes, and the frame's stack: not `RtMem` at the view.
  have relW : ∀ q, (InRange (C.p + BitVec.ofNat 64 536) 4 q ∨ InRange (C.p + BitVec.ofNat 64 544) 4 q ∨
      InRange (C.p + BitVec.ofNat 64 552) 8 q) → PoolMem C.p C.wp C.T m.dmem q := by
    intro q hq
    refine ⟨hT, .inl ?_⟩
    rcases hq with hq | hq | hq <;> exact BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  set Cn := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) with hCn
  have hcap : Cn ≤ hc.cap.toNat := r.rsz.capC
  have entTab : ∀ {c : Nat} {q : BitVec 64}, c < Cn → InRange (centry hc.ptr c + 16#64) 8 q → XTab C hc cp q := by
    intro c q hc' hq
    have hnw := (r.cl hP).entNw
    refine .inr (.inr (.inr ?_))
    unfold InRange centry at *
    bv_omega
  have lenTab : ∀ {q : BitVec 64}, InRange (C.sf + BitVec.ofNat 64 24) 8 q → XTab C hc cp q := fun hq ↦
    .inr (.inl (by
      unfold CallG.Hdr
      rw [xorHb]
      have := hP.sfNw
      unfold NoWrap at this
      unfold InRange at *
      bv_omega))
  -- The fix-up's end.
  refine hrun.bind fun stE hx ↦ ?_
  have hx' := hx
  obtain ⟨⟨hpcE, hrspE, hdfE, hrbxE, hkE, hsE, -, -, -⟩, hr14E⟩ := hx'
  have fixW : ∀ q, (InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start .xor / 16384 ≤ c ∧ c < Cn ∧ InRange (centry hc.ptr c + 16#64) 8 q) → XTab C hc cp q := by
    rintro q (hq | hq | ⟨c, -, hc', hq⟩)
    · exact .inl hq
    · exact lenTab hq
    · exact entTab hc' hq
  have mapE : ∀ q, ¬ RtMem σ' C.T C.lines md.dmem q → (md.dmem.get? q).isSome → (stE.data.dmem.get? q).isSome :=
    fun q hq hm ↦ hkE q (map95 q hq hm)
  -- `RsRt` at the fix-up's end, for `σ2`.
  have ht := (append_call_pre hP).rtab .xor
  have hyy := (append_call_pre hP).thyp .xor
  have hry : RHyp S C.F (fun _ ↦ False) (rszCtx C m σT dT).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have lowRt : ∀ q, low C.F S q → ¬ RtMem σ' C.T C.lines md.dmem q := fun q hq ↦ by
    have hs := hP.low_scr hq
    obtain ⟨-, ho⟩ := stack_since E w0.since hs
    exact offRt q (r.rs.lowOk q hq).1 ho.1 fun i hi hin ↦ ho.2.2 i hi (.inr hin)
  have hdrRt : ∀ q, hdr (rszCtx C m σT dT).hb q → ¬ RtMem σ' C.T C.lines md.dmem q := fun q hq ↦ by
    have hH : C.Hdr .xor q := by
      unfold CallG.Hdr
      exact inRange_le hq (by omega)
    exact offRt q (r.rs.hdrOk q hq).1 (r.rs.hdrOk q hq).2.1 (lineFixed q (.inl ⟨.xor, .inl hH⟩))
  have rt95 : RtAt rt σ2 st.data.dmem := RtAt.of_same hrt2 hR.kept hR.same
    (fun q hq ↦ notOwn2 q (poolRt q (relW q hq)))
    fun l hl i hi hq ↦ hpre.got l hl i hi (relW _ hq)
  have tabGot : ∀ q, XTab C hc cp q → GotApart q 1 := by
    intro q hq
    rcases hq with hq | hq | ⟨c, hcN, hq⟩ | hq
    · exact (hP.fixed q (.inl (.inr (.inr (.inl hq))))).2.2.2.2
    · exact (hP.fixed q (.inl (.inl ⟨.xor, .inl hq⟩))).2.2.2.2
    · exact (r.liveW (by rw [r.call.live]; exact r.rsz.chunks _ hcN) hq).2
    · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact (r.liveW (by rw [r.call.live]; exact (r.rsz.live _ hmem).1) hq).2
  have rtE : RtAt rt σ2 stE.data.dmem := RtAt.of_same rt95 hkE hsE
    (fun q hq ↦ notOwn2 q (tabRt q (fixW q hq)))
    fun l hl i hi hq ↦ tabGot _ (fixW _ hq) l hl i hi (by simp [InRange])
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ2 stE.data.dmem :=
    ⟨rtE, fun q hq ↦ ⟨mapE q (lowRt q hq) (hK q (r.rs.lowOk q hq).1), notOwn2 q (lowRt q hq),
        notLive2 q (lowRt q hq) (r.rs.lowOk q hq).2.2⟩,
      fun q hq ↦ ⟨mapE q (hdrRt q hq) (hK q (r.rs.hdrOk q hq).1), notOwn2 q (hdrRt q hq),
        notLive2 q (hdrRt q hq) (r.rs.hdrOk q hq).2.2⟩,
      fun _ h ↦ h.elim⟩
  -- The frame's words the tests read: the head's.
  have fwE : ∀ {o v : Nat}, 32 ≤ o → o + 8 ≤ 168 → WordAt mL.dmem (slot C.F o) 8 v → WordAt stE.data.dmem (slot C.F o) 8 v :=
    fun {o v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
      have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
        slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
      refine (hsE _ fun hq ↦ ?_).trans (frameV (by omega) (.inr h1) h2 i hi)
      have ht' := fixW _ hq
      exact (r.tabOff hP (fun _ h ↦ h) ht').2.2.1 hlow
  have hEn : C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0 < 2 ^ 62 := hP.rowsLt .xor
  have hc64 : Cn < 2 ^ 64 := by rw [hCn]; unfold chunksOf; omega
  have hcw : WordAt stE.data.dmem (slot C.F 104) 8 Cn := fwE (by omega) (by omega) r.words.dcap
  have hpw : WordAt stE.data.dmem (slot C.F 112) 8 dp.toNat := fwE (by omega) (by omega) r.words.dptr
  have htc : WordAt stE.data.dmem (slot C.F 56) 8 hv.cap.toNat := fwE (by omega) (by omega) r.frame.cap
  have htp : WordAt stE.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fwE (by omega) (by omega) r.frame.ptr
  -- `dst` and the tasks' block, live at `σ2`: live at `σ'`, no worker's line (their bytes fresh at the entry).
  have notLine : ∀ {b : BitVec 64 × Nat}, 0 < b.2 →
      (∀ q, InRange b.1 b.2 q → C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) →
      ∀ i < C.T, b ≠ lineBlock (C.lines i) := by
    intro b hb0 hf i hi e
    have hin : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have hin' : InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 b.1 := e ▸ hin
    exact lineLoose b.1 (hf b.1 hin) i hi hin'
  have hl1 : Cn ≠ 0 → (dp, 8 * Cn) ∈ σ2.live := fun h0 ↦
    hlive2 _ (r.dst.live (Nat.pos_of_ne_zero h0)) (notLine (by show 0 < 8 * Cn; omega) fun q hq ↦ by
      rcases r.loop.fresh_entry (r.dst.fresh q hq) with h1 | h1 | ⟨b, hb, hin⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb), hin⟩))
  have hp := xDropSeg_placed hcode
  have e44 : b119Offset + 44 = b125Offset + 2 := by decide
  have hpc' : stE.pc = Host.addrOf (K0 + b125Offset + 2) := by rw [hpcE, Nat.add_assoc, e44, ← Nat.add_assoc]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl hs ↦ hl (inRange_le hs (by omega))
  refine (xd_44 hp hfree hry hrE hpc' hrspE hdfE hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σ1 st1.data.dmem ∧
      ((Cn = 0 ∧ σ1 = σ2 ∧ st1.data.dmem = stE.data.dmem) ∨
        (Cn ≠ 0 ∧ XFree rt S C.F σ2 stE.data.dmem σ1 st1.data.dmem (dp, 8 * Cn))) := by
    rcases hcase1 with ⟨h0, hd⟩ | ⟨h0, σ1, x1, hr1⟩
    · exact ⟨σ2, hd ▸ hrE, .inl ⟨h0, rfl, hd⟩⟩
    · exact ⟨σ1, hr1, .inr ⟨h0, x1⟩⟩
  have htc1 : WordAt st1.data.dmem (slot C.F 56) 8 hv.cap.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x1⟩
    · rw [hd]; exact htc
    · exact x1.frameWord hF hrE (hl1 h0) (by omega) htc
  have htp1 : WordAt st1.data.dmem (slot C.F 64) 8 hv.ptr.toNat := by
    rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x1⟩
    · rw [hd]; exact htp
    · exact x1.frameWord hF hrE (hl1 h0) (by omega) htp
  have hl2 : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := fun h0 ↦ by
    obtain ⟨h1, htin, h3⟩ := r.tasksIn hP h0
    have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    have h2 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ2.live :=
      hlive2 _ h1 (notLine (by show 0 < 32 * hv.cap.toNat; omega) fun q hq ↦
        (r.loop.freshT q ⟨_, hmem, hq⟩).elim .inl fun h1 ↦ .inr (.inl h1))
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
    · exact h2
    · rw [x1.live]; exact (List.mem_erase_of_ne h3).mpr h2
  -- The table's bytes after `dst`'s free.
  have tab1 : ∀ q, XTab C hc cp q → st1.data.dmem.get? q = stE.data.dmem.get? q ∧ (st1.data.dmem.get? q).isSome ∧
      ¬ σ1.own q ∧ ¬ low C.F S q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ↦ by
    obtain ⟨hm0, -, h3, h4, h5⟩ := r.tabOff hP (fun _ h ↦ h) hq
    have h1 : (stE.data.dmem.get? q).isSome := mapE q (tabRt q hq) (hK q hm0)
    have h2 : ¬ σ2.own q := notOwn2 q (tabRt q hq)
    rcases hdst with ⟨-, rfl, hd⟩ | ⟨-, x1⟩
    · rw [hd]; exact ⟨rfl, h1, h2, h3, h5⟩
    · obtain ⟨e1, e2, e3⟩ := x1.keepAt h1 h2 (stkLow h3) h4
      exact ⟨e1, e2, e3, h3, h5⟩
  refine (xd_103 hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  have e13 : b125Offset + 13 = b129Offset := by decide
  obtain ⟨σF, hrtF, htask, tab2⟩ : ∃ σF, RtAt rt σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      ∀ q, XTab C hc cp q → st2.data.dmem.get? q = st1.data.dmem.get? q := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x2, -⟩
    · exact ⟨σ1, hd ▸ hr1.rt, .inl ⟨h0, rfl, hd⟩, fun q _ ↦ by rw [hd]⟩
    · refine ⟨σF, x2.rt, .inr ⟨h0, x2⟩, fun q hq ↦ ?_⟩
      obtain ⟨-, h2, h3, h4, h5⟩ := tab1 q hq
      exact (x2.keepAt h2 h3 (stkLow h4) h5).1
  refine ⟨stE, σ1, st1.data.dmem, σF, hx, ?_, htask, ?_, hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbxE),
    hr142.trans (hr141.trans hr14E), hrtF, fun q hq ↦ (tab2 q hq).trans (tab1 q hq).1⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x1⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x1⟩
  · rw [hpc2, Nat.add_assoc, e13]

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.poolDrop
