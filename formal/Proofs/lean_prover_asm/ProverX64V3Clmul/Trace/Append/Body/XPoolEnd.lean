module

public import ProverX64V3Clmul.Trace.Append.Body.XViewJob
public import ProverX64V3Clmul.Trace.Append.Body.XClear
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep
public import ProverAsm.Runtime.Order
public import ProverAsm.Heavy

/-!
# The pooled `XOR` dispatch's end at `.LBB507_95`: the rows done, and the fix-up (x86-64)

After the pooled dispatch, the release reaches `.LBB507_95` (`xrel_sel`, `XRelW`), where the inline path also arrives
(`append_xclear`). Two things are proved here.

- `appendEff_tiles`: the contract's `DrainEnd.run` runs the claims' effects over a TILING of the tasks (`Tiles T 0 n cs`: the claims'
  ranges in order, from task `0` to `n`, the contract's coverage). Over a tiling, `runClaims (appendEff …)` is the tasks `0` to `n` in
  order: `doneTo .drow L 0 n 0`, the form the inline path's end carries (`AtXEnd`, `AtXCleared`). No order of the workers is assumed:
  the tiling is the contract's, and `appendEff` of a claim is its own range's tasks.
- `XHead.poolEnd`: at `.LBB507_95` after the release, every byte of the job (`L.J .drow`: the rows below `E` and what the trampoline
  reads) is as in `doneTo .drow L 0 n 0` of the view `md` of `drain`'s call: it is in none of `DrainEnd.run`'s exceptions (`drain`'s
  stack, the counter and the counts, `LateFree`, the runtime's memory) and not written by the release (the `Pool`'s words from
  `p + 536`). The same holds of the frame's region (`F - 8` to `F + 168`), the `RowSet`'s header, `IN_TASK` and the chunks'
  entries, which are in no row; so the fix-up's input `XCl` holds at `.LBB507_95` (the frame's words `F + 8`, `F + 16`, `F + 80`
  and the header's are the head's, through the window, the wake and the call), with the parts' array at `F + 88`, and `xf_run`
  reaches `XJEnd`, directive 44 of `xEndSeg`, as the inline path does.

What the fix-up does NOT need: `IN_TASK`'s value (it only writes it, `XCl.itM`), R14 (it loads `F + 88`), `RtAt`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **A table's claims over a tiling are its tasks in order**: `runClaims (appendEff …)` over the contract's tiling of tasks `0` to
`n` is `doneTo .drow L 0 n 0`. -/
theorem appendEff_tiles {L : AppendLayout} {T : Nat} {cs : List Claim} (ht : Tiles T 0 L.n cs) (d : DataMem) :
    runClaims (appendEff .drow L.chunkPtr L.bytes L.pos L.len L.n) cs d = doneTo .drow L 0 L.n 0 d := by
  have e : appendEff .drow L.chunkPtr L.bytes L.pos L.len L.n = loopEff (fun t d ↦ taskW .drow L t d) := by
    funext c d
    rfl
  rw [e, ht.runClaims_loop]
  rfl

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The pooled dispatch's end at `.LBB507_95`** (x86-64): for `drain`'s view `md` from the head (`XHead` at `mL`), the window,
the wake and the call, the contract's `DrainEnd` from `md` to `dout` with the `XOR` job's effect (`appendEff` of `xLayout`), the runtime's
state and lines the head's (`σ'`, `C.lines`), and the release's writes (`XRelW`) to the state `st` at `.LBB507_95`:

- the job's rows are done: each byte of the job is `doneTo .drow L 0 n 0` of `md`'s (so each row its bytes);
- the frame's words from `F + 8` (but the guard's at `F + 24`) are the head's;
- the fix-up runs (`xf_run`) to `XJEnd`: `IN_TASK` cleared, the chunks' lengths, the table's length set, R14 the parts' array. -/
theorem XHead.poolEnd (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW) (w : XWoken C Sw mW md0)
    (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {st : MachineState} (hR : XRelW C.p C.F dout st.data) (hpc : st.pc = Kraken.label! ".LRowSetAppend_95") :
    (∀ q, (xLayout C hv dp cp).J .drow q →
      st.data.dmem.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 md.dmem).get? q) ∧
    (∀ {o : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → ∀ i < 8,
      st.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = mL.dmem.get? (slot C.F o + BitVec.ofNat 64 i)) ∧
    Eventually (step1 Host.exe) (XJEnd (K0 + b119Offset) C.F C.sf hc.ptr C.it
      (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) st.data.dmem (C.Q .xor).pp) st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpre := h.pool hT
  have c := r.cl hP
  have hK := xview_kept x w hk
  have hlo := hP.frameLo
  have hhi := hP.frameHi
  have hsd := hP.sd
  have hSw := hP.sw
  have hE0 : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have w0 : PoolWayNew rt C m σ' C.lines mL.dmem := hE0.way h hT
  -- The contract's run: the tasks `0` to `n` of the view, outside its exceptions.
  obtain ⟨cs, ht, hso⟩ := hE.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := xLayout C hv dp cp) ht md.dmem
  simp only [show (xLayout C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  -- The pool's memory at the entry: off all that is kept below.
  have poolOf : ∀ {q : BitVec 64}, InRange C.p ProverAsm.Runtime.poolBytes q → PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q :=
    fun hq ↦ Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have lateOf : ∀ {q : BitVec 64}, LateFree σ' C.wp C.T C.tbs q → PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := by
    intro q hq
    have hthr : σ'.thr = C.σ.thr := hE0.threads.2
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
  have keep95 : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ' C.T C.lines md.dmem q →
      st.data.dmem.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 md.dmem).get? q := by
    intro q hs hpb hrm
    refine (hR.same q fun hw ↦ hpb (poolOf ?_)).trans (hso q fun hx ↦ ?_)
    · rcases hw with hw | hw | hw <;> exact BarFix.sub hw (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
    · rcases hx with hx | (hx | hx) | hx | ⟨hx, -⟩
      · exact hs hx
      · rw [hrdi] at hx
        exact hpb (poolOf (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) (by decide)))
      · rw [hrdi] at hx
        rcases hx with hx | hx
        · exact hpb (poolOf (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) (by decide)))
        · exact hpb (poolOf (BarFix.sub hx (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) (by decide)))
      · exact hpb (lateOf hx)
      · exact hrm hx
  -- `drain`'s stack is within the call's.
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → scratchRet m (S + 224) q := fun hq ↦
    (drain_sub hP hrsp (scratchRet_of_scratch hq)).1
  -- A fixed byte of the header or `IN_TASK`: off everything.
  have fixedCls : ∀ q, C.Fixed m.dmem q → InRegions C.regs q → (mL.dmem.get? q).isSome →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧
        ¬ RtMem σ' C.T C.lines md.dmem q := by
    intro q hq hrg hm
    have hfx := hP.fixed q (.inl hq)
    refine ⟨fun hs ↦ hfx.2.2.2.1 (dsub hs), fun hp ↦ (E.shared.2.2.2.1 q hp).2.2.2 ?_, ?_⟩
    · obtain ⟨b, hb, hin⟩ := hrg
      exact ⟨b, List.mem_append_right _ hb, hin⟩
    · rintro (ho | hn | ⟨i, hi, hl⟩)
      · exact (r.fixedW hP hq).1 ho
      · exact isSome_not_isNone (hK q hm) hn
      · exact hP.scrApart q ⟨hT, i, hi, .inr hl⟩ hq
  -- A frame byte: off everything.
  have frameCls : ∀ q, InRange (C.F - 8#64) 176 q →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧
        ¬ RtMem σ' C.T C.lines md.dmem q := by
    intro q hq
    have hscr := hP.frame_scr (inRange_le hq (by omega))
    obtain ⟨hm, ho⟩ := stack_since E w0.since hscr
    refine ⟨fun hs ↦ ?_, fun hp ↦ (E.shared.2.2.2.1 q hp).1 hscr, ?_⟩
    · have e2 : drainFrame = 128 := rfl
      rw [e2] at hs hsd
      unfold scratch at hs
      rw [hrsp] at hs
      unfold InRange at hs hq
      bv_omega
    · rintro (ho' | hn | ⟨i, hi, hl⟩)
      · exact ho.1 ho'
      · exact isSome_not_isNone (hK q hm) hn
      · exact ho.2.2 i hi (.inr hl)
  -- A live byte of the runtime's at the entry, unmapped there, or in a block of the `RowSet` (the chunks' entries): off everything.
  have looseCls : ∀ q, InLive σ' q → (C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions C.sfBlks q) →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧
        ¬ RtMem σ' C.T C.lines md.dmem q := by
    intro q ⟨b, hb, hin⟩ hl
    refine ⟨fun hs ↦ (sfLoose_off h hT hl).2 (dsub hs), (sfLoose_off h hT hl).1, ?_⟩
    rintro (ho' | hn | ⟨i, hi, hl'⟩)
    · exact (r.liveW hb hin).1 ho'
    · exact isSome_not_isNone (hK q (BarFix.mapped (r.rs.rt.2.1.2.2 b hb).1 hin)) hn
    · rcases hl with h1 | h1 | ⟨b', hb', hin'⟩
      · exact (fresh_off hP (.inl h1)).2 ⟨hT, i, hi, .inr hl'⟩
      · exact (fresh_off hP (.inr (.inl h1))).2 ⟨hT, i, hi, .inr hl'⟩
      · have hp0 : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
          simp only [lineBlock, lineBytes, InRange, h0] at hl'
          omega
        have hln := (hP.scratch hT i hi).2.1 hp0
        have hb'' := List.mem_append_left C.Bp hb'
        exact inRange_live_apart hP.la hln (hP.blk_live hb'') (fun e ↦ hP.linesB hT i hi (e ▸ hb'')) hl' hin'
  -- The job's bytes: `JobBytes`, with no slot: only its slot-free fields (`stack`, `pool`, `off`, `mapped`) are used; the live
  -- dispatch's slots are `xwaitCtx`'s `[8, 24]`.
  have jb := r.jobBytes h hT hK hrsp (sl := fun _ ↦ False) (pv := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
  have jobCls : ∀ q, (xLayout C hv dp cp).J .drow q →
      ¬ scratch md (Sd + drainFrame) q ∧ ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q ∧
        ¬ RtMem σ' C.T C.lines md.dmem q := fun q hq ↦
    ⟨fun hs ↦ jb.stack q hq (scratchRet_of_scratch hs), jb.pool q hq, by
      rintro (ho | hn | ⟨i, hi, hl⟩)
      · exact (jb.off q hq).1 ho
      · exact isSome_not_isNone (jb.mapped q hq) hn
      · exact (jb.off q hq).2.2 i hi (.inr hl)⟩
  have rowsDone : ∀ q, (xLayout C hv dp cp).J .drow q →
      st.data.dmem.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 md.dmem).get? q :=
    fun q hq ↦ have k := jobCls q hq; keep95 q k.1 k.2.1 k.2.2
  -- The values of the frame's words and the header at `.LBB507_95`: the head's.
  have hArr := XDrainEntry.arr h hT r x
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have notRow : ∀ {q : BitVec 64}, ¬ InLive σ' q → OffRows .drow (xLayout C hv dp cp) q := fun hl i _ hi hr ↦
    hl (r.rowLive hi hr)
  have frameV : ∀ {o : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → ∀ i < 8,
      st.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = mL.dmem.get? (slot C.F o + BitVec.ofNat 64 i) := by
    intro o h8 ho ho' i hi
    have hin : InRange (slot C.F o) 8 (slot C.F o + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) hin
    have hfr : InRange (C.F - 8#64) 176 (slot C.F o + BitVec.ofNat 64 i) := by
      unfold InRange slot at *
      bv_omega
    have k := frameCls _ hfr
    rw [keep95 _ k.1 k.2.1 k.2.2, doneTo_out (r.ctx hP).hc (notRow (r.rs.lowOk _ hlow).2.2)]
    refine (hsm _ fun h8' ↦ ?_).trans ((w.woken.2 _ fun hx ↦ ?_).trans (x.same _ fun hw ↦ ?_))
    · unfold InRange slot at *
      bv_omega
    · rcases hx with hx | hx
      · exact poolLow _ (XDrainEntry.parkPool h hT hArr hx).1 hlow
      · unfold ProverX64V3Clmul.Runtime.WakeLoop.wakeSt InRange slot at *
        bv_omega
    · rcases hw with hl | hg | hw
      · exact poolLow _ ⟨hT, .inl (BarFix.sub hl (by unfold ProverAsm.Runtime.poolBytes poolDispatchLock; omega)
          (by decide))⟩ hlow
      · unfold InRange slot at *
        bv_omega
      · exact poolLow _ ⟨hT, .inl (WinW.pool hw).1⟩ hlow
  have keep := XDrainEntry.keep (st := ⟨md, 0⟩) h hT r x w hsm
  have hdrFix : ∀ {q : BitVec 64}, InRange C.sf 32 q → C.Fixed m.dmem q := fun hq ↦
    .inl ⟨.xor, .inl (by unfold CallG.Hdr; rw [xorHb]; exact hq)⟩
  have hdrRg : ∀ {q : BitVec 64}, InRange C.sf 32 q → InRegions C.regs q := fun hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, inRange_le hq (by omega)⟩
  have hdrV : ∀ q, InRange C.sf 32 q → st.data.dmem.get? q = mL.dmem.get? q := by
    intro q hq
    have k := fixedCls q (hdrFix hq) (hdrRg hq) (BarFix.mapped c.hdrM hq)
    have hfx := hP.fixed q (.inl (hdrFix hq))
    rw [keep95 _ k.1 k.2.1 k.2.2, doneTo_out (r.ctx hP).hc (notRow (r.fixedOff hP (hdrFix hq)))]
    refine keep.1 q (fun hp ↦ ?_) fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
    obtain ⟨b, hb, hin, -⟩ := hP.poolBlk hT q hp
    exact hfx.2.2.1 ⟨b, hb, hin⟩
  have hdrW : ∀ {a : BitVec 64} {o v : Nat}, a = C.sf + BitVec.ofNat 64 o → o + 8 ≤ 32 → WordAt mL.dmem a 8 v →
      WordAt st.data.dmem a 8 v := fun {a o v} ha ho hw ↦ hw.of_agree fun i hi ↦ hdrV _ (by
    rw [ha, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide))
  -- Mapped at `.LBB507_95`: what is mapped at the head and in none of the exceptions.
  have mapAt : ∀ q, ¬ scratch md (Sd + drainFrame) q → ¬ PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q →
      ¬ RtMem σ' C.T C.lines md.dmem q → (mL.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := by
    intro q h1 h2 h3 hm
    rw [keep95 q h1 h2 h3]
    exact doneTo_kept _ _ _ _ _ (hK q hm)
  have itRg : ∀ {q : BitVec 64}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  have hcap : chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) ≤ hc.cap.toNat := r.rsz.capC
  have cl95 : XCl C.F C.sf hc.ptr C.it (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) (C.start .xor)
      (chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) st.data.dmem :=
    { fIt := c.fIt.of_agree (frameV (by omega) (by omega) (by omega))
      fSf := c.fSf.of_agree (frameV (by omega) (by omega) (by omega))
      fE := c.fE.of_agree (frameV (by omega) (by omega) (by omega))
      hPtr := hdrW rfl (by omega) c.hPtr
      hCn := hdrW rfl (by omega) c.hCn
      hLen := hdrW rfl (by omega) c.hLen
      frameM := fun i hi ↦ by
        have hq : InRange (C.F - 8#64) 176 (C.F - 8#64 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := frameCls _ hq
        exact mapAt _ k.1 k.2.1 k.2.2 (c.frameM i hi)
      frameNw := c.frameNw
      hdrM := fun i hi ↦ by
        have hq : InRange C.sf 32 (C.sf + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := fixedCls _ (hdrFix hq) (hdrRg hq) (c.hdrM i hi)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.hdrM i hi)
      hdrNw := c.hdrNw
      itM := fun i hi ↦ by
        have hq : InRange C.it 1 (C.it + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have k := fixedCls _ (.inr (.inr (.inl hq))) (itRg hq) (c.itM i hi)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.itM i hi)
      itNw := c.itNw
      itFrame := c.itFrame
      itHdr := c.itHdr
      entM := fun c' hc' i hi ↦ by
        have hc0 : hc.cap ≠ 0 := fun e0 ↦ by
          have : hc.cap.toNat = 0 := by rw [e0]; rfl
          omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hnw := c.entNw
        have hin : InRange hc.ptr (24 * hc.cap.toNat) (centry hc.ptr c' + 16#64 + BitVec.ofNat 64 i) := by
          unfold InRange centry
          bv_omega
        have hl : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by
          rw [r.call.live]
          exact (r.rsz.live _ hmem).1
        have k := looseCls _ ⟨_, hl, hin⟩ (r.bufLoose hc0 hin)
        exact mapAt _ k.1 k.2.1 k.2.2 (c.entM c' hc' i hi)
      entNw := c.entNw
      itEnt := c.itEnt
      lenEnt := c.lenEnt
      cn := c.cn
      eLt := c.eLt
      start := c.start }
  have hpp : WordAt st.data.dmem (slot C.F 88) 8 (C.Q .xor).pp.toNat :=
    (r.frame.wpp (by decide)).of_agree (frameV (by omega) (by omega) (by omega))
  have hp := xEndSeg_placed hcode
  exact ⟨rowsDone, frameV, xf_run hp (x187Seg_placed hcode) cl95 hpp (hpc.trans (hp.label rfl)) hR.rsp hR.df⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.appendEff_tiles
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.poolEnd
