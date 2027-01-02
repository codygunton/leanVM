module

public import ProverX64V3Clmul.Trace.Append.Body.XPoolFree

/-!
# The `MUL` table's start after the pooled `XOR` publication (x86-64)

`XHead.poolMulStart`: from the pooled `XOR` table's frees' end (`XPoolDroppedW`, at `.LBB507_105`) for the runtime `σ2` and the
lines `l2` that the pool contract's `DrainEnd` returns, with the same witnesses (the head `XHead`, the view `md` of `drain`'s
call, `DrainEnd` to `dout`, the release `XRelW` to `.LBB507_95`), the code reaches the `MUL` table's tasks' loop's start
(`MulStartAt` for the frees' last runtime `σF` and the lines `l2`), by `mul_start_of`.

What memory keeps on the way, from the head's machine `mL` (the view `md`, `dout`, `.LBB507_95`, the fix-up's end `stE`, the
frees' end):

- `chain`: a byte not fresh at the entry, mapped at the head, not the head's runtime's and in no line of a worker at the entry
  is not `RtMem` at the view, so `DrainEnd.saved` keeps it mapped; the release, the fix-up and the frees keep it mapped; no
  runtime on the way owns it (`RtStep`'s `own`, `XFree.own`); if it is in no block live at the head, it is in none at the end
  (`RtStep`'s growth: a new block is `RtMem` at the view). This is `RsRt.lowOk` and `RsRt.hdrOk` at the end: the frame and the
  stack below it (which holds `drain`'s stack, whose VALUES the dispatch may change) and the `XOR` table's header. No value is
  claimed of these bytes.
- `voff`: a byte that the `XOR` table's dispatch does not write (`XOff`: a safe one or a saved register's), none of the pool's memory, not what the pool's threads may write at any
  time (`LateMem`) and in no line of a worker at the entry is in none of `DrainEnd.run`'s exceptions and no row, nor written
  by the release, the fix-up or the frees: its value at the end is the head's, for a safe byte
  the entry's. `offPool` gives these for a fixed byte (the
  `IN_TASK` `tls_index` by `AppendCallSite.lateTls`, a vtable's slot by `lateVt`, the statics and `cell` by `LateOff`, a
  `RowSet` word or `IN_TASK` by `SharedApart`) and for a byte of a block of the `RowSet` or the parts.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A fixed byte or a byte of a block of the `RowSet` or the parts is off the pool**: none of the pool's memory, not what the
pool's threads may write at any time, in no line of a worker at the entry. -/
theorem offPool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q) :
    ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q ∧
      ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have hla := hP.la
  -- What the pool's threads may write is of the threads' memory, off the call's regions.
  have lateRegs : LateMem C.σ C.T C.tbs q → ¬ InRegions C.regs q := fun lm hr ↦ by
    have wm : WorkerMem C.σ C.wp C.T C.tbs m.dmem q := by
      rcases lm with sm | ⟨i, -, hi, hw⟩
      · exact .inr ⟨hT, sm⟩
      · exact .inl ⟨i, hi, .inr hw⟩
    obtain ⟨b, hb, hin⟩ := hr
    exact (E.shared.2.2.2.1 q (Or.inr wm)).2.2.2 ⟨b, List.mem_append_right _ hb, hin⟩
  rcases hq with hf | ⟨b, hb, hin⟩
  · have fx := hP.fixed q (.inl hf)
    refine ⟨fun hpm ↦ ?_, fun lm ↦ ?_, lineFixedE hP hT hf⟩
    · obtain ⟨b, hb, hin, -⟩ := hP.poolBlk hT q hpm
      exact fx.2.2.1 ⟨b, hb, hin⟩
    · have hl := E.ready.2.2.1 hT q lm
      rcases hf with ⟨t, ht | ht⟩ | hs | hit | hc | hx
      · exact lateRegs lm ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows hP.sfNw t ht⟩
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := ht
        have h6 := h.lateVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 lm
      · rcases hs with hs | hs | hs
        · exact hl.2.2.1 (Or.inl hs : DispatchStatics C.cell q)
        · exact hl.2.2.1 (Or.inr (Or.inl hs) : DispatchStatics C.cell q)
        · exact hl.2.2.2 hs
      · exact lateRegs lm ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hit⟩
      · exact hl.2.2.1 (Or.inr (Or.inr hc) : DispatchStatics C.cell q)
      · have hi : (q - addrOf inTaskTlsld).toNat < 16 := hx
        have h6 := h.lateTls hT _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h6
        exact h6 lm
  · have hbl := hP.blk_live hb
    refine ⟨fun hpm ↦ ?_, fun lm ↦ lateRegs lm ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), hin⟩,
      fun i hi hl ↦ ?_⟩
    · obtain ⟨b', hb', hin', hn⟩ := hP.poolBlk hT q hpm
      exact inRange_live_apart hla hbl hb' (fun e ↦ hn (e ▸ hb)) hin hin'
    · exact inRange_live_apart hla (lineLiveE hP hT hi hl) hbl (fun e ↦ hP.linesB hT i hi (e ▸ hb)) hl hin

/-- **A byte that a table's pooled dispatch keeps is off the pool and the frame's words**: a fixed byte, a byte of a block of the
`RowSet` or the parts (`offPool`), or a byte of the saved registers, which is in the call's stack. -/
theorem keep_offPool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q ∨ upper C.F q) :
    ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q ∧ ¬ low C.F S q := by
  have hP := h.toAppendCallPre
  rcases hq with hf | ⟨b, hb, hin⟩ | hu
  · have o := offPool h hT (.inl hf)
    exact ⟨o.1, o.2.1, fun hl ↦ (hP.fixed q (.inl hf)).2.2.2.1 (hP.low_scr hl)⟩
  · have o := offPool h hT (.inr ⟨b, hb, hin⟩)
    exact ⟨o.1, o.2.1, fun hl ↦ (hP.live_ok (hP.blk_live hb) hin).1 (hP.low_scr hl)⟩
  · have hs := hP.upper_scr hu
    have hpb := (h.entry hT .xor).shared.2.2.2.1 q
    refine ⟨fun hpm ↦ (hpb (Or.inl (Or.inl hpm))).1 hs, fun lm ↦ ?_, (upper_off hP hu).1⟩
    have wm : WorkerMem C.σ C.wp C.T C.tbs m.dmem q := by
      rcases lm with sm | ⟨i, -, hi, hw⟩
      · exact .inr ⟨hT, sm⟩
      · exact .inl ⟨i, hi, .inr hw⟩
    exact (hpb (Or.inr wm)).1 hs

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The `MUL` table's tasks' loop's start after the pooled `XOR` publication** (x86-64): from the frees' end
(`XPoolDroppedW`, at `.LBB507_105`) for the runtime `σ2` and the lines `l2` that the pool contract's `DrainEnd` returns from the
view `md` of `drain`'s call, with the release `XRelW` to `.LBB507_95` (`s95`) and the lines none of the `MUL` table's blocks
or a later table's (`LinesOff`), the code reaches `MulStartAt` for the frees' last runtime and the lines `l2`, with `IN_TASK`
`0` at the frees' end (the fix-up's, which the frees keep), and there the dispatch lock free (`XHead.lockFreeOut`),
`Pool::entry` closed (the dispatch's `Waited` at the wait's end `dout`, `XRelL.closed`) and the result mutex free with no
payload (`XHead.resultFreeOut`), all kept by the fix-up and the frees. -/
theorem XHead.poolMulStart (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    {mL mW md0 md : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hk : Kept md0.dmem md.dmem) (hsm : SameOutside md0.dmem md.dmem (InRange (C.F - 8#64) 8))
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (xLayout C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hE : DrainEnd Sd C.T job 0 (appendEff .drow cp (xLayout C hv dp cp).bytes (xLayout C hv dp cp).pos
      (xLayout C hv dp cp).len (xLayout C hv dp cp).n) (LateFree σ' C.wp C.T C.tbs) rt σ' C.tbs C.off C.lines md
      { md with dmem := dout } σ2 l2)
    {s95 stD : MachineState} (hR : XRelW C.p C.F dout s95.data) (hWt : ∃ j, Waited C.p j dout)
    (hpc95 : s95.pc = Kraken.label! ".LRowSetAppend_95")
    (hD : XPoolDroppedW K0 rt S C m hv hc dp cp σ2 l2 s95 stD) (hlo : LinesOff C l2 .mul) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σL, MulStartAt K0 rt S C m stD.data σL l2 st' ∧ ¬ σL.own C.it ∧
      WordAt stD.data.dmem C.it 1 0 ∧ LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧
      ResultFree C stD.data.dmem) stD := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have PP := h.pool hT
  have hK := xview_kept x w hk
  have hE0 : EntrySince rt S C .xor m σ' mL.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have hthr : σ'.thr = C.σ.thr := hE0.threads.2
  obtain ⟨-, hframe, -⟩ := XHead.poolEnd hcode h hT r x w hk hsm hrsp hrdi hjob hE hR hpc95
  obtain ⟨stE, σ1, d1, σF, ⟨hx, hdst, htask, hpcD, hrspD, hdfD, hrbxD, hr14D, hrtF, htabX⟩, hwayF⟩ := hD
  have hx' := hx
  obtain ⟨⟨-, -, -, -, hk2, hs2, hitE, -⟩, -⟩ := hx
  obtain ⟨-, -, -, hlive2, hown2, hgrow2, -⟩ := hE.step
  have hsaved := hE.saved.2
  obtain ⟨cs, ht, hso⟩ := hE.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := xLayout C hv dp cp) ht md.dmem
  simp only [show (xLayout C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  set N := chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0) with hN
  have xbufL : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  -- The freed blocks are made of bytes fresh at the entry.
  have notFr : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InRegions ((C.hc0 .xor).block 24) q →
      ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun {q} hm ho hb ↦ by
    refine ⟨fun hin ↦ (r.loop.fresh_entry (r.dst.fresh _ hin)).elim ho fun h' ↦ h'.elim (isSome_not_isNone hm) hb,
      fun hin ↦ ?_⟩
    have hcap : hv.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
    exact (r.loop.freshT q ⟨_, hmem, hin⟩).elim ho (isSome_not_isNone hm)
  -- The frees only take blocks away.
  have subF : ∀ b ∈ σF.live, b ∈ σ2.live := fun b hb ↦ by
    have hb1 : b ∈ σ1.live := by
      rcases htask with ⟨-, rfl, -⟩ | ⟨-, x2⟩
      · exact hb
      · rw [x2.live] at hb; exact List.mem_of_mem_erase hb
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
    · exact hb1
    · rw [x1.live] at hb1; exact List.mem_of_mem_erase hb1
  -- A byte not fresh at the entry, mapped at the head, not the head's runtime's, in no line: mapped at the end, owned by no
  -- runtime on the way, and in no block live at the end if in none at the head.
  have chain : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InRegions ((C.hc0 .xor).block 24) q →
      (mL.dmem.get? q).isSome → ¬ σ'.own q →
      (∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q) →
      ¬ RtMem σ' C.T C.lines md.dmem q ∧ ¬ σ2.own q ∧ (stE.data.dmem.get? q).isSome ∧
        (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q ∧ (¬ InLive σ' q → ¬ InLive σF q) := by
    intro q hm ho hb hmL ho' hln
    have hmd := hK q hmL
    have nrm : ¬ RtMem σ' C.T C.lines md.dmem q := by
      rintro (h1 | h1 | ⟨i, hi, h1⟩)
      · exact ho' h1
      · exact isSome_not_isNone hmd h1
      · exact hln i hi h1
    have hmE : (stE.data.dmem.get? q).isSome := hk2 q (hR.kept q (hsaved q nrm hmd))
    have ho2 : ¬ σ2.own q := fun h' ↦ by
      rcases hown2 q h' with h1 | h1 | ⟨i, hi, h1⟩
      · exact ho' h1
      · exact isSome_not_isNone hmd h1
      · exact hln i hi h1
    obtain ⟨nd, nt⟩ := notFr hm ho hb
    obtain ⟨m1, o1⟩ : (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨hmE, ho2⟩
      · exact ⟨x1.kept q (fun h' ↦ h'.elim ho2 nd) hmE,
          fun h' ↦ (x1.own q h').elim ho2 fun h' ↦ h'.elim (isSome_not_isNone hmE) nd⟩
    obtain ⟨mF, oF⟩ : (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q := by
      rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
      · rw [hd]; exact ⟨m1, o1⟩
      · exact ⟨x2.kept q (fun h' ↦ h'.elim o1 nt) m1,
          fun h' ↦ (x2.own q h').elim o1 fun h' ↦ h'.elim (isSome_not_isNone m1) nt⟩
    refine ⟨nrm, ho2, hmE, mF, oF, fun hnl ⟨b, hb', hin⟩ ↦ ?_⟩
    have hb2 := subF b hb'
    by_cases hb0 : b ∈ σ'.live
    · exact hnl ⟨b, hb0, hin⟩
    · exact nrm (hgrow2 b hb2 hb0 q hin)
  -- A byte of the call's stack (and so of the frame): not fresh, mapped at the head, in no line.
  have stkOk : ∀ {q}, scratchRet m (S + 224) q →
      (m.dmem.get? q).isSome ∧ ¬ C.σ.own q ∧ ¬ InRegions ((C.hc0 .xor).block 24) q ∧
        ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := fun {q} hs ↦
    ⟨BarFix.mapped hP.pre.1.2.2 hs, hP.pre.2.2.2.1 q hs, fun h' ↦ hP.stackLive q hs (xbufL h'),
      fun i hi hl ↦ hP.stackLive q hs ⟨_, lineLiveE hP hT hi hl, hl⟩⟩
  -- `RsRt` at the end: the frame and the stack below it, and the `XOR` table's header, mapped, not owned, in no live block.
  have hrF : RsRt rt S m C.F (fun _ ↦ False) (rszCtx C m σT dT).hb σF stD.data.dmem := by
    refine ⟨hrtF, fun q hl ↦ ?_, fun q hq ↦ ?_, fun _ h ↦ h.elim⟩
    · obtain ⟨a1, a2, a3⟩ := r.rs.lowOk q hl
      obtain ⟨s1, s2, s3, s4⟩ := stkOk (hP.low_scr hl)
      obtain ⟨-, -, -, c1, c2, c3⟩ := chain q s1 s2 s3 a1 a2 s4
      exact ⟨c1, c2, c3 a3⟩
    · obtain ⟨a1, a2, a3⟩ := r.rs.hdrOk q hq
      have hH : C.Hdr .xor q := show InRange (C.sf + BitVec.ofNat 64 Tbl.xor.H) 32 q by
        have hw : InRange _ 24 q := hq
        unfold InRange at hw ⊢
        exact Nat.lt_trans hw (by decide)
      have fx := hP.fixed q (.inl (.inl ⟨.xor, .inl hH⟩))
      obtain ⟨-, -, -, c1, c2, c3⟩ := chain q fx.1 fx.2.1 (fun h' ↦ fx.2.2.1 (xbufL h')) a1 a2
        (lineFixedE hP hT (.inl ⟨.xor, .inl hH⟩))
      exact ⟨c1, c2, c3 a3⟩
  -- The value of a byte that the dispatch, the release, the fix-up and the frees do not write.
  have dsub : ∀ {q : BitVec 64}, scratch md (Sd + drainFrame) q → low C.F S q := fun hq ↦
    drain_low hP hrsp (scratchRet_of_scratch hq)
  have late0 : ∀ {q : BitVec 64}, LateMem σ' C.T C.tbs q → LateMem C.σ C.T C.tbs q := fun hq ↦ by
    unfold LateMem StartMem at hq ⊢
    rwa [hthr] at hq
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have arrIn : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (C.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q →
      InRange C.wp (workerBytes * C.T) q := fun {i q} hi hq ↦ by
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    have := anw
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega
  have poolIn : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ ProverAsm.Runtime.poolBytes → InRange (C.p + BitVec.ofNat 64 o) n q →
      PoolMem C.p C.wp C.T m.dmem q := fun ho hq ↦ ⟨hT, .inl (BarFix.sub hq ho (by decide))⟩
  have hcap : N ≤ hc.cap.toNat := r.rsz.capC
  have hlaH : LiveApart σ' mL.dmem := r.rs.rt.2.1
  have voff : ∀ q, XOff S C m q → ¬ PoolMem C.p C.wp C.T m.dmem q → ¬ LateMem C.σ C.T C.tbs q →
      (∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q) →
      stD.data.dmem.get? q = mL.dmem.get? q ∧ (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q := by
    intro q xs hpm hlm hln
    have hmL : (mL.dmem.get? q).isSome := hE0.kept q (fun h' ↦ h'.elim xs.notOwn xs.notBuf) xs.mapped
    have ho' : ¬ σ'.own q := fun h' ↦
      (hE0.own q h').elim xs.notOwn fun h' ↦ h'.elim (isSome_not_isNone xs.mapped) xs.notBuf
    obtain ⟨nrm, ho2, hmE, -, -, -⟩ := chain q xs.mapped xs.notOwn xs.notBuf hmL ho' hln
    have hlow : ¬ low C.F S q := xs.notLow
    have hmd : md.dmem.get? q = mL.dmem.get? q := (XDrainEntry.keep (st := ⟨md, 0⟩) h hT r x w hsm).1 q hpm hlow
    -- `q` is in no chunk of the `XOR` table that the run writes, nor in its chunks' buffer.
    have notChunk : ∀ c < N, ¬ InRange (cp c) Tbl.xor.cb q := by
      intro c hcN hin
      by_cases hc0 : c < C.c0 .xor
      · have e : cp c = C.cp0 .xor c := r.rsz.old c hc0
        exact xs.notChunk c hc0 (by rw [← e]; exact hin)
      · by_cases hL : InLive σT q
        · exact xs.notBuf (r.rsz.new c (Nat.le_of_not_lt hc0) hcN q hin hL)
        · have hnb : (cp c, Tbl.xor.cb) ∉ σT.live := fun hm' ↦ hL ⟨_, hm', hin⟩
          exact (r.loop.fresh_entry (r.rsz.growR _ (r.rsz.chunks c hcN) hnb q hin)).elim xs.notOwn
            fun h' ↦ h'.elim (isSome_not_isNone xs.mapped) xs.notBuf
    have notBufN : ¬ InRegions (hc.block 24) q := fun ⟨b, hb, hin⟩ ↦ by
      by_cases hL : InLive σT q
      · by_cases hob : InRegions ((C.hc0 .xor).block 24) q
        · exact xs.notBuf hob
        · exact (r.rsz.fixed q hL hob).2.1 ⟨b, hb, hin⟩
      · have hnb : b ∉ σT.live := fun hm' ↦ hL ⟨_, hm', hin⟩
        exact (r.loop.fresh_entry (r.rsz.growR _ (r.rsz.live _ hb).1 hnb q hin)).elim xs.notOwn
          fun h' ↦ h'.elim (isSome_not_isNone xs.mapped) xs.notBuf
    have offR : OffRows .drow (xLayout C hv dp cp) q := fun i _ hi0 hr0 ↦ by
      have hi : i < (C.Q .xor).tpos (C.start .xor) ((C.Q .xor).idx (C.Q .xor).P 0) := hi0
      have hr : rowReg .drow cp i q := hr0
      have hposn := (C.Q .xor).tpos_idx0 (C.start .xor) _ (Nat.le_refl _)
      have hcN : i / 16384 < N := by
        rw [hposn] at hi
        rw [hN]
        unfold chunksOf
        omega
      have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ'.live := by
        rw [r.call.live, show RowKind.drow.size * 16384 = Tbl.xor.cb from rfl]
        exact r.rsz.chunks _ hcN
      exact notChunk _ hcN (inBlock_inRange (row_inBlock .drow cp i (hlaH.2.2 _ hl).2.1) (hlaH.2.2 _ hl).2.1 hr)
    have hdo : dout.get? q = md.dmem.get? q := by
      refine (hso q fun hx ↦ ?_).trans (doneTo_out (r.ctx hP).hc offR _ _ _ _)
      rcases hx with hx | hx | hx | ⟨hx, -⟩
      · exact xs.notLow (dsub hx)
      · rw [hrdi] at hx
        rcases hx with hx | hx | hx
        · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) hx)
        · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) hx)
        · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) hx)
      · rcases hx with lm | ⟨i, -, hi, ha⟩
        · exact hlm (late0 lm)
        · exact hpm ⟨hT, .inr (.inl (arrIn hi ha))⟩
      · exact nrm hx
    have h95 : s95.data.dmem.get? q = dout.get? q := hR.same q fun hw ↦ by
      rcases hw with hw | hw | hw
      · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes; omega) hw)
      · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes; omega) hw)
      · exact hpm (poolIn (by unfold ProverAsm.Runtime.poolBytes; omega) hw)
    have hEq : stE.data.dmem.get? q = s95.data.dmem.get? q := hs2 q fun hw ↦ by
      rcases hw with hw | hw | ⟨c, -, hcN, hw⟩
      · exact xs.notIt hw
      · refine xs.notHdr ?_
        rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) q]
        have hj : (q - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hw
        unfold CallG.Hdr
        rw [xorHb, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by decide)
      · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hb : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by rw [r.call.live]; exact (r.rsz.live _ hmem).1
        have h63 : 24 * hc.cap.toNat < 2 ^ 63 := Nat.lt_trans (hlaH.2.2 _ hb).2.2.2.1 (by decide)
        refine notBufN ⟨_, hmem, ?_⟩
        obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
          ⟨_, hw, (addr_of_sub' _ q).symm⟩
        unfold centry
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by omega)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦
      xs.notLow (inRange_le hs (by omega))
    obtain ⟨nd, nt⟩ := notFr xs.mapped xs.notOwn xs.notBuf
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    obtain ⟨e2, m2, o2⟩ : stD.data.dmem.get? q = d1.get? q ∧ (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q := by
      rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
      · rw [hd]; exact ⟨rfl, m1, o1⟩
      · exact x2.keepAt m1 o1 stk nt
    exact ⟨e2.trans (e1.trans (hEq.trans (h95.trans (hdo.trans hmd)))), m2, o2⟩
  have vkeepO : ∀ q, XSafe S C m q → C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q →
      stD.data.dmem.get? q = m.dmem.get? q ∧ (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q := fun q xs hq ↦
    have o := offPool h hT hq
    r.safeKeep hP xs (voff q (xs.off hP) o.1 o.2.1 o.2.2)
  -- The saved registers.
  have vup : ∀ q, upper C.F q → stD.data.dmem.get? q = mL.dmem.get? q ∧ (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q :=
    fun q hu ↦
      have o := keep_offPool h hT (.inr (.inr hu))
      voff q (xoff_upper hP hu) o.1 o.2.1 (stkOk (hP.upper_scr hu)).2.2.2
  -- The `MUL` table's parts' words and `RowSet` words.
  have hparts : ∀ q, PartsBytes Tbl.mul.H (C.Q .mul) q →
      stD.data.dmem.get? q = m.dmem.get? q ∧ (stD.data.dmem.get? q).isSome ∧ ¬ σF.own q := fun q hq ↦ by
    refine vkeepO q (xsafe_parts hP hq) ?_
    rcases hP.fp_live (tb := .mul) (.inl hq) with ⟨b, -, hin, hbo⟩ | hf
    · exact .inr ⟨b, hbo.elim (List.mem_append_right _) fun hb ↦ List.mem_append_left _ (CallG.mem_sfBlks hb), hin⟩
    · exact .inl hf
  have hhdr : ∀ q, C.Hdr .mul q → stD.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    (vkeepO q (xsafe_hdr hP hq) (.inl (.inl ⟨.mul, .inl hq⟩))).1
  -- The `XOR` table's bytes at the view, as at the head, and after the release: the job's rows done.
  have outMd : ∀ q, OutB .xor C hc cp q → md.dmem.get? q = mL.dmem.get? q ∧
      s95.data.dmem.get? q = (doneTo .drow (xLayout C hv dp cp) 0 (xLayout C hv dp cp).n 0 md.dmem).get? q := fun q hq ↦ by
    have o := r.outOff hP hq
    obtain ⟨lo, ln⟩ : Loose C.σ C.T C.lines C.regs m.dmem q ∧
        ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := by
      rcases hq.blk with hH | ⟨b, hb, hin⟩
      · exact ⟨hdr_loose hP hH, lineFixedE hP hT (.inl ⟨.xor, .inl hH⟩)⟩
      · have hs := ((r.outBlks hP hb).2 q hin).1
        exact ⟨src_loose hs, src_line hP hT hs⟩
    obtain ⟨npm, nlm⟩ := loose_pool h hT lo
    refine ⟨(XDrainEntry.keep (st := ⟨md, 0⟩) h hT r x w hsm).1 q npm o.2.2.1, ?_⟩
    refine (hR.same q fun hw ↦ npm ?_).trans (hso q fun hx ↦ ?_)
    · rcases hw with hw | hw | hw <;> exact poolIn (by unfold ProverAsm.Runtime.poolBytes; omega) hw
    · rcases hx with hx | hx | hx | ⟨hx, -⟩
      · exact o.2.2.1 (dsub hx)
      · rw [hrdi] at hx
        rcases hx with hx | hx | hx
        · exact npm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolCounter; omega) hx)
        · exact npm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolEntry; omega) hx)
        · exact npm (poolIn (by unfold ProverAsm.Runtime.poolBytes poolExited; omega) hx)
      · exact notLateFree h hT hthr npm nlm hx
      · rcases hx with h1 | h1 | ⟨i, hi, h1⟩
        · exact o.2.1 h1
        · exact isSome_not_isNone (hK q o.1) h1
        · exact ln i hi h1
  -- `MulGap` at the end, from the runtime `σ2` before the frees.
  have gap : MulGap S C m stD.data σF (mulKr C m) := by
    refine mulGap_of hP (σ' := σ2) (fun b hb hb0 q hin ↦ ?_) (fun b hb hbs hx ↦ ?_) (hE0.threads.trans hE.step.2.2.2.2.2.2) hdst htask
      (fun q hq ↦ r.loop.fresh_entry (r.dst.fresh q hq)) r.loop.freshT vkeepO
      (r.saved.of_same fun q hu ↦ (vup q hu).1) (fun q hu ↦ (vup q hu).2)
      (fun q hq ↦
        have k := r.safeKeep hP (hq.safe hP) (voff q ((hq.safe hP).off hP) (hq.notPool hP hT) (hq.notLate hT)
          fun i hi hl ↦ hq.notLive ⟨_, lineLiveE hP hT hi hl, hl⟩)
        ⟨k.1, k.2.2⟩)
      (r.tabOut hP (fun q hq ↦ (outMd q hq).1) (fun q hq ↦ (outMd q hq).2) hx' htabX)
      (fun q hq ↦
        have fx := hP.fixed q (.inl (.inl ⟨.xor, .inl hq⟩))
        have o := r.outOff hP (.inl hq)
        (chain q fx.1 fx.2.1 (fun h' ↦ fx.2.2.1 (xbufL h')) o.1 o.2.1 (lineFixedE hP hT (.inl ⟨.xor, .inl hq⟩))).2.2.2.2.1)
      (fun b hb ↦
        have o := r.outBlks hP hb
        have hpos := (hlaH.2.2 _ o.1).2.2.2.2.1
        have self : InRange b.1 b.2 b.1 := by unfold InRange; simp; exact hpos
        ⟨frees_live hdst htask (hlive2 b o.1 fun i hi e ↦ src_line hP hT (o.2 _ self).1 i hi (e ▸ self)) hpos
          fun q hq ↦ (o.2 q hq).2, fun q hq ↦ (o.2 q hq).1⟩)
      (fun _ l hl b hb i hi _ e ↦ by
        have o := r.outBlks hP hb
        have hpos := (hlaH.2.2 _ o.1).2.2.2.2.1
        have self : InRange b.1 b.2 b.1 := by unfold InRange; simp; exact hpos
        rw [lines_eq hl hwayF.tls hi] at e
        refine newLines_ne hlaH hK hE.step.2.2.1 (fun j hj hp ↦ hE0.live _ ((hP.scratch hT j hj).2.1 hp) fun hb' ↦
          hP.linesB hT j hj (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb')))) o.1 (fun j hj _ e' ↦
          src_line hP hT (o.2 _ self).1 j hj (e' ▸ self)) i hi e)
      (fun b fb q hq ho ↦
        have xs := fb.safe hP hq
        (r.safeKeep hP xs (voff q (xs.off hP) (ho hT).1 (ho hT).2 fun i hi hl ↦
          inRange_live_apart hP.la (lineLiveE hP hT hi hl) fb.live (fun e ↦ fb.lineNe hP hT i hi e.symm) hl hq)).1)
      (fun _ l hl b fb i hi _ ↦ by
        rw [lines_eq hl hwayF.tls hi]
        exact newLines_ne hlaH hK hE.step.2.2.1 (fun j hj hp ↦ hE0.live _ ((hP.scratch hT j hj).2.1 hp) fun hb' ↦
          hP.linesB hT j hj (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))))
          (hE0.live b fb.live fun hb' ↦ fb.notSf (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) (fb.line hT) i hi)
    · -- A block live at `σ2` and not at the entry: live at the head (grown since the entry), or new at the dispatch.
      have fromE : C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions ((C.hc0 .xor).block 24) q →
          C.σ.own q ∨ (m.dmem.get? q).isNone ∨ InLive C.σ q := fun h' ↦ h'.imp_right (Or.imp_right xbufL)
      by_cases hb' : b ∈ σ'.live
      · exact fromE (hE0.grow b hb' hb0 q hin)
      · rcases hgrow2 b hb hb' q hin with h1 | h1 | ⟨i, hi, h1⟩
        · exact fromE (hE0.own q h1)
        · by_cases hm : (m.dmem.get? q).isSome
          · by_cases ho : C.σ.own q
            · exact .inl ho
            · by_cases hbx : InRegions ((C.hc0 .xor).block 24) q
              · exact .inr (.inr (xbufL hbx))
              · exact absurd h1 (isSome_not_isNone (hK q (hE0.kept q (fun h' ↦ h'.elim ho hbx) hm)))
          · exact .inr (.inl (by cases hx : m.dmem.get? q <;> simp_all))
        · exact .inr (.inr ⟨_, lineLiveE hP hT hi h1, h1⟩)
    · -- A block of the `RowSet` or the parts live at the entry, not the old buffer: live at the head, no line, so live at
      -- `σ2`.
      exact hlive2 b (hE0.live b hb hx) fun i hi e ↦
        hbs.elim (fun hbs ↦ hP.linesB hT i hi (e ▸ hbs)) fun fb ↦ fb.lineNe hP hT i hi e
  -- `IN_TASK`: not the runtime's at the end, its byte the fix-up's `0`, which the frees keep.
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfI : C.Fixed m.dmem C.it := CallG.fixed_of (.inr (.inr (.inl hii)))
  have fx := hP.fixed C.it (.inl hfI)
  have hnb : ¬ InRegions ((C.hc0 .xor).block 24) C.it := fun h' ↦ fx.2.2.1 (xbufL h')
  have hmL : (mL.dmem.get? C.it).isSome := hE0.kept _ (fun h' ↦ h'.elim fx.2.1 hnb) fx.1
  have ho' : ¬ σ'.own C.it := fun h' ↦ (hE0.own _ h').elim fx.2.1 fun h' ↦ h'.elim (isSome_not_isNone fx.1) hnb
  obtain ⟨-, ho2, hmE, -, hitOwn, -⟩ := chain _ fx.1 fx.2.1 hnb hmL ho' (lineFixedE hP hT hfI)
  have hitD : WordAt stD.data.dmem C.it 1 0 := hitE.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) C.it := fun hs ↦
      fx.2.2.2.1 (hP.low_scr (show InRange _ (S + 176) _ by unfold InRange at hs ⊢; omega))
    obtain ⟨nd, nt⟩ := notFr fx.1 fx.2.1 hnb
    obtain ⟨e1, m1, o1⟩ : d1.get? C.it = stE.data.dmem.get? C.it ∧ (d1.get? C.it).isSome ∧ ¬ σ1.own C.it := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
    · rw [hd, e1]
    · rw [(x2.keepAt m1 o1 stk nt).1, e1]
  -- The dispatch lock: free after the release (`XHead.lockFreeOut`), its bytes the pool's, kept by the fix-up and the frees.
  have regB : ∀ {b}, b ∈ (C.hc0 .xor).block 24 → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))
  have poolKeep : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → stD.data.dmem.get? q = s95.data.dmem.get? q := by
    intro q hq
    have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
    have hsh := (h.entry hT .xor).shared.2.2.2.1 q hpb
    have hm : (m.dmem.get? q).isSome := (h.entry hT .xor).poolBytes_mapped hT hpb
    have hb : ¬ InRegions ((C.hc0 .xor).block 24) q := fun ⟨b, hb', hin⟩ ↦
      hsh.2.2.2 ⟨b, List.mem_append_right _ (regB hb'), hin⟩
    have hmL : (mL.dmem.get? q).isSome := hE0.kept q (fun h' ↦ h'.elim hsh.2.1 hb) hm
    have ho' : ¬ σ'.own q := fun h' ↦ (hE0.own q h').elim hsh.2.1 fun h' ↦ h'.elim (isSome_not_isNone hm) hb
    have hln : ∀ i < C.T, ¬ InRange (lineBlock (C.lines i)).1 (lineBlock (C.lines i)).2 q := fun i hi h1 ↦
      hsh.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    obtain ⟨-, ho2, hmE, -, -, -⟩ := chain q hm hsh.2.1 hb hmL ho' hln
    have notHc : ¬ InRegions (hc.block 24) q := fun ⟨b, hb', hin⟩ ↦ by
      by_cases hL : InLive σT q
      · exact (r.rsz.fixed q hL hb).2.1 ⟨b, hb', hin⟩
      · have hnb : b ∉ σT.live := fun hm' ↦ hL ⟨_, hm', hin⟩
        exact (r.loop.fresh_entry (r.rsz.growR _ (r.rsz.live _ hb').1 hnb q hin)).elim hsh.2.1
          fun h' ↦ h'.elim (isSome_not_isNone hm) hb
    have hEq : stE.data.dmem.get? q = s95.data.dmem.get? q := hs2 q fun hw ↦ by
      rcases hw with hw | hw | ⟨c, -, hcN, hw⟩
      · exact (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl hw)))))).1 hpm
      · refine (offPool h hT (.inl (.inl ⟨.xor, .inl ?_⟩))).1 hpm
        rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) q]
        have hj : (q - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hw
        unfold CallG.Hdr
        rw [xorHb, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by decide)
      · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hb2 : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by rw [r.call.live]; exact (r.rsz.live _ hmem).1
        have h63 : 24 * hc.cap.toNat < 2 ^ 63 := Nat.lt_trans (hlaH.2.2 _ hb2).2.2.2.1 (by decide)
        refine notHc ⟨_, hmem, ?_⟩
        obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
          ⟨_, hw, (addr_of_sub' _ q).symm⟩
        unfold centry
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by omega)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦
      hsh.1 (hP.low_scr (inRange_le hs (by omega)))
    obtain ⟨nd, nt⟩ := notFr hm hsh.2.1 hb
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
    · rw [hd, e1, hEq]
    · rw [(x2.keepAt m1 o1 stk nt).1, e1, hEq]
  -- The frame's words at the end: the head's at `.LBB507_95`, kept by the fix-up and the frees.
  have fw : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt mL.dmem (slot C.F o) 8 v →
      WordAt stD.data.dmem (slot C.F o) 8 v := fun {o v} h8 ho ho' hw ↦ hw.of_agree fun i hi ↦ by
    have hin : InRange (slot C.F o) 8 (slot C.F o + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hlow := slot_range_low hF (o := o) (n := 8) (by omega) hin
    obtain ⟨a1, a2, a3⟩ := r.rs.lowOk _ hlow
    obtain ⟨s1, s2, s3, s4⟩ := stkOk (hP.low_scr hlow)
    obtain ⟨-, ho2, hmE, -, -, -⟩ := chain _ s1 s2 s3 a1 a2 s4
    have hEq : stE.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) =
        s95.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) := hs2 _ fun hw' ↦ by
      rcases hw' with hw' | hw' | ⟨c, -, hcN, hw'⟩
      · exact (hP.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inl hw')))))).2.2.2.1 (hP.low_scr hlow)
      · have hH : C.Hdr .xor (slot C.F o + BitVec.ofNat 64 i) := by
          rw [← addr_of_sub' (C.sf + BitVec.ofNat 64 24) (slot C.F o + BitVec.ofNat 64 i)]
          have hj : ((slot C.F o + BitVec.ofNat 64 i) - (C.sf + BitVec.ofNat 64 24)).toNat < 8 := hw'
          unfold CallG.Hdr
          rw [xorHb, add_ofNat_add_ofNat]
          exact inRange_off0 (by omega) (by decide)
        exact (hP.fixed _ (.inl (.inl ⟨.xor, .inl hH⟩))).2.2.2.1 (hP.low_scr hlow)
      · have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap; omega
        have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        have hb : (hc.ptr, 24 * hc.cap.toNat) ∈ σ'.live := by rw [r.call.live]; exact (r.rsz.live _ hmem).1
        have h63 : 24 * hc.cap.toNat < 2 ^ 63 := Nat.lt_trans (hlaH.2.2 _ hb).2.2.2.1 (by decide)
        refine a3 ⟨_, hb, ?_⟩
        obtain ⟨j, hj, he⟩ : ∃ j, j < 8 ∧ slot C.F o + BitVec.ofNat 64 i = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j :=
          ⟨_, hw', (addr_of_sub' _ _).symm⟩
        rw [he]
        unfold centry
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by omega)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) (slot C.F o + BitVec.ofNat 64 i) := fun hs ↦ by
      have e2 := hF.slot_toNat (o := o) (by omega)
      have hl := hF.lowBase
      have hh := hF.hi
      have hlo := hF.lo
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hl]; omega), toNat_add_ofNat _ _ (by omega), hl, e2] at hs
      omega
    obtain ⟨nd, nt⟩ := notFr s1 s2 s3
    obtain ⟨e1, m1, o1⟩ : d1.get? (slot C.F o + BitVec.ofNat 64 i) = stE.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) ∧
        (d1.get? (slot C.F o + BitVec.ofNat 64 i)).isSome ∧ ¬ σ1.own (slot C.F o + BitVec.ofNat 64 i) := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    have e2 : stD.data.dmem.get? (slot C.F o + BitVec.ofNat 64 i) = d1.get? (slot C.F o + BitVec.ofNat 64 i) := by
      rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
      · rw [hd]
      · exact (x2.keepAt m1 o1 stk nt).1
    rw [e2, e1, hEq]
    exact hframe h8 ho ho' i hi
  exact (mul_start_of hcode h hrF hparts hhdr gap hitOwn (fun _ ↦ ⟨hwayF, hlo⟩)
    (fw (by omega) (by omega) (by omega) r.frame.wtls) (fw (by omega) (by omega) (by omega) r.frame.wsf)
    (fw (by omega) (by omega) (by omega) (r.frame.wpp (by decide))) (fw (by omega) (by omega) (by omega) r.frame.last)
    (fw (by omega) (by omega) (by omega) r.frame.wP) hpcD hrspD hdfD hrbxD hr14D).mono
    fun _ ⟨σL, hs, ho⟩ ↦ ⟨σL, hs, ho, hitD,
      (XHead.lockFreeOut h hT r x w hk hsm hrsp hrdi hjob hE hR).of_agree fun q hq ↦ poolKeep q
        (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
      (hR.closed hWt.choose_spec).of_agree fun q hq ↦ poolKeep q
        (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
      (XHead.resultFreeOut h hT r x w hk hsm hrsp hrdi hjob hE hR).of_agree fun q hq ↦ poolKeep q
        (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to the `MUL` table's tasks' loop's start** (x86-64): `xor_dropW`'s
chain (`AtXOpen.winW`, the view of `o`, `xor_release'`'s `DrainEnd` and `Woken`, `XHead.poolDrop`), then
`XHead.poolMulStart` at the frees' end `stD`, for the frees' last runtime and the lines `l2` that `DrainEnd` returns, with
`IN_TASK` `0`, the dispatch lock free, `Pool::entry` closed and the result mutex free at `stD`. -/
theorem xor_mulStart {K0 KT : Nat} (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL : RtState),
      MulStartAt K0 rt S C m stD.data σL l2 s ∧ ¬ σL.own C.it ∧ WordAt stD.data.dmem C.it 1 0 ∧
        LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  obtain ⟨w, wk⟩ := AtXOpen.winW (Sw := Sw) h ho r x
  have hv := AtXOpen.viewEntry (Sw := Sw) h ho
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hrsp, hrdi, -, -, -, -⟩ := hv
  have hmem := xview_mem (C := C) (Sd := Sd) K0 o.data
  have hk : Kept (xmW C o.data).dmem (xview K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hsm : SameOutside (xmW C o.data).dmem (xview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [hmem]; exact Open.put_off hq
  refine (xor_release' hd h hcode hpT h56 hbud ho r x).bind fun s95 ⟨hpc, _, _, hR, hwk, hWt, σ2, l2, hE⟩ ↦ ?_
  refine (XHead.poolDrop hcode h hT hfree r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hR hpc).bind fun stD hs ↦ ?_
  exact (XHead.poolMulStart hcode h hT r w wk hk hsm hrsp hrdi rfl hE hR hWt hpc
    (XHead.poolWay h hT r w wk hk hsm hrsp hrdi (job := xorJob C) rfl hE hwk hR hs) (XHead.linesOff h hT r w wk hk hE)).mono
    fun s hs' ↦ ⟨stD, l2, hs'⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.offPool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.keep_offPool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.XHead.poolMulStart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_mulStart
