module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolKeep

/-!
# The dispatch lock and the result mutex free after the pooled publication (x86-64)

`XHead.lockFreeOut`, `XHead.resultFreeOut` and `XRelW.closed` for the table, carried to the frees' end:

- `dview_o`: the view's memory is the opening's but for the window's `Pool` words (`xmW`) and the return slot;
- `drow_poolOut`: the `Pool`'s words from `p + 536` to `p + 560` at the wait's `out` are the view's: none of `DrainEnd.run`'s
  exceptions (`drain`'s stack, the counter and the counts, `LateFree`, `RtMem`) and no row (a row's byte is `Loose`);
- `drow_lockOut`: after the release (`XRelW`), the fix-up and the frees, the dispatch lock is free (its futex word the release's
  `0`, its poison byte the view's), `Pool::entry` closed (the dispatch's `Waited`), the result mutex free and no payload (the
  mutex's word and the payload the release's `0`, its poison byte the view's), at the frees' end: the fix-up and the frees
  keep the `Pool`'s bytes.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The view's memory is the opening's** but for the window's `Pool` words and the return slot at `F - 8`. -/
theorem dview_o (K0 : Nat) (o : MachineData) {q : BitVec 64} (hw : ¬ WinW C.p q) (hr : ¬ InRange (C.F - 8#64) 8 q) :
    (P.view K0 C Sd o).dmem.get? q = o.dmem.get? q := by
  rw [dview_mem, Open.put_off hr]
  show (Open.put (Open.put o.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]

/-- **The `Pool`'s words from `p + 536` at the wait's `out` are the view's.** -/
theorem drow_poolOut (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st)
    (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData} (hKv : Kept st.data.dmem md.dmem)
    (hway : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {q : BitVec 64} (hq : InRange (C.p + BitVec.ofNat 64 536) 24 q) : dout.get? q = md.dmem.get? q := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hcon := (tabCtx hX.tab.kind hP J).hc
  have hthr : σ.thr = C.σ.thr := hway.since.threads.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have hlo := E.ready.2.2.1 hT
  have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
    BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hp⟩)
  have h' := E.shared.2.2.2.1 q hpb
  have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  obtain ⟨cs, ht, hso⟩ := hD.run
  rw [hjob] at ht
  have e := appendEff_tiles (L := tLayout D.t C hv dp cp) ht md.dmem
  simp only [show (tLayout D.t C hv dp cp).chunkPtr = cp from rfl] at e
  rw [e] at hso
  refine (hso q fun hx ↦ ?_).trans
    (doneTo_out hcon (fun _ _ hi hr ↦ notLoose (tsrc_loose hT hE.jobLoop (drow_rowWhere hX hE r.a J hi hr).2)) _ _ _ _)
  rcases hx with hx | hx | hx | ⟨hx, -⟩
  · exact h'.1 (drain_sub hP hrsp (scratchRet_of_scratch hx)).1
  · rw [hrdi] at hx
    unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
    rcases hx with hx | hx | hx
    · unfold InRange poolCounter at hx; unfold InRange at hq; bv_omega
    · unfold InRange poolEntry at hx; unfold InRange at hq; bv_omega
    · unfold InRange poolExited at hx; unfold InRange at hq; bv_omega
  · rcases hx with lm | ⟨i, -, hi, ha⟩
    · have lm' : LateMem C.σ C.T C.tbs q := by
        unfold LateMem StartMem at lm ⊢
        rwa [hthr] at lm
      exact (hlo q lm').1 hp
    · have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      have ha' : InRange C.wp (workerBytes * C.T) q := by
        unfold NoWrap workerBytes at anw
        unfold InRange workerBytes at *
        bv_omega
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers pnw anw ha' hp
  · exact drow_poolRt h hT hE hs hKv hway hp hx

/-- **The dispatch lock and the result mutex free, `Pool::entry` closed, after the pooled frees** (x86-64): from the
view `md` whose lock's and mutex's poison bytes and payload are `0` (`hpz`, `hrf`), the dispatch's `DrainEnd` to the wait's
`out` memory `dout` with `Waited` there, the release (`XRelW` to `s`), the fix-up (`XJEndG` to `stE`) and the frees (to
`stD`). -/
theorem drow_lockOut (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st)
    (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData} (hKv : Kept st.data.dmem md.dmem)
    (hway : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    (hpz : WordAt md.dmem (C.p + BitVec.ofNat 64 540) 1 0) (hrf : ResultFree C md.dmem)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hWt : ∃ j, Waited C.p j dout) {s stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem}
    (hR : XRelW C.p C.F dout s.data) {kE : Nat}
    (hx : XJEndG kE C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
      (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE)
    (hdst : (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
        XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) :
    LockFree C stD.data.dmem ∧ EntryClosed C stD.data.dmem ∧ ResultFree C stD.data.dmem := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  obtain ⟨J, -, -, -, c, -⟩ := r.jobSt hX.tab.kind hP hE
  have a := r.a
  obtain ⟨hl, -, -, -, -, -, -⟩ := id hE
  obtain ⟨-, -, -, -, hown2, -, -⟩ := hD.step
  have hkept := hD.saved.2
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  -- The release's poison bytes and the view's.
  have pois : ∀ {o' : Nat}, (o' = 540 ∨ o' = 548) →
      s.data.dmem.get? (C.p + BitVec.ofNat 64 o') = md.dmem.get? (C.p + BitVec.ofNat 64 o') := fun {o'} ho ↦ by
    refine (hR.same _ fun hw ↦ ?_).trans (drow_poolOut hX h hT hE hs r hKv hway hrsp hrdi hjob hD ?_)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hw with hw | hw | hw <;> (unfold InRange at hw; bv_omega)
    · unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      unfold InRange
      bv_omega
  have lf : LockFree C s.data.dmem := ⟨hR.lock, hpz.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact pois (.inl rfl)⟩
  have rf : ResultFree C s.data.dmem := by
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, hR.payload⟩
    rw [Nat.zero_div]
    by_cases h4 : i < 4
    · have := hR.mutex.byte h4
      rwa [Nat.zero_div] at this
    · obtain rfl : i = 4 := by omega
      have e := hrf.mutex.byte (i := 4) (by omega)
      rw [Nat.zero_div, add_ofNat_add_ofNat] at e
      rw [add_ofNat_add_ofNat, pois (.inr rfl)]
      exact e
  have cl : EntryClosed C s.data.dmem := hR.closed hWt.choose_spec
  -- The fix-up and the frees keep the `Pool`'s bytes.
  obtain ⟨⟨-, -, -, -, hkE, hsE, -, -, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≤ hc.cap.toNat := a.capC
  have keep : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → stD.data.dmem.get? q = s.data.dmem.get? q := by
    intro q hq
    have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
    have h' := E.shared.2.2.2.1 q hpb
    have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
      rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
      · exact h'.2.1 h1
      · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
      · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
      · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
    have hrt := drow_poolRt h hT hE hs hKv hway hq
    have e0 := DPool.pool h hT hE hs q hq
    have hmS : (s.data.dmem.get? q).isSome := hR.kept q (hkept q hrt (hKv q (by rw [e0.1]; exact e0.2.1)))
    have ho2 : ¬ σ2.own q := fun ho ↦ hrt (hown2 q ho)
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs' ↦
      h'.1 (hP.low_scr (inRange_le hs' (by omega)))
    have hEq : stE.data.dmem.get? q = s.data.dmem.get? q := hsE q fun hw ↦ by
      rcases hw with hw | hw | ⟨c', -, hcN, hw⟩
      · exact (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl hw)))))).1 hpm
      · exact (offPool h hT (.inl (.inl ⟨D.t,
          .inl (show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 q from inRange_of_add hw (by omega) (by omega))⟩))).1 hpm
      · have hnw := c.entNw
        have hin : InRange hc.ptr (24 * hc.cap.toNat) q := by
          unfold InRange centry at *
          bv_omega
        exact notLoose (tsrc_loose hT hE.jobLoop (buf_dsrc hE a hin))
    have hmE : (stE.data.dmem.get? q).isSome := hkE q hmS
    have nd : ¬ InRange dp (8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) q := fun hd ↦
      notLoose (tsrc_loose hT hE.jobLoop (src_of_fresh hE.jobLoop (r.dst.fresh q hd)))
    have nt : ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun ht' ↦ by
      have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      exact notLoose (tsrc_loose hT hE.jobLoop ((hl.freshT q ⟨_, hmem, ht'⟩).elim .inl fun h1 ↦ .inr (.inl h1)))
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho2⟩
      · exact x1.keepAt hmE ho2 stk nd
    rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
    · rw [hd, e1, hEq]
    · rw [(x2.keepAt m1 o1 stk nt).1, e1, hEq]
  exact ⟨lf.of_agree fun q hq ↦ keep q (BarFix.sub hq
      (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    cl.of_agree fun q hq ↦ keep q (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    rf.of_agree fun q hq ↦ keep q (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

end

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled publication from its opening `o` to the next table's entry** (x86-64), for any later table `nx`: with the
result mutex free and the dispatch lock's poison byte `0` at the opening, `AtDOpen.dropped` (the one dispatch, the release,
the fix-up and the frees) reaches the next table's entry (`NextAt D.t nx`) for the frees' last runtime `σF` and the lines
`l2` that the dispatch's `DrainEnd` returns: `PoolWayFree` (`drow_poolWay`, `drow_lockOut`), the lines none of the blocks of
the tables from `nx` on nor the parts' (`drow_linesOff`), and what the next table's entry takes (`drow_tabIn`). -/
theorem AtDOpen.next (hX : P.Ok) {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtDOpen P K0 rt S C m o)
    (hrf : ResultFree C o.data.dmem) (hpz : WordAt o.data.dmem (C.p + BitVec.ofNat 64 540) 1 0)
    {nx : Tbl} (hnx : D.t.idx < nx.idx) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      NextAt D.t nx (K0 + D.oN) rt S C m σF l2 stD) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev⟩ :=
    AtDOpen.dropped hX (Sw := Sw) hd h hfree hcode hpT h56 hbud ho hrf
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  -- The opening's `Pool` bytes from `p + 540` at the view: none of the window's words, off the frame.
  have atView : ∀ q, InRange (C.p + BitVec.ofNat 64 536) 24 q → 4 ≤ (q - (C.p + BitVec.ofNat 64 536)).toNat →
      (P.view K0 C Sd o.data).dmem.get? q = o.data.dmem.get? q := fun q hq h4 ↦ by
    have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
      BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
    refine dview_o K0 o.data (fun hw ↦ ?_) fun hr ↦
      (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hp⟩))).1 (hP.low_scr (low_of_frame hF (inRange_le hr (by omega))))
    unfold WinW InRange poolCounter poolEntry poolExited poolJob at hw
    unfold InRange at hq
    bv_omega
  have hpzV : WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 540) 1 0 := hpz.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact atView _ (by unfold InRange; bv_omega) (by bv_omega)
  have hrfV : ResultFree C (P.view K0 C Sd o.data).dmem := hrf.of_agree fun q hq ↦
    atView q (by unfold InRange at hq ⊢; bv_omega) (by unfold InRange at hq; bv_omega)
  refine hev.mono fun stD ⟨s, s', σ2, l2, hpc, hout, hR, hwk, hWt, hD, stE, σ1, d1, σF, hx, hdst, htask, hpcD, hrspD,
    hdfD, hrbxD, hr14D, hrsD, htabD, hfwD⟩ ↦ ?_
  have hj : (appendJob .drow (slot C.F 96) (Tbl.vt D.t) (tLayout D.t C hv dp cp).n).tasks =
    (tLayout D.t C hv dp cp).n := rfl
  obtain ⟨hlf, hcl, hrF⟩ := drow_lockOut hX h hT hE hs r hKv hW hrsp hrdi hpzV hrfV hj hD hWt hR hx hdst htask
  have hwF := drow_poolWay hX h hT hE r hKv hW hrsp hrdi hj hD hwk hR hx hdst htask
  exact ⟨σF, l2, drow_tabIn hX h hT hE r hKv hst hW hrsp hrdi hj hD hR hx hdst htask hrsD htabD hfwD hwF,
    fun _ ↦ ⟨⟨hwF, hlf, hcl, hrF⟩,
      drow_linesOff hX h hT hE r hKv hD hnx⟩, hpcD, hrspD, hdfD, hrbxD, hr14D⟩

/-- **A `.drow` table's pooled path** (x86-64): from `POOL`'s test (`DPool`, two tasks and two threads at least) after the table's
tasks' loop from `m0` (`TLoopEndAt`), with the dispatch lock free, `Pool::entry` closed and the result mutex free at `m0`, to the
next table's entry (`NextAt D.t nx`): `drow_pool_open`, then `AtDOpen.next`. -/
theorem DPool.next (hX : P.Ok) {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hfr : LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {nx : Tbl} (hnx : D.t.idx < nx.idx) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (σF : RtState) (l2 : Nat → BitVec 64 × Nat),
      NextAt D.t nx (K0 + D.oN) rt S C m σF l2 stD) st := by
  obtain ⟨hlf, hcl, hrf⟩ := hfr
  have hT : 2 ≤ C.T := hs.2.2.1
  refine (drow_pool_open hX hcode h hT hE hlf hcl hs).bind fun o ⟨hpc, h2, mL, hdm, hsp, hdf, _, w⟩ ↦ ?_
  exact AtDOpen.next hX hd h hfree hcode hpT h56 hbud ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hdm, hsp, hdf, hpc, h2, w⟩
    (dopen_resultFree h hT hE hs hdm w hrf) (dopen_poison h hT hE hs hdm w hlf) hnx

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dview_o
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_poolOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_lockOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DPool.next
