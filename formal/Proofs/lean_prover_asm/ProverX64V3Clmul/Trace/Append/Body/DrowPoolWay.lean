module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolDrop
public import ProverX64V3Clmul.Trace.Append.Body.XPoolWay

/-!
# The pool's way after the pooled publication, at the next table's entry (x86-64)

`XHead.wayOut` and `XHead.poolWay` for the table, for the runtime `σ2` and the lines `l2` that the pool contract's
`DrainEnd` returns from the view `md` of `drain`'s call:

- `drow_wayOut`: `PoolWayNew` at the wait's `out` for `σ2` and `l2` (`job_wayOut`);
- `drow_poolWay`: then the release (`PoolWayNew.of_release`), the fix-up (`PoolWayNew.of_writeL`: `IN_TASK`, the table's length, the
  chunks' entries) and the frees (`PoolWayNew.of_freeW`: `dst`'s and the tasks' blocks, their bytes `DSrc`, so `Loose` at the
  entry, no block live at the entry that `PoolWayNew` keeps live, and no line of `l2`) to the next table's entry, for the frees' last
  runtime `σF`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **`PoolWayNew` at the wait's `out`** (x86-64): from the view `md`'s `PoolWayNew` for the job's runtime `σ` and the loop's
lines `l`, the pool contract's `DrainEnd` to `dout` with the runtime `σ2` and the lines `l2`, and the workers' array as `Woken`
says. -/
theorem drow_wayOut (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (w1 : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr md.dmem dout) : PoolWayNew rt C m σ2 l2 dout := by
  rw [← hX.tab.kind] at hD
  exact job_wayOut h hT hE.jobLoop r.a (r.jobSt hX.tab.kind h.toAppendCallPre hE).1 w1 hrsp hrdi hjob hD hwk

/-- **A live block of `DSrc` bytes at the job's runtime `σ`**, for the view's `DrainEnd` to `σ2` and `l2`: live at `σ2`,
none of `l2`'s lines (a line of `l2` is `RtMem` at the view), and none of the blocks live at the entry that `PoolWayNew` keeps
(those are live at `σL`, where an `DSrc` byte is in no live block but the `RowSet`'s and the parts', which are regions). -/
theorem drow_srcBlk (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem) (w1 : PoolWayNew rt C m σ l md.dmem)
    {job : Job} {eff : Claim → DataMem → DataMem} {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md { md with dmem := dout } σ2 l2)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hf : ∀ q, InRange b.1 b.2 q → DSrc D.t C m0 σL q) :
    b ∈ σ2.live ∧ (∀ i < C.T, 0 < (l2 i).2 → lineBlock (l2 i) ≠ b) ∧
      ∀ b0 ∈ C.σ.live, (∀ i < C.T, b0 ≠ lineBlock (C.lines i)) → b0 ∉ C.regs → b0 ≠ b := by
  have hP := h.toAppendCallPre
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).1
  have hl := hE.1
  obtain ⟨-, -, hlines2, hlive2, -, -, -⟩ := hD.step
  have hla := J.la
  have hpos : 0 < b.2 := (hla.2.2 _ hb).2.2.2.2.1
  have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
  have off := fun {q} (hin : InRange b.1 b.2 q) ↦ src_off h hT hE.jobLoop hlo w1.rt hb hin (hf q hin)
  refine ⟨hlive2 b hb fun i hi e ↦ (off hq0).2.2 i hi (.inr (e ▸ hq0)), fun i hi _ e ↦ ?_, fun b0 hb0 hnl hnr e ↦ ?_⟩
  · have hin : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := e ▸ hq0
    rcases hlines2 i hi _ hin with h1 | h1 | ⟨j, hj, h1⟩
    · exact InLive.not_own hla ⟨b, hb, hq0⟩ h1
    · exact isSome_not_isNone (hKv _ (InLive.mapped hla ⟨b, hb, hq0⟩)) h1
    · exact (off hq0).2.2 j hj (.inr h1)
  · subst e
    have hbL : b0 ∈ σL.live := w0.live b0 hb0 hnl hnr
    rcases hf _ hq0 with h1 | h1 | ⟨b', hb', hin'⟩
    · exact InLive.not_own hl.laL ⟨b0, hbL, hq0⟩ h1
    · exact isSome_not_isNone (InLive.mapped hl.laL ⟨b0, hbL, hq0⟩) h1
    · have hreg : b' ∈ C.regs := by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks hb')))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb'))
      have hbl' : b' ∈ C.σ.live := by
        rcases List.mem_append.mp hb' with hb' | hb'
        · exact hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb'))
        · exact hP.blk_live (List.mem_append_right _ hb')
      exact inRange_live_apart hP.la hb0 hbl' (fun e' ↦ hnr (e' ▸ hreg)) hq0 hin'

/-- **`PoolWayNew` at the pooled frees' end** (x86-64): from the view's `DrainEnd` to `dout` returning `σ2` and `l2` and the
workers' array as `Woken` says, through the release (`XRelW` to `s`), the fix-up (`XJEndG` to `stE`) and the frees (`dst` from
`σ2` to `σ1`, the tasks from `σ1` to `σF`), `PoolWayNew` at the frees' end for `σF` and `l2`. -/
theorem drow_poolWay (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem) (w1 : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64)
    (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr md.dmem dout) {s stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem}
    (hR : XRelW C.p C.F dout s.data)
    (hx : XJEndG K0 C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
      (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE)
    (hdst : (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
        XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) :
    PoolWayNew rt C m σF l2 stD.data.dmem := by
  have hP := h.toAppendCallPre
  have PP := h.pool hT
  obtain ⟨J, -, -, -, c, -⟩ := r.jobSt hX.tab.kind hP hE
  have rT := r.toT hX.tab.kind hP hE
  have a := r.a
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, -, -, -⟩ := id hE
  obtain ⟨-, -, -, -, hown2, -, -⟩ := hD.step
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  have w95 : PoolWayNew rt C m σ2 l2 s.data.dmem :=
    PoolWayNew.of_release h hT (drow_wayOut hX h hT hE r w1 hrsp hrdi hjob hD hwk) hR.kept hR.same fun q hq ↦ by
      unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
      rcases hq with hq | hq | hq <;> (unfold InRange at hq ⊢; bv_omega)
  -- A line of `l`: a block live at `σ`.
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → InLive σ q :=
    fun {i q} hi hq ↦ by
      have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hq
        omega
      exact ⟨_, (w1.tls i hi).2.1 hp, hq⟩
  -- The fix-up's writes: `IN_TASK`, the table's length, the chunks' entries.
  obtain ⟨⟨-, -, -, -, hkE, hsE, -, -, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≤ hc.cap.toNat := a.capC
  have entBuf : ∀ {c' : Nat} {q : BitVec 64}, c' < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) →
      InRange (centry hc.ptr c' + 16#64) 8 q → InRange hc.ptr (24 * hc.cap.toNat) q := by
    intro c' q hc' hq
    have hnw := c.entNw
    unfold InRange centry at *
    bv_omega
  have lenHdr : ∀ {q : BitVec 64}, InRange (C.sf + BitVec.ofNat 64 D.t.H + BitVec.ofNat 64 24) 8 q → C.Hdr D.t q :=
    fun hq ↦ show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 _ from inRange_of_add hq (by omega) (by omega)
  have fixRt : ∀ q, C.Hdr D.t q ∨ InRange C.it 1 q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦ by
    obtain ⟨f1, f2, -, -⟩ := rT.fixedOff hP hE hq
    have hm : (st.data.dmem.get? q).isSome := by
      rcases hq with hq | hq
      · exact BarFix.mapped c.hdrM (show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 q from hq)
      · obtain rfl := eq_of_inRange_one hq
        have := c.itM 0 (by decide)
        rwa [add_ofNat_zero] at this
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact f1 h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact f2 (lineLive hi h1)
  have wE : PoolWayNew rt C m σ2 l2 stE.data.dmem := by
    refine PoolWayNew.of_writeL h hT D.t w95 hkE hsE fun q hq ↦ ?_
    rcases hq with hq | hq | ⟨c', -, hc', hq⟩
    · exact ⟨.inr (.inr (.inl hq)), fun ho ↦ fixRt q (.inr hq) (hown2 q ho),
        (hP.fixed q (.inl (.inr (.inr (.inl hq))))).2.2.2.2⟩
    · exact ⟨.inr (.inr (.inr (lenHdr hq))), fun ho ↦ fixRt q (.inl (lenHdr hq)) (hown2 q ho),
        (hP.fixed q (.inl (.inl ⟨D.t, .inl (lenHdr hq)⟩))).2.2.2.2⟩
    · have hin := entBuf hc' hq
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      have hb := (a.live _ hmem).1
      have hm := buf_dsrc hE a hin
      have off := src_off h hT hE.jobLoop hlo w1.rt hb hin hm
      refine ⟨.inr (.inl (tsrc_loose hT hE.jobLoop hm)), fun ho ↦ ?_,
        GotApart.mono ((rT.rtAt hP hE).2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hin⟩
      rcases hown2 q ho with h1 | h1 | ⟨i, hi, h1⟩
      · exact off.1 h1
      · exact isSome_not_isNone (hKv q (InLive.mapped J.la ⟨_, hb, hin⟩)) h1
      · exact off.2.2 i hi (.inr h1)
  -- `dst`'s free.
  set N := chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) with hN
  have dstSrc : ∀ q, InRange dp (8 * N) q → DSrc D.t C m0 σL q := fun q hq ↦ src_of_fresh hE.jobLoop (r.dst.fresh q hq)
  have w1' : PoolWayNew rt C m σ1 l2 d1 := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨h0, x1⟩
    · exact wE
    · have hb := r.dst.live (Nat.pos_of_ne_zero h0)
      obtain ⟨hb2, hlb, hne⟩ := drow_srcBlk hX h hT hE r hKv w1 hD hb dstSrc
      exact PoolWayNew.of_freeW h hT wE x1 hb2 (fun q hq ↦ tsrc_loose hT hE.jobLoop (dstSrc q hq)) hne hlb
  -- The tasks' free.
  rcases htask with ⟨-, rfl, rfl⟩ | ⟨h0, x2⟩
  · exact w1'
  · have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    have tSrc : ∀ q, InRange hv.ptr (32 * hv.cap.toNat) q → DSrc D.t C m0 σL q :=
      fun q hq ↦ (hl.freshT q ⟨_, hmem, hq⟩).elim .inl fun h1 ↦ .inr (.inl h1)
    have hbT := (J.tlive _ hmem).1
    obtain ⟨hb2, hlb, hne⟩ := drow_srcBlk hX h hT hE r hKv w1 hD hbT tSrc
    -- The tasks' block is not `dst`'s.
    have tneD : (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * N) := fun e ↦ by
      have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
      have hT1 : InLive σT hv.ptr := ⟨_, (hl.live _ hmem).1, h0'⟩
      have hT2 : ¬ InRegions ((C.hc0 D.t).block 24) hv.ptr := fun ⟨b, hb, hin⟩ ↦ by
        obtain ⟨e', ho⟩ := g.buf _ ⟨b, hb, hin⟩
        have hk0 := hP.live_ok (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
        exact (hl.freshT _ ⟨_, hmem, h0'⟩).elim ho (isSome_not_isNone (by rw [e']; exact hk0.2.2))
      have hd : InRange dp (8 * N) hv.ptr := by
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only at e1 e2
        rw [← e1, ← e2]
        exact h0'
      exact (r.dst.off _ hd).2 ⟨hT1, hT2⟩
    have hb1 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := by
      rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
      · exact hb2
      · rw [x1.live]; exact (List.mem_erase_of_ne tneD).mpr hb2
    exact PoolWayNew.of_freeW h hT w1' x2 hb1 (fun q hq ↦ tsrc_loose hT hE.jobLoop (tSrc q hq)) hne hlb

/-- **The lines `l2` that the pooled dispatch's `DrainEnd` returns are none of a later table `nx`'s blocks or those of the
tables after it, nor the parts'** (`LinesOff C l2 nx`): such a block is live at the loop's start `σL` (`TabGap`) and at the job's
runtime `σ`, so its bytes are not `σ`'s and mapped, and none of the loop's lines `l` (`LinesOff C l D.t`, apart at `σL`); a line
of `l2` is `RtMem` at the view (`RtStep`). -/
theorem drow_linesOff (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem)
    {job : Job} {eff : Claim → DataMem → DataMem} {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md { md with dmem := dout } σ2 l2)
    {nx : Tbl} (hnx : D.t.idx < nx.idx) : LinesOff C l2 nx := by
  have hP := h.toAppendCallPre
  obtain ⟨J, -⟩ := r.jobSt hX.tab.kind hP hE
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).1
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  obtain ⟨-, -, hlines2, -, -, -, -⟩ := hD.step
  -- A block of a later table or of the parts, live at `σL`, not the table's old buffer: no line of `l2`.
  have off : ∀ {b : BitVec 64 × Nat}, b ∈ C.σ.live → b ∈ σL.live → b ∉ (C.hc0 D.t).block 24 →
      (∀ j < C.T, 0 < (l j).2 → lineBlock (l j) ≠ b) → ∀ i < C.T, lineBlock (l2 i) ≠ b := by
    intro b hb0 hbL hnb hlb i hi e
    have hpos : 0 < b.2 := (hP.la.2.2 _ hb0).2.2.2.2.1
    have hq0 : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have hbσ : b ∈ σ.live := r.a.blk b (hl.liveL b hbL) hnb
    have hin : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 b.1 := e ▸ hq0
    rcases hlines2 i hi _ hin with h1 | h1 | ⟨j, hj, h1⟩
    · exact InLive.not_own J.la ⟨b, hbσ, hq0⟩ h1
    · exact isSome_not_isNone (hKv _ (InLive.mapped J.la ⟨b, hbσ, hq0⟩)) h1
    · have hp : 0 < (l j).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at h1
        omega
      exact inRange_live_apart hl.laL ((w0.tls j hj).2.1 hp) hbL (hlb j hj hp) h1 hq0
  intro i hi _
  refine ⟨fun t ht hb ↦ ?_, fun hb ↦ ?_⟩
  · have hlt : D.t.idx < t.idx := Nat.lt_of_lt_of_le hnx ht
    have hne : t ≠ D.t := fun e ↦ by subst e; exact Nat.lt_irrefl _ hlt
    exact off (hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks hb))) (g.later t hlt _ hb).1
      (fun hb' ↦ hP.sfApart t D.t hne _ hb (CallG.buf_sfBlk hb'))
      (fun j hj hp e ↦ (hlo j hj hp).1 t (Nat.le_of_lt hlt) (e ▸ hb)) i hi rfl
  · exact off (hP.blk_live (List.mem_append_right _ hb)) (g.parts _ hb).1
      (fun hb' ↦ h.bpOther _ hb (CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) (fun j hj hp e ↦ (hlo j hj hp).2 (e ▸ hb)) i hi rfl

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_wayOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_srcBlk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_poolWay
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_linesOff
