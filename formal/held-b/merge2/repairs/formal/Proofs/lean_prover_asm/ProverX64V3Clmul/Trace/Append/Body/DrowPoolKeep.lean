module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolWay
public import ProverX64V3Clmul.Trace.Append.Body.TabNext

/-!
# What the next table's entry takes after the pooled publication (x86-64)

From the job at `POOL`'s test `st` (`JRaw`, the runtime `σ`), the view `md` of `drain`'s call, its `DrainEnd` to `dout`
(the runtime `σ2`), the release (`XRelW`), the fix-up (`XJEndG`) and the frees (to `σF`, at the next table's entry):

- `drow_keepOut`: a fixed byte or a byte of a block of the `RowSet` or the parts, mapped at `st`, not `σ`'s, in no line of `l`
  and none of the table's bytes (`TTab D.t`), `dst`'s or the tasks', is `st`'s at the frees' end and not `σF`'s: it is off
  `DrainEnd.run`'s exceptions (`offPool`, `drow_poolKeep`), every row, the release's, the fix-up's and the frees' writes;
- `drow_tabIn`: `TabIn D.t` at the frees' end. The bytes that the resize keeps are in no live block at `σ` (`TRaw.keepK`), so
  none of the exclusions, and in no block new at `σ2` (`RtStep`: such a block is `RtMem` at the view); the parts' blocks and
  the later tables' are live at `σ`, none of the table's places (`TRaw.later`) and none of the lines `l` (`LinesOff C l
  D.t`), so live at `σ2` (`RtStep`) and at `σF`; `IN_TASK` is the fix-up's `0`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **A byte the pooled publication and its frees keep**: at the frees' end `POOL`'s test's, not the runtime's. -/
theorem drow_keepOut (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem)
    (hst : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
      md.dmem.get? q = st.data.dmem.get? q)
    (hway : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem} (hR : XRelW C.p C.F dout s.data) {kE : Nat}
    (hx : XJEndG kE C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
      (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE)
    (hdst : (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
        XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat)))
    {q : BitVec 64} (npm : ¬ PoolMem C.p C.wp C.T m.dmem q) (nlm : ¬ LateMem C.σ C.T C.tbs q) (hlo : ¬ low C.F S q)
    (hm : (st.data.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hln : ∀ i < C.T, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q)
    (htab : ¬ TTab D.t C hc cp q)
    (hd : ¬ InRange dp (8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) q)
    (ht : ¬ InRange hv.ptr (32 * hv.cap.toNat) q) :
    stD.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σF.own q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨J, -, -, -, c, -⟩ := r.jobSt hX.tab.kind hP hE
  have hcon := (tabCtx hX.tab.kind hP J).hc
  obtain ⟨-, -, -, -, hown2, -, -⟩ := hD.step
  -- The dispatch's exceptions.
  have np : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hq ↦ npm ⟨hT, .inl hq⟩
  have nlate : ¬ LateFree σ C.wp C.T C.tbs q := notLateFree h hT hway.since.threads.2 npm nlm
  have nrt : ¬ RtMem σ C.T l md.dmem q := by
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact hln i hi h1
  have offR : OffRows .drow (tLayout D.t C hv dp cp) q := fun i _ hi0 hr0 ↦ by
    have hi : i < (C.Q D.t).tpos (C.start D.t) ((C.Q D.t).idx (C.Q D.t).P 0) := hi0
    have hr : rowReg .drow cp i q := hr0
    have hposn := (C.Q D.t).tpos_idx0 (C.start D.t) _ (Nat.le_refl _)
    have hcN : i / 16384 < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) := by
      rw [hposn] at hi
      unfold chunksOf
      omega
    have hl : (cp (i / 16384), RowKind.drow.size * 16384) ∈ σ.live :=
      Tbl.cb_drow hX.tab.kind ▸ J.chunks _ hcN
    have hw := (J.la.2.2 _ hl).2.1
    exact htab (.inr (.inr (.inl ⟨_, hcN, by
      rw [Tbl.cb_drow hX.tab.kind]
      exact inBlock_inRange (row_inBlock .drow cp i hw) hw hr⟩)))
  have e1 : s.data.dmem.get? q = st.data.dmem.get? q :=
    (drow_poolKeep hX hrdi hjob hD hR (fun hs ↦ hlo (drain_low hP hrsp (scratchRet_of_scratch hs))) np nlate nrt).trans
      ((doneTo_out hcon offR _ _ _ _).trans (hst q np (fun hr ↦ hlo (low_of_frame hF (inRange_le hr (by omega))))
        fun hg ↦ hlo (slot_range_low hF (by omega) hg)))
  -- The fix-up and the frees.
  obtain ⟨⟨-, -, -, -, -, hsE, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≤ hc.cap.toNat := r.a.capC
  have e2 : stE.data.dmem.get? q = s.data.dmem.get? q := hsE q fun hw ↦ htab <| by
    rcases hw with hw | hw | ⟨c', -, hc', hw⟩
    · exact .inl hw
    · exact .inr (.inl (show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 q from inRange_of_add hw (by omega) (by omega)))
    · refine .inr (.inr (.inr ?_))
      have hnw := c.entNw
      unfold InRange centry at *
      bv_omega
  have hmE : (stE.data.dmem.get? q).isSome := by rw [e2, e1]; exact hm
  have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦ hlo (inRange_le hs (by omega))
  have ho2 : ¬ σ2.own q := fun h' ↦ nrt (hown2 q h')
  obtain ⟨e3, m3, o3⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
    rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
    · exact ⟨rfl, hmE, ho2⟩
    · exact x1.keepAt hmE ho2 stk hd
  rcases htask with ⟨-, rfl, hd'⟩ | ⟨-, x2⟩
  · exact ⟨by rw [hd', e3, e2, e1], o3⟩
  · have k := x2.keepAt m3 o3 stk ht
    exact ⟨by rw [k.1, e3, e2, e1], k.2.2⟩

/-- **`TabIn D.t` after the pooled publication's frees** (x86-64), from what `drow_poolDrop` gives at the frees' end: `RsRt`, the
table's bytes the fix-up's and not `σF`'s, the frame's words `POOL`'s test's. -/
theorem drow_tabIn (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem)
    (hst : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
      md.dmem.get? q = st.data.dmem.get? q)
    (hway : PoolWayNew rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem} (hR : XRelW C.p C.F dout s.data) {kE : Nat}
    (hx : XJEndG kE C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
      (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE)
    (hdst : (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
      (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
        XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0))))
    (htask : (hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
      (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat)))
    (hrF : RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σF stD.data.dmem)
    (htab : ∀ q, TTab D.t C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q ∧ ¬ σF.own q)
    (hfw : ∀ o v : Nat, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v →
      WordAt stD.data.dmem (slot C.F o) 8 v) (hwF : PoolWayNew rt C m σF l2 stD.data.dmem) :
    TabIn D.t rt S C m σF stD.data.dmem := by
  have hP := h.toAppendCallPre
  have rT := r.toT hX.tab.kind hP hE
  have la : LiveApart σ st.data.dmem := rT.job.la
  have keepP := fun {q} ↦ drow_keepOut hX (q := q) h hT hE r hKv hst hway hrsp hrdi hjob hD hR hx hdst htask
  have keep := fun {q} (hf : C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q ∨ upper C.F q) ↦
    have o := keep_offPool h hT hf
    keepP o.1 o.2.1 o.2.2
  obtain ⟨-, -, -, -, -, -, -, -, hwtls, hwsf, -, hwpp, -, -, hw0, hlast, hwP⟩ := id hE
  have hne := hX.tab.nkec
  have hlo : LinesOff C l D.t := (hw0 hT).2
  obtain ⟨-, -, hlines2, hlive2, -, hnew2, -⟩ := hD.step
  have hx' := hx
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hK : ∀ q, tabKr D.t C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr D.t q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh D.t ht'⟩
  -- A line of `l`: a block live at `σ`.
  have linePos : ∀ {i : Nat} {q : BitVec 64}, InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → 0 < (l i).2 :=
    fun {i q} hq ↦ Nat.pos_of_ne_zero fun h0 ↦ by
      simp only [lineBlock, lineBytes, InRange, h0] at hq
      omega
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q →
      lineBlock (l i) ∈ σ.live := fun {i q} hi hq ↦ (hway.tls i hi).2.1 (linePos hq)
  -- The frees only take blocks away.
  have subF : ∀ b ∈ σF.live, b ∈ σ2.live := fun b hb ↦ by
    have hb1 : b ∈ σ1.live := by
      rcases htask with ⟨-, rfl, -⟩ | ⟨-, x2⟩
      · exact hb
      · rw [x2.live] at hb; exact List.mem_of_mem_erase hb
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
    · exact hb1
    · rw [x1.live] at hb1; exact List.mem_of_mem_erase hb1
  -- A mapped byte in no live block at `σ` and not `σ`'s: in no live block at `σF` (a block new at `σ2` is `RtMem` at the view).
  have notLiveF : ∀ {q}, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σF q := by
    rintro q hm ho hnl ⟨b, hb, hin⟩
    by_cases hb0 : b ∈ σ.live
    · exact hnl ⟨b, hb0, hin⟩
    · rcases hnew2 b (subF b hb) hb0 q hin with h1 | h1 | ⟨i, hi, h1⟩
      · exact ho h1
      · exact isSome_not_isNone (hKv q hm) h1
      · exact hnl ⟨_, lineLive hi h1, h1⟩
  -- The table's bytes at the view, as at `POOL`'s test, and after the release: the job's rows done.
  have hF : FrameFit S C.F := hP.frameFit
  have outMd : ∀ q, OutB D.t C hc cp q → md.dmem.get? q = st.data.dmem.get? q ∧
      s.data.dmem.get? q = (doneTo .drow (tLayout D.t C hv dp cp) 0 (tLayout D.t C hv dp cp).n 0 md.dmem).get? q := fun q hq ↦ by
    obtain ⟨lo, ln⟩ := rT.outPool h hT hE hq
    obtain ⟨hm, ho, hlo', -⟩ := rT.outOff hP hE hq
    obtain ⟨npm, nlm⟩ := loose_pool h hT lo
    have np : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hq ↦ npm ⟨hT, .inl hq⟩
    refine ⟨hst q np (fun hr ↦ hlo' (low_of_frame hF (inRange_le hr (by omega)))) fun hg ↦ hlo' (slot_range_low hF (by omega) hg),
      drow_poolKeep hX hrdi hjob hD hR (fun hs ↦ hlo' (drain_low hP hrsp (scratchRet_of_scratch hs))) np
        (notLateFree h hT hway.since.threads.2 npm nlm) ?_⟩
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact ln i hi h1
  refine
    { rs := hrF
      kr := fun q hq ↦ ?_
      later := fun b hb ↦ ?_
      saved := rT.outAt h hE (lF := l2) (hD.step.2.2.2.2.2.2.trans (frees_threads hdst htask)) (fun q hp hlo' hm ho nT nd nt ↦ keepP (hp hT).1.1 (hp hT).1.2 hlo' hm ho (hp hT).2 nT nd nt)
        (fun q ↦ notLiveF) (fun b hb hne hk ↦ frees_live hdst htask (hlive2 b hb fun i hi e ↦
          have hpos := (la.2.2 _ hb).2.2.2.2.1
          hne hT i hi (linePos (q := b.1) (by rw [← e]; unfold InRange; simp; exact hpos)) e.symm) (la.2.2 _ hb).2.2.2.2.1 hk)
        (fun _ b hb hne i hi _ ↦ newLines_ne la hKv hlines2 (fun j hj hp ↦ (hway.tls j hj).2.1 hp) hb hne i hi)
        (fun _ ↦ hwF.tls) (rT.tabOut hP hE (fun q hq ↦ (outMd q hq).1) (fun q hq ↦ by rw [hX.tab.kind]; exact (outMd q hq).2) hx'.mem
          fun q hq ↦ (htab q (.inr hq)).1) fun q hq ↦ (htab q (.inr (.inl hq))).2
      it0 := hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1
      itOwn := (htab C.it (.inl hii)).2
      itLive := ?_
      wTls := hfw _ _ (by omega) (by omega) (by omega) (rT.frameW hP (by omega) hwtls)
      wSf := hfw _ _ (by omega) (by omega) (by omega) (rT.frameW hP (by omega) hwsf)
      wPp := hfw _ _ (by omega) (by omega) (by omega) (rT.frameW hP (by omega) (hwpp hne))
      wLast := hfw _ _ (by omega) (by omega) (by omega) (rT.frameW hP (.inr (.inr (.inr ⟨hne, by omega, by omega⟩))) hlast)
      wP := hfw _ _ (by omega) (by omega) (by omega) (rT.frameW hP (by omega) hwP) }
  · -- The bytes the resize keeps: in no live block at `σ`.
    obtain ⟨e, hm, ho, hnl⟩ := rT.keepK hP hE hK hq
    obtain ⟨nT, nd, nt⟩ := rT.offTab hnl (hK q hq).1 (hK q hq).2
    have hmS : (st.data.dmem.get? q).isSome := by rw [e]; exact hm
    obtain ⟨⟨-, -, hfx, -⟩, -⟩ := hq
    obtain ⟨e', o'⟩ := keep (.inl hfx) hmS ho (fun i hi hin ↦ hnl ⟨_, lineLive hi hin, hin⟩) nT nd nt
    exact ⟨e'.trans e, o', notLiveF hmS ho hnl⟩
  · -- A parts' block or a later table's: live at `σ`, no line of `l`, neither `dst`'s nor the tasks' block.
    obtain ⟨hb0, -, hbJ, hbq⟩ := rT.later hP hE hb
    have hpos : 0 < b.2 := (hP.la.2.2 _ hb0).2.2.2.2.1
    have self : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have neLine : ∀ i < C.T, b ≠ lineBlock (l i) := fun i hi e ↦ by
      have o := hlo i hi (linePos (q := b.1) (e ▸ self))
      rcases hb with hb | ⟨t', ht', hb⟩
      · exact o.2 (e ▸ hb)
      · exact o.1 t' (Nat.le_of_lt ht') (e ▸ hb)
    have hreg : b ∈ C.sfBlks ++ C.Bp := by
      rcases hb with hb | ⟨t', -, hb⟩
      · exact List.mem_append_right _ hb
      · exact List.mem_append_left _ (CallG.mem_sfBlks hb)
    refine ⟨?_, fun q hq ↦ ?_⟩
    · have hb2 := hlive2 b hbJ neLine
      have hb1 : b ∈ σ1.live := by
        rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
        · exact hb2
        · rw [x1.live]
          exact (List.mem_erase_of_ne fun e ↦ (hbq _ self).2.2.2.1 (by rw [e] at self ⊢; exact self)).mpr hb2
      rcases htask with ⟨-, rfl, -⟩ | ⟨-, x2⟩
      · exact hb1
      · rw [x2.live]
        exact (List.mem_erase_of_ne fun e ↦ (hbq _ self).2.2.2.2 (by rw [e] at self ⊢; exact self)).mpr hb1
    · obtain ⟨e, hm, nT, nd, nt⟩ := hbq q hq
      exact (keep (.inr (.inl ⟨b, hreg, hq⟩)) (by rw [e]; exact hm) (InLive.not_own la ⟨b, hbJ, hq⟩)
        (fun i hi hin ↦ inRange_live_apart la hbJ (lineLive hi hin) (neLine i hi) hq hin) nT nd nt).1.trans e
  · -- `IN_TASK`.
    obtain ⟨f1, f2, -, -⟩ := rT.fixedOff hP hE (.inr hii)
    refine notLiveF ?_ f1 f2
    have := r.it1.1 0 (by decide)
    rwa [add_ofNat_zero] at this

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_keepOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_tabIn
