module

public import ProverX64V3Clmul.Trace.Append.Body.SetPoolWay
public import ProverX64V3Clmul.Trace.Append.Body.TabNext

/-!
# What the next table's entry takes after the pooled `SET` publication (x86-64)

From the `SET` job at `POOL`'s test (`SOpened`), the dispatch's result (`SDispatched`), the release (`XRelW`), the fix-up and the frees
(`SFreed`, at `.LRowSetAppend_321`):

- `set_keepOut`: a fixed byte or a byte of a block of the `RowSet` or the parts, mapped at `POOL`'s test, not `σ`'s, in no line of `l`
  and none of the `SET` table's bytes (`TTab .set`), `dst`'s or the tasks', is `POOL`'s test's at the frees' end and not `σF`'s: it is
  off `DrainEnd.run`'s exceptions (`offPool`, `set_poolKeep`), every row, the release's, the fix-up's and the frees' writes;
- `set_tabIn`: `TabIn .set` at the frees' end. The bytes that the resize keeps are in no live block at `σ` (`TRaw.keepK`), so none of
  the exclusions, and in no block new at `σ2` (`RtStep`: such a block is `RtMem` at the view); the parts' blocks and the later
  tables' are live at `σ`, none of the table's places (`TRaw.later`) and none of the lines `l` (`LinesOff C l .set`), so live
  at `σ2` (`RtStep`) and at `σF`; `IN_TASK` is the fix-up's `0`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **A byte the pooled `SET` publication and its frees keep**: at the frees' end `POOL`'s test's, not the runtime's. -/
theorem set_keepOut (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2)
    {s' stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem} (hR : XRelW C.p C.F s.data.dmem s'.data)
    (fr : SFreed K0 rt S C m σT d0 hv st hc cp dp s'.data.dmem σ2 stE σ1 d1 σF stD)
    {q : BitVec 64} (npm : ¬ PoolMem C.p C.wp C.T m.dmem q) (nlm : ¬ LateMem C.σ C.T C.tbs q) (hlo : ¬ low C.F S q)
    (hm : (st.data.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hln : ∀ i < C.T, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q)
    (htab : ¬ TTab .set C hc cp q)
    (hd : ¬ InRange dp (8 * chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0)) q)
    (ht : ¬ InRange hv.ptr (32 * hv.cap.toNat) q) :
    stD.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σF.own q := by
  have hT : 2 ≤ C.T := w.pool.2.2.1
  obtain ⟨hE, -, r, hKv, hst, hway, hrsp, -, -, -⟩ := id w
  obtain ⟨hx, hdst, htask, -, -, -, -, -, -, -, -⟩ := fr
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have J := (r.toT hP hE).job
  obtain ⟨c, -⟩ := r.clG hP hE
  have hcon := (tabCtxK (k := .srow) rfl (by decide) (by decide) hP J).hc
  obtain ⟨-, -, -, -, hown2, -, -⟩ := dd.drain.step
  -- The dispatch's exceptions.
  have np : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hq ↦ npm ⟨hT, .inl hq⟩
  have nlate : ¬ LateFree σ C.wp C.T C.tbs q := notLateFree h hT hway.since.threads.2 npm nlm
  have nrt : ¬ RtMem σ C.T l (sview K0 C Sd o).dmem q := by
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact hln i hi h1
  have offR : OffRows .srow (tLayout .set C hv dp cp) q := fun i _ hi0 hr0 ↦ by
    have hi : i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) := hi0
    have hr : rowReg .srow cp i q := hr0
    have hposn := (C.Q .set).tpos_idx0 (C.start .set) _ (Nat.le_refl _)
    have hcN : i / 16384 < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) := by
      rw [hposn] at hi
      unfold chunksOf
      omega
    have hl : (cp (i / 16384), RowKind.srow.size * 16384) ∈ σ.live := J.chunks _ hcN
    have hw := (J.la.2.2 _ hl).2.1
    exact htab (.inr (.inr (.inl ⟨_, hcN, inBlock_inRange (row_inBlock .srow cp i hw) hw hr⟩)))
  have e1 : s'.data.dmem.get? q = st.data.dmem.get? q :=
    (set_poolKeep w dd hR (fun hs ↦ hlo (drain_low hP hrsp (scratchRet_of_scratch hs))) np nlate nrt).trans
      ((doneTo_out hcon offR _ _ _ _).trans (hst q np (fun hr ↦ hlo (low_of_frame hF (inRange_le hr (by omega))))
        fun hg ↦ hlo (slot_range_low hF (by omega) hg)))
  -- The fix-up and the frees.
  obtain ⟨⟨-, -, -, -, -, hsE, -⟩, -⟩ := hx
  have hcap : chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) ≤ hc.cap.toNat := r.a.capC
  have e2 : stE.data.dmem.get? q = s'.data.dmem.get? q := hsE q fun hw ↦ htab <| by
    rcases hw with hw | hw | ⟨c', -, hc', hw⟩
    · exact .inl hw
    · exact .inr (.inl (show InRange (C.sf + BitVec.ofNat 64 64) 32 q from inRange_of_add hw (by omega) (by omega)))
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

/-- **What the next table's entry takes after the pooled `SET` publication's frees** (`TabIn .set`), from `SFreed` (`RsRt`, the
`SET` table's bytes the fix-up's and not `σF`'s, the frame's words `POOL`'s test's). -/
theorem set_tabIn (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {o : MachineData}
    (w : SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o) {s : MachineState} {σ2 : RtState}
    {l2 : Nat → BitVec 64 × Nat} (dd : SDispatched K0 rt Sd C hv l σ cp dp o s σ2 l2)
    {s' stE stD : MachineState} {σ1 σF : RtState} {d1 : DataMem} (hR : XRelW C.p C.F s.data.dmem s'.data)
    (fr : SFreed K0 rt S C m σT d0 hv st hc cp dp s'.data.dmem σ2 stE σ1 d1 σF stD)
    (hwF : PoolWayNew rt C m σF l2 stD.data.dmem) : TabIn .set rt S C m σF stD.data.dmem := by
  have hT : 2 ≤ C.T := w.pool.2.2.1
  obtain ⟨hE, -, r, hKv, hst, hway, hrsp, -, -, -⟩ := id w
  have hP := h.toAppendCallPre
  have rT := r.toT hP hE
  have la : LiveApart σ st.data.dmem := rT.job.la
  have keepP := fun {q} ↦ set_keepOut (q := q) h w dd hR fr
  have keep := fun {q} (hf : C.Fixed m.dmem q ∨ InRegions (C.sfBlks ++ C.Bp) q ∨ upper C.F q) ↦
    have o := keep_offPool h hT hf
    keepP o.1 o.2.1 o.2.2
  obtain ⟨-, -, -, -, -, -, -, -, hwtls, hwsf, -, hwpp, -, -, hw0, hlast, hwP⟩ := id hE
  have hlo : LinesOff C l .set := (hw0 hT).2
  obtain ⟨-, hdst, htask, -, -, -, -, -, hrF, htab, hfw⟩ := id fr
  obtain ⟨-, -, hlines2, hlive2, -, hnew2, -⟩ := dd.drain.step
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := fr.fix
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hK : ∀ q, setKr C m q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr .set q := fun q hq ↦
    ⟨hq.2, by obtain ⟨⟨t, ht', -, hnh⟩, -⟩ := hq; exact hnh .set ht'⟩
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
  have outMd : ∀ q, OutB .set C hc cp q → (sview K0 C Sd o).dmem.get? q = st.data.dmem.get? q ∧ s'.data.dmem.get? q =
      (doneTo .srow (tLayout .set C hv dp cp) 0 (tLayout .set C hv dp cp).n 0 (sview K0 C Sd o).dmem).get? q := fun q hq ↦ by
    obtain ⟨lo, ln⟩ := rT.outPool h hT hE hq
    obtain ⟨hm, ho, hlo', -⟩ := rT.outOff hP hE hq
    obtain ⟨npm, nlm⟩ := loose_pool h hT lo
    have np : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hq ↦ npm ⟨hT, .inl hq⟩
    refine ⟨hst q np (fun hr ↦ hlo' (low_of_frame hF (inRange_le hr (by omega)))) fun hg ↦ hlo' (slot_range_low hF (by omega) hg),
      set_poolKeep w dd hR (fun hs ↦ hlo' (drain_low hP hrsp (scratchRet_of_scratch hs))) np
        (notLateFree h hT hway.since.threads.2 npm nlm) ?_⟩
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact ln i hi h1
  refine
    { rs := hrF
      kr := fun q hq ↦ ?_
      later := fun b hb ↦ ?_
      saved := rT.outAt h hE (lF := l2) (dd.drain.step.2.2.2.2.2.2.trans (frees_threads hdst htask)) (fun q hp hlo' hm ho nT nd nt ↦ keepP (hp hT).1.1 (hp hT).1.2 hlo' hm ho (hp hT).2 nT nd nt)
        (fun q ↦ notLiveF) (fun b hb hne hk ↦ frees_live hdst htask (hlive2 b hb fun i hi e ↦
          have hpos := (la.2.2 _ hb).2.2.2.2.1
          hne hT i hi (linePos (q := b.1) (by rw [← e]; unfold InRange; simp; exact hpos)) e.symm) (la.2.2 _ hb).2.2.2.2.1 hk)
        (fun _ b hb hne i hi _ ↦ newLines_ne la hKv hlines2 (fun j hj hp ↦ (hway.tls j hj).2.1 hp) hb hne i hi)
        (fun _ ↦ hwF.tls) (rT.tabOut hP hE (fun q hq ↦ (outMd q hq).1) (fun q hq ↦ (outMd q hq).2) fr.fix.mem
          fun q hq ↦ (htab q (.inr hq)).1) fun q hq ↦ (htab q (.inr (.inl hq))).2
      it0 := hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1
      itOwn := (htab C.it (.inl hii)).2
      itLive := ?_
      wTls := hfw _ _ (by omega) (by omega) (rT.frameW hP (by omega) hwtls)
      wSf := hfw _ _ (by omega) (by omega) (rT.frameW hP (by omega) hwsf)
      wPp := hfw _ _ (by omega) (by omega) (rT.frameW hP (by omega) (hwpp (by decide)))
      wLast := hfw _ _ (by omega) (by omega) (rT.frameW hP (.inr (.inr (.inr ⟨by decide, by omega, by omega⟩))) hlast)
      wP := hfw _ _ (by omega) (by omega) (rT.frameW hP (by omega) hwP) }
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_keepOut
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_tabIn
