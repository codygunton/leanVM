module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPoolEnd

/-!
# The pooled dispatch's frees, to the next table's entry (x86-64)

`XHead.poolDrop` for the table: from the dispatch's end (`D.lEnd`) after the release (`XRelW`), through the fix-up
(`drow_poolEnd`, to `XJEndG`) and the frees (`xd_44G`, `xd_103G` on the table's code, `free`'s contract `FreeSpec`) to the
next table's entry. The runtime's state for the frees is the one `DrainEnd` returns (`σ2`, its `RtStep`), not the job's `σ`.

- `chunk_dsrc`: a byte of a chunk is `DSrc` (an old chunk of the `RowSet`, the old buffer's, or `Fresh` at the resize).
- `RsRt` at the fix-up's end for `σ2`: `RtAt` from `RtStep` at the dispatch's end, through the release's writes (the `Pool`'s
  words from `p + 536`, not `RtMem` at the view: `PoolWay.since`) and the fix-up's (`IN_TASK`, the table's length, the chunks'
  entries: the table's bytes, `TTab D.t`, not `RtMem` at the view). The frame and the header: mapped (`DrainEnd.saved`), not
  `σ2`'s, in no block live at `σ2`.
- `dst` and the tasks' block are live at `σ2` (`RtStep`: live at `σ`, and no worker's line: their bytes are `DSrc`, `src_off`).
- The frame's words that the tests read (`F + 104`, `F + 112`, `F + 56`, `F + 64`) are `POOL`'s test's (`drow_poolEnd`).
- A table's bytes (`TTab D.t`) at the next table's entry are the fix-up end's.

The trust boundary: everything after the dispatch rests on the pool's contract's `DrainEnd` (`run`, `step`, `saved`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **A byte of a chunk is `DSrc`**: an old chunk of the `RowSet` (`sfBlk D.t`), in the old buffer, or `Fresh` at the resize
(`TRaw.loose`'s case). -/
theorem chunk_dsrc (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    {c : Nat} (hcN : c < chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) {q : BitVec 64}
    (hin : InRange (cp c) D.t.cb q) : DSrc D.t C m0 σL q := by
  by_cases hc0 : c < C.c0 D.t
  · rw [hA.old c hc0] at hin
    exact .inr (.inr ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc0, rfl⟩)),
      hin⟩)
  · by_cases hL : InLive σT q
    · exact src_of_fresh hE.jobLoop (.inr (.inr (hA.new c (by show C.c0 D.t ≤ c; omega) hcN q hin hL)))
    · exact src_of_fresh hE.jobLoop (hA.growR _ (hA.chunks c hcN) (fun hb ↦ hL ⟨_, hb, hin⟩) q hin)

/-- **A byte of the `Pool` is not `RtMem` at the view** for the job's runtime `σ` and the loop's lines `l`: mapped at
`POOL`'s test (`DPool.pool`), and neither `σ`'s nor in a line of `l` (those are `Loose` at the entry, `PoolWay.since`; the
`Pool`'s bytes are not). -/
theorem drow_poolRt (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {md : MachineData}
    (hKv : Kept st.data.dmem md.dmem) (hway : PoolWay rt C m σ l md.dmem) {q : BitVec 64}
    (hq : InRange C.p ProverAsm.Runtime.poolBytes q) : ¬ RtMem σ C.T l md.dmem q := by
  have E := h.entry hT .xor
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hq⟩)
  have h' := E.shared.2.2.2.1 q hpb
  have notLoose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact h'.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  have e := DPool.pool h hT hE hs q hq
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact notLoose (hway.since.own q h1)
  · exact isSome_not_isNone (hKv q (by rw [e.1]; exact e.2.1)) h1
  · exact notLoose (hway.since.lines i hi q h1)

/-- **The pooled dispatch's frees** (x86-64): from the dispatch's end (`D.lEnd`) after the release, with `DrainEnd` from the
view `md` to `dout` returning the runtime `σ2`, the fix-up and `free`'s contract take the code to the next table's entry:
`dst` freed from `σ2` to `σ1` (or its capacity `0`), the tasks freed from `σ1` to `σF` (or their capacity `0`), RSP `F`, RBX
the `RowSet`, R14 the parts' array, what the runtime's state keeps at `σF` (`RsRt`), the table's bytes as at the fix-up's end
and not `σF`'s, the frame's words from `F + 8` (but the guard's) as at `POOL`'s test. -/
theorem drow_poolDrop (hX : P.Ok) (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (hfree : FreeSpec rt S)
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st)
    (r : JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data)
    {md : MachineData} (hKv : Kept st.data.dmem md.dmem)
    (hst : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
      md.dmem.get? q = st.data.dmem.get? q)
    (hway : PoolWay rt C m σ l md.dmem) (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p)
    {job : Job} (hjob : job.tasks = (tLayout D.t C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff .drow cp (tLayout D.t C hv dp cp).bytes (tLayout D.t C hv dp cp).pos
      (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l md
      { md with dmem := dout } σ2 l2)
    {s : MachineState} (hR : XRelW C.p C.F dout s.data) (hpc : s.pc = Kraken.label! D.lEnd) :
    Eventually (step1 Host.exe) (fun stD ↦ ∃ (stE : MachineState) (σ1 : RtState) (d1 : DataMem) (σF : RtState),
      XJEndG (K0 + D.oE) C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
        (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
        (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s.data.dmem (C.Q D.t).pp stE ∧
      ((chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
        (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
          XFree rt S C.F σ2 stE.data.dmem σ1 d1 (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)))) ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      stD.pc = Host.addrOf (K0 + D.oN) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧ reg stD.data .rbx = C.sf ∧
      reg stD.data .r14 = (C.Q D.t).pp ∧
      RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σF stD.data.dmem ∧
      (∀ q, TTab D.t C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q ∧ ¬ σF.own q) ∧
      ∀ o v : Nat, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v →
        WordAt stD.data.dmem (slot C.F o) 8 v) s := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hpre := h.pool hT
  obtain ⟨J, -, -, -, c, -⟩ := r.jobSt hX.tab.kind hP hE
  have rT := r.toT hX.tab.kind hP hE
  have a := r.a
  have la : LiveApart σ st.data.dmem := J.la
  have rtM : RtAt rt σ st.data.dmem := rT.rtAt hP hE
  have hlo : LinesOff C l D.t := (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, hcapT, -, -, -⟩ := id hE
  obtain ⟨-, frameV, hrun⟩ := drow_poolEnd hX hcode h hT hE r hKv hst hway hrsp hrdi hjob hD hR hpc
  obtain ⟨hrt2, -, -, hlive2, hown2, hnew2, -⟩ := hD.step
  have hkept := hD.saved.2
  set N := chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) with hN
  have hcap : N ≤ hc.cap.toNat := a.capC
  -- A line of `l`: a block live at `σ`.
  have lineLive : ∀ {i : Nat} {q : BitVec 64}, i < C.T → InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → InLive σ q :=
    fun {i q} hi hq ↦ by
      have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        simp only [lineBlock, lineBytes, InRange, h0] at hq
        omega
      exact ⟨_, (hway.tls i hi).2.1 hp, hq⟩
  -- A live `DSrc` byte is in no line.
  have srcLine : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → ∀ {q}, InRange b.1 b.2 q → DSrc D.t C m0 σL q →
      ∀ i < C.T, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q := fun {_} hb {_} hin hm i hi hq ↦
    (src_off h hT hE.jobLoop hlo hway.rt hb hin hm).2.2 i hi (.inr hq)
  -- `RtMem` of `σ` at the view: not of what is mapped at `POOL`'s test, not `σ`'s and in no line.
  have offRt : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q →
      (∀ i < C.T, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) → ¬ RtMem σ C.T l md.dmem q := by
    rintro q hm ho hl' (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact hl' i hi h1
  -- A byte of a live block at `σ`: not `σ`'s, apart from the GOT slots, off `low`.
  have liveW : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → ∀ {q}, InRange b.1 b.2 q →
      ¬ σ.own q ∧ GotApart q 1 ∧ ¬ low C.F S q := fun {b} hb {q} hq ↦
    ⟨InLive.not_own la ⟨b, hb, hq⟩, GotApart.mono (rtM.2.2.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq,
      fun hlow ↦ (J.lowOk q hlow).2 ⟨b, hb, hq⟩⟩
  have hbufM : 0 < hc.cap.toNat → (hc.ptr, 24 * hc.cap.toNat) ∈ σ.live := fun h0 ↦ by
    have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at h0; simp at h0
    exact (a.live _ (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1
  have oldBlk : ∀ {b}, b ∈ (C.hc0 D.t).block 24 → b ∈ C.σ.live := fun hb ↦
    hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  -- The tasks' block and `dst`.
  have tasksB : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live ∧ InLive σT q ∧
      ¬ InRegions ((C.hc0 D.t).block 24) q := fun {q} hq ↦ by
    have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    refine ⟨(J.tlive _ hmem).1, ⟨_, (hl.live _ hmem).1, hq⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    obtain ⟨e, ho⟩ := g.buf q ⟨b, hb, hin⟩
    have hk0 := hP.live_ok (oldBlk hb) hin
    exact (hl.freshT q ⟨_, hmem, hq⟩).elim ho (isSome_not_isNone (by rw [e]; exact hk0.2.2))
  have tasksSrc : ∀ {q}, InRange hv.ptr (32 * hv.cap.toNat) q → DSrc D.t C m0 σL q := fun {q} hq ↦ by
    have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
    have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
      simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
    exact (hl.freshT q ⟨_, hmem, hq⟩).elim .inl fun h1 ↦ .inr (.inl h1)
  have tneD : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * N) := fun h0 e ↦ by
    have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
    obtain ⟨-, hT1, hT2⟩ := tasksB h0'
    have hd : InRange dp (8 * N) hv.ptr := by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      rw [← e1, ← e2]
      exact h0'
    exact (r.dst.off _ hd).2 ⟨hT1, hT2⟩
  have dstL : ∀ {q}, InRange dp (8 * N) q → InLive σ q := fun {q} hq ↦
    ⟨_, r.dst.live (show 0 < N by unfold InRange at hq; omega), hq⟩
  -- A table's bytes at `POOL`'s test: mapped, not `σ`'s, in no line, off `low`, apart from the GOT slots, none of
  -- `dst`'s or the tasks'.
  have tabOff : ∀ q, TTab D.t C hc cp q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      (∀ i < C.T, ¬ InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q) ∧ ¬ low C.F S q ∧ GotApart q 1 ∧
      ¬ InRange dp (8 * N) q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
    intro q hq
    rcases hq with hq | hq | ⟨c', hcN, hq⟩ | hq
    · obtain ⟨f1, f2, f3, f4⟩ := rT.fixedOff hP hE (.inr hq)
      obtain rfl := eq_of_inRange_one hq
      have hm1 := c.itM 0 (by decide)
      rw [add_ofNat_zero] at hm1
      exact ⟨hm1, f1, fun i hi hin ↦ f2 (lineLive hi hin), f4, f3, fun hd ↦ f2 (dstL hd),
        fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · obtain ⟨f1, f2, f3, f4⟩ := rT.fixedOff hP hE (.inl hq)
      have hq' : InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 q := hq
      exact ⟨BarFix.mapped c.hdrM hq', f1, fun i hi hin ↦ f2 (lineLive hi hin), f4, f3, fun hd ↦ f2 (dstL hd),
        fun ht' ↦ f2 ⟨_, (tasksB ht').1, ht'⟩⟩
    · have hlv : (cp c', D.t.cb) ∈ σ.live := a.chunks c' hcN
      obtain ⟨w1, w2, w3⟩ := liveW hlv hq
      refine ⟨InLive.mapped la ⟨_, hlv, hq⟩, w1, srcLine hlv hq (chunk_dsrc hE a hcN hq), w3, w2,
        fun hd ↦ r.dst.noChunk q hd c' hcN hq, fun ht' ↦ ?_⟩
      have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht'; unfold InRange at ht'; simp at ht'
      exact (J.rowOff c' hcN q hq).1 ⟨(hv.ptr, 32 * hv.cap.toNat),
        by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton], ht'⟩
    · have hb := hbufM (by unfold InRange at hq; omega)
      have hc0 : hc.cap ≠ 0 := fun e ↦ by rw [e] at hq; unfold InRange at hq; simp at hq
      have hmem : (hc.ptr, 24 * hc.cap.toNat) ∈ hc.block 24 := by
        simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
      obtain ⟨w1, w2, w3⟩ := liveW hb hq
      refine ⟨InLive.mapped la ⟨_, hb, hq⟩, w1, srcLine hb hq (buf_dsrc hE a hq), w3, w2,
        fun hd ↦ (r.dst.off q hd).1 ⟨_, hmem, hq⟩, fun ht' ↦ ?_⟩
      obtain ⟨-, hT1, hT2⟩ := tasksB ht'
      exact (a.fixed q hT1 hT2).2.1 ⟨_, hmem, hq⟩
  have tabRt : ∀ q, TTab D.t C hc cp q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦
    have t := tabOff q hq
    offRt q t.1 t.2.1 t.2.2.1
  -- The release's writes: the `Pool`'s bytes, not `RtMem` at the view.
  have relW : ∀ q, (InRange (C.p + BitVec.ofNat 64 536) 4 q ∨ InRange (C.p + BitVec.ofNat 64 544) 4 q ∨
      InRange (C.p + BitVec.ofNat 64 552) 8 q) → InRange C.p ProverAsm.Runtime.poolBytes q := by
    intro q hq
    rcases hq with hq | hq | hq <;> exact BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  have poolRt : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦
    drow_poolRt h hT hE hs hKv hway hq
  -- What is not `RtMem` at the view: not `σ2`'s, in no block new at `σ2`, and mapped through the release.
  have notOwn2 : ∀ q, ¬ RtMem σ C.T l md.dmem q → ¬ σ2.own q := fun q hq ho ↦ hq (hown2 q ho)
  have notLive2 : ∀ q, ¬ RtMem σ C.T l md.dmem q → ¬ InLive σ q → ¬ InLive σ2 q := by
    rintro q hq hl' ⟨b, hb, hin⟩
    by_cases hb0 : b ∈ σ.live
    · exact hl' ⟨b, hb0, hin⟩
    · exact hq (hnew2 b hb hb0 q hin)
  have map203 : ∀ q, ¬ RtMem σ C.T l md.dmem q → (st.data.dmem.get? q).isSome → (s.data.dmem.get? q).isSome :=
    fun q hq hm ↦ hR.kept q (hkept q hq (hKv q hm))
  have entTab : ∀ {c' : Nat} {q : BitVec 64}, c' < N → InRange (centry hc.ptr c' + 16#64) 8 q → TTab D.t C hc cp q := by
    intro c' q hc' hq
    have hnw := c.entNw
    refine .inr (.inr (.inr ?_))
    unfold InRange centry at *
    bv_omega
  have lenTab : ∀ {q : BitVec 64}, InRange (C.sf + BitVec.ofNat 64 D.t.H + BitVec.ofNat 64 24) 8 q → TTab D.t C hc cp q :=
    fun hq ↦ .inr (.inl (show InRange (C.sf + BitVec.ofNat 64 D.t.H) 32 _ from inRange_of_add hq (by omega) (by omega)))
  -- The fix-up's end.
  refine hrun.bind fun stE hx ↦ ?_
  have hx' := hx
  obtain ⟨⟨hpcE, hrspE, hdfE, hrbxE, hkE, hsE, -, -, -⟩, hr14E⟩ := hx'
  have fixW : ∀ q, (InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 D.t.H + BitVec.ofNat 64 24) 8 q ∨
      ∃ c', C.start D.t / 16384 ≤ c' ∧ c' < N ∧ InRange (centry hc.ptr c' + 16#64) 8 q) → TTab D.t C hc cp q := by
    rintro q (hq | hq | ⟨c', -, hc', hq⟩)
    · exact .inl hq
    · exact lenTab hq
    · exact entTab hc' hq
  have mapE : ∀ q, ¬ RtMem σ C.T l md.dmem q → (st.data.dmem.get? q).isSome → (stE.data.dmem.get? q).isSome :=
    fun q hq hm ↦ hkE q (map203 q hq hm)
  -- `RsRt` at the fix-up's end, for `σ2`.
  have ht := (append_call_pre hP).rtab D.t
  have hyy := (append_call_pre hP).thyp D.t
  have hry : RHyp S C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have lowRt : ∀ q, low C.F S q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦
    offRt q (J.lowOk q hq).1 (a.rs.lowOk q hq).2.1 fun i hi hin ↦ (J.lowOk q hq).2 (lineLive hi hin)
  have hdrRt : ∀ q, hdr (tblCtx C D.t σT d0).hb q → ¬ RtMem σ C.T l md.dmem q := fun q hq ↦
    offRt q (r.kept q (a.rs.hdrOk q hq).1) (a.rs.hdrOk q hq).2.1 fun i hi hin ↦ (a.rs.hdrOk q hq).2.2 (lineLive hi hin)
  have rt203 : RtAt rt σ2 s.data.dmem := RtAt.of_same hrt2 hR.kept hR.same
    (fun q hq ↦ notOwn2 q (poolRt q (relW q hq)))
    fun l' hl' i hi hq ↦ hpre.got l' hl' i hi ⟨hT, .inl (relW _ hq)⟩
  have rtE : RtAt rt σ2 stE.data.dmem := RtAt.of_same rt203 hkE hsE
    (fun q hq ↦ notOwn2 q (tabRt q (fixW q hq)))
    fun l' hl' i hi hq ↦ (tabOff _ (fixW _ hq)).2.2.2.2.1 l' hl' i hi (by simp [InRange])
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σ2 stE.data.dmem :=
    ⟨rtE, fun q hq ↦ ⟨mapE q (lowRt q hq) (J.lowOk q hq).1, notOwn2 q (lowRt q hq),
        notLive2 q (lowRt q hq) (J.lowOk q hq).2⟩,
      fun q hq ↦ ⟨mapE q (hdrRt q hq) (r.kept q (a.rs.hdrOk q hq).1), notOwn2 q (hdrRt q hq),
        notLive2 q (hdrRt q hq) (a.rs.hdrOk q hq).2.2⟩,
      fun _ h ↦ h.elim⟩
  -- The frame's words but the guard's: `POOL`'s test's.
  have fwE : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v →
      WordAt stE.data.dmem (slot C.F o) 8 v := fun {o v} h8 h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    have hlow : low C.F S (slot C.F o + BitVec.ofNat 64 i) :=
      slot_range_low hF (o := o) (n := 8) (by omega) (inRange_off0 hi (by decide))
    refine (hsE _ fun hq ↦ (tabOff _ (fixW _ hq)).2.2.2.1 hlow).trans (frameV h8 h1 h2 i hi)
  have hEn : C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0 < 2 ^ 62 := hP.rowsLt D.t
  have hc64 : N < 2 ^ 64 := by rw [hN]; unfold chunksOf; omega
  have hcw : WordAt stE.data.dmem (slot C.F 104) 8 N := fwE (by omega) (by omega) (by omega) r.words.dcap
  have hpw : WordAt stE.data.dmem (slot C.F 112) 8 dp.toNat := fwE (by omega) (by omega) (by omega) r.words.dptr
  have htc : WordAt stE.data.dmem (slot C.F 56) 8 hv.cap.toNat :=
    fwE (by omega) (by omega) (by omega) (rT.frameW hP (by omega) hcapT)
  have htp : WordAt stE.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fwE (by omega) (by omega) (by omega) J.ptr
  -- `dst` and the tasks' block, live at `σ2`: live at `σ`, no worker's line (their bytes `DSrc`).
  have notLine : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → 0 < b.2 → (∀ q, InRange b.1 b.2 q → DSrc D.t C m0 σL q) →
      ∀ i < C.T, b ≠ lineBlock (l i) := by
    intro b hb hb0 hf i hi e
    have hin : InRange b.1 b.2 b.1 := by unfold InRange; simp; omega
    have hin' : InRange (lineBlock (l i)).1 (lineBlock (l i)).2 b.1 := e ▸ hin
    exact srcLine hb hin (hf b.1 hin) i hi hin'
  have hl1 : N ≠ 0 → (dp, 8 * N) ∈ σ2.live := fun h0 ↦
    hlive2 _ (r.dst.live (Nat.pos_of_ne_zero h0)) (notLine (r.dst.live (Nat.pos_of_ne_zero h0))
      (by show 0 < 8 * N; omega) fun q hq ↦ src_of_fresh hE.jobLoop (r.dst.fresh q hq))
  have hp := hX.tab.pD hcode
  have e44 : K0 + D.oE + xFC.iEnd = K0 + D.oD + 2 := by
    have : D.oE + xFC.iEnd = D.oD + 2 := hX.tab.kDrop
    omega
  have hpc' : stE.pc = Host.addrOf (K0 + D.oD + 2) := by rw [hpcE, e44]
  have stkLow : ∀ {q}, ¬ low C.F S q → ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q :=
    fun hl' hs' ↦ hl' (inRange_le hs' (by omega))
  refine (xd_44G hX.tab.drop hp hfree hry hrE hpc' hrspE hdfE hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σ1 st1.data.dmem ∧
      ((N = 0 ∧ σ1 = σ2 ∧ st1.data.dmem = stE.data.dmem) ∨
        (N ≠ 0 ∧ XFree rt S C.F σ2 stE.data.dmem σ1 st1.data.dmem (dp, 8 * N))) := by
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
    have h0' : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
    have h1 := (tasksB h0').1
    have h2 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ2.live :=
      hlive2 _ h1 (notLine h1 (by show 0 < 32 * hv.cap.toNat; omega) fun q hq ↦ tasksSrc hq)
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x1⟩
    · exact h2
    · rw [x1.live]; exact (List.mem_erase_of_ne (tneD h0)).mpr h2
  -- The table's bytes after `dst`'s free.
  have tab1 : ∀ q, TTab D.t C hc cp q → st1.data.dmem.get? q = stE.data.dmem.get? q ∧ (st1.data.dmem.get? q).isSome ∧
      ¬ σ1.own q ∧ ¬ low C.F S q ∧ ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun q hq ↦ by
    obtain ⟨hm0, -, -, h3, -, h4, h5⟩ := tabOff q hq
    have h1 : (stE.data.dmem.get? q).isSome := mapE q (tabRt q hq) hm0
    have h2 : ¬ σ2.own q := notOwn2 q (tabRt q hq)
    rcases hdst with ⟨-, rfl, hd⟩ | ⟨-, x1⟩
    · rw [hd]; exact ⟨rfl, h1, h2, h3, h5⟩
    · obtain ⟨e1, e2, e3⟩ := x1.keepAt h1 h2 (stkLow h3) h4
      exact ⟨e1, e2, e3, h3, h5⟩
  refine (xd_103G hX.tab.drop hp hfree hry hr1 hpc1 hrsp1 hdf1 (hv.cap.isLt) htc1 htp1 hl2).mono fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  have e13 : K0 + D.oD + 13 = K0 + D.oN := by
    have := hX.tab.kNext
    omega
  obtain ⟨σF, hrF, htask, tab2⟩ : ∃ σF, RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
      ∀ q, TTab D.t C hc cp q → st2.data.dmem.get? q = st1.data.dmem.get? q ∧ ¬ σF.own q := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x2, hrF⟩
    · exact ⟨σ1, hd ▸ hr1, .inl ⟨h0, rfl, hd⟩, fun q hq ↦ ⟨by rw [hd], (tab1 q hq).2.2.1⟩⟩
    · refine ⟨σF, hrF, .inr ⟨h0, x2⟩, fun q hq ↦ ?_⟩
      obtain ⟨-, h2, h3, h4, h5⟩ := tab1 q hq
      have k := x2.keepAt h2 h3 (stkLow h4) h5
      exact ⟨k.1, k.2.2⟩
  refine ⟨stE, σ1, st1.data.dmem, σF, hx, ?_, htask, ?_, hrsp2, hdf2, hrbx2.trans (hrbx1.trans hrbxE),
    hr142.trans (hr141.trans hr14E), hrF, fun q hq ↦ ⟨(tab2 q hq).1.trans (tab1 q hq).1, (tab2 q hq).2⟩,
    fun o v h8 ho ho' hw ↦ ?_⟩
  · rcases hdst with ⟨h0, e, hd⟩ | ⟨h0, x1⟩
    · exact .inl ⟨h0, e, hd⟩
    · exact .inr ⟨h0, x1⟩
  · rw [hpc2, e13]
  · have hwE := fwE h8 ho ho' hw
    have hw1 : WordAt st1.data.dmem (slot C.F o) 8 v := by
      rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x1⟩
      · rw [hd]; exact hwE
      · exact x1.frameWord hF hrE (hl1 h0) ho' hwE
    rcases htask with ⟨-, -, hd⟩ | ⟨h0, x2⟩
    · rw [hd]; exact hw1
    · exact x2.frameWord hF hr1 (hl2 h0) ho' hw1

end

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled dispatch from its opening `o` to its frees' end** (`xor_drop` for the table): `AtDOpen.release`
(the one dispatch and the release to the dispatch's end (`D.lEnd`), its `Woken`, `Waited` and `DrainEnd` to `σ2` and `l2`), then
`drow_poolDrop` (the fix-up, `dst`'s and the tasks' frees from `σ2`) to the next table's entry. -/
theorem AtDOpen.dropped (hX : P.Ok) {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT)
    (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtDOpen P K0 rt S C m o)
    (hrf : ResultFree C o.data.dmem) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l ∧ DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st ∧
      JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (P.view K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWay rt C m σ l (P.view K0 C Sd o.data).dmem ∧
      rspOf (P.view K0 C Sd o.data) = C.F - 8#64 ∧ reg (P.view K0 C Sd o.data) .rdi = C.p ∧
      Eventually (step1 Host.exe) (fun stD ↦ ∃ (s s' : MachineState) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat),
        s'.pc = Kraken.label! D.lEnd ∧ DOut P K0 C.p C.F s ∧ XRelW C.p C.F s.data.dmem s'.data ∧
        ProverAsm.Runtime.Woken C.T C.wp σ.thr (P.view K0 C Sd o.data).dmem s.data.dmem ∧
        (∃ j, Waited C.p j s.data.dmem) ∧
        DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt D.t) (tLayout D.t C hv dp cp).n) 0
          (appendEff .drow cp (C.bytes D.t) (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len
            (tLayout D.t C hv dp cp).n)
          (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (P.view K0 C Sd o.data)
          { P.view K0 C Sd o.data with dmem := s.data.dmem } σ2 l2 ∧
        ∃ (stE : MachineState) (σ1 : RtState) (d1 : DataMem) (σF : RtState),
          XJEndG (K0 + D.oE) C.F C.sf (C.sf + BitVec.ofNat 64 D.t.H) hc.ptr C.it
            (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) (C.start D.t)
            (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)) s'.data.dmem (C.Q D.t).pp stE ∧
          ((chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) = 0 ∧ σ1 = σ2 ∧ d1 = stE.data.dmem) ∨
            (chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0) ≠ 0 ∧
              XFree rt S C.F σ2 stE.data.dmem σ1 d1
                (dp, 8 * chunksOf (C.start D.t + (C.Q D.t).rowsBefore (C.Q D.t).P 0)))) ∧
          ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ stD.data.dmem = d1) ∨
            (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF stD.data.dmem (hv.ptr, 32 * hv.cap.toNat))) ∧
          stD.pc = Host.addrOf (K0 + D.oN) ∧ reg stD.data .rsp = C.F ∧ stD.data.df = false ∧
          reg stD.data .rbx = C.sf ∧ reg stD.data .r14 = (C.Q D.t).pp ∧
          RsRt rt S m C.F (fun _ ↦ False) (tblCtx C D.t σT d0).hb σF stD.data.dmem ∧
          (∀ q, TTab D.t C hc cp q → stD.data.dmem.get? q = stE.data.dmem.get? q ∧ ¬ σF.own q) ∧
          ∀ o v : Nat, 8 ≤ o → o + 8 ≤ 24 ∨ 32 ≤ o → o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v →
            WordAt stD.data.dmem (slot C.F o) 8 v) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev⟩ :=
    AtDOpen.release hX (Sw := Sw) hd h hcode hpT h56 hbud ho hrf
  have hT : 2 ≤ C.T := hs.2.2.1
  refine ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev.bind fun s' hs' ↦ ?_⟩
  obtain ⟨hpc, s, hout, hR, hwk, hWt, σ2, l2, hD⟩ := hs'
  exact (drow_poolDrop hX hcode h hT hfree hE hs r hKv hst hW hrsp hrdi (job := appendJob .drow (slot C.F 96) (Tbl.vt D.t)
    (tLayout D.t C hv dp cp).n) rfl hD hR hpc).mono fun stD hx ↦ ⟨s, s', σ2, l2, hpc, hout, hR, hwk, hWt, hD, hx⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.chunk_dsrc
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_poolRt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_poolDrop
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.dropped
