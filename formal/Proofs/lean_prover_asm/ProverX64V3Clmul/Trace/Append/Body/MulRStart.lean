module

public import ProverX64V3Clmul.Trace.Append.Body.MulJob
public import ProverX64V3Clmul.Trace.Append.Body.MulEntry

/-!
# The `MUL` table's resize's start, from its tasks' end (x86-64)

`mul_rstart`: at the end of the `MUL` table's tasks' loop (`TEnd .mul`, `.LBB507_114`, the loop run from the machine `m0` at
`.LBB507_105` and the runtime `σL` there), for a call with `AppendCallPre` at the entry `m`, the resize's start (`RStart` at
`K0 + b141Offset`) holds for `mulCtx C σT dT` (the loop's end's runtime and memory), with `RHyp`, `RFacts mulTab` and `RInit`
against the entry `m`, the bytes `K` that the resize keeps; and the loop's end itself (`TEnd`'s `LoopRt`, `TFrame`, `DoneAt`,
for the runtime `σT` and the tasks' `Vec` `hv` there). `RFacts.wtls`: `X.tls = C.it`, the word at `F + 8` that the loop's
frame carries (`TFrame`'s `tls`, `IN_TASK`'s address, as `MulStart` states it at `m0`).

`MulGap` (`MulEntry`) is what the resize needs at `.LBB507_105` beyond the loop's facts: the `MUL` table's header not the
runtime's at `σL` and in no live block there; its old chunks' buffer as at the entry and not the runtime's at `σL`; the buffer and
the table's `c0` chunks live at `σL`; the bytes `K` as at the entry, mapped there, not the runtime's and in no live block at `σL`,
off `low` and the header. `MulStart` and `MulEnd` carry it, for `K = mulKr C m` (`append_mulStart`, `mulGap_of`).

`mul_end_job`: from `MulEnd`, `mul_to_job` runs to the job (`MJob`, R12 `C.it`) or a stop. `mul_start_job`: from `MulStart`,
the tasks' loop (`append_mulTasks`) and then `mul_end_job`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The `MUL` table's resize's context**, for the caller's values `C`: the runtime `σ0` and the memory `d0` at its start,
the tasks' end; the word at `F + 8` `IN_TASK`'s address `C.it`. -/
def mulCtx [Kraken.Labels] (C : CallG) (σ0 : RtState) (d0 : DataMem) : RCtx where
  F := C.F
  sf := C.sf
  hb := C.sf + BitVec.ofNat 64 Tbl.mul.H
  cb := Tbl.mul.cb
  tls := C.it
  E := C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0
  c0 := C.c0 .mul
  cp0 := C.cp0 .mul
  σ0 := σ0
  d0 := d0
  hc0 := C.hc0 .mul

end

public section

variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `MUL` table's resize's start and hypotheses, at its tasks' end.** -/
theorem mul_rstart (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData} {σL : RtState}
    {K : BitVec 64 → Prop} {st : MachineState}
    (hT : TEnd .mul (K0 + b129Offset) rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] (C.Q .mul) (C.start .mul) C.it
      C.sf st)
    (hhdr : ∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) (g : MulGap S C m m0 σL K) :
    ∃ σT hv, RStart (K0 + b141Offset) (mulCtx C σT st.data.dmem) st ∧
      RHyp S C.F K (mulCtx C σT st.data.dmem).hb ∧ RFacts mulTab (mulCtx C σT st.data.dmem) ∧
      RInit rt S m K (mulCtx C σT st.data.dmem) st.data.dmem ∧
      LoopRt rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .mul (C.Q .mul) C.F C.it C.sf hv ((C.Q .mul).idx (C.Q .mul).P 0)
        (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .mul) (C.start .mul) (C.Q .mul).P 0 := by
  obtain ⟨hpc, σT, hv, hl, hfr, hdone⟩ := hT
  have hy := (append_call_pre h).thyp .mul
  have ht := (append_call_pre h).rtab .mul
  have hF : FrameFit S C.F := h.frameFit
  have hdrLow : ∀ q, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → ¬ low C.F S q := fun q hq ↦
    hy.keepLow q (hy.zKeep q (ht.zHdr q hq))
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → C.Hdr .mul q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  -- A byte off `low`, not the runtime's at `σL` and mapped at `m0` is as at `m0` at the loop's end.
  have eqT : ∀ {q}, ¬ low C.F S q → ¬ σL.own q → (m0.dmem.get? q).isSome → st.data.dmem.get? q = m0.dmem.get? q :=
    fun {q} hlo ho hm ↦ hl.same q fun hw ↦ hw.elim hlo fun hw ↦ hw.elim ho (isSome_not_isNone hm)
  -- And, in no live block at `σL`, it is not the runtime's and in no live block at the loop's end.
  have offT : ∀ {q}, ¬ σL.own q → ¬ InLive σL q → (m0.dmem.get? q).isSome → ¬ σT.own q ∧ ¬ InLive σT q :=
    fun {q} ho hlv hm ↦ ⟨fun ho' ↦ (hl.ownL q ho').elim ho (isSome_not_isNone hm), fun ⟨b, hb, hin⟩ ↦ by
      by_cases hb' : b ∈ σL.live
      · exact hlv ⟨b, hb', hin⟩
      · exact (hl.growL b hb hb' q hin).elim ho (isSome_not_isNone hm)⟩
  -- The header.
  have hdrM : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → (m0.dmem.get? q).isSome := fun {q} hq ↦ by
    rw [hhdr q (hdr32 hq)]
    exact (h.fixed q (.inl (.inl ⟨.mul, .inl (hdr32 hq)⟩))).1
  have hdrEq : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → st.data.dmem.get? q = m.dmem.get? q := fun {q} hq ↦
    (eqT (hdrLow q hq) (g.hdrOff q (hdr32 hq)).1 (hdrM hq)).trans (hhdr q (hdr32 hq))
  have hdrW : ∀ {o v : Nat}, o + 8 ≤ 24 →
      WordAt m.dmem (C.sf + BitVec.ofNat 64 Tbl.mul.H + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (C.sf + BitVec.ofNat 64 Tbl.mul.H + BitVec.ofNat 64 o) 8 v := fun {o _} ho hw ↦
    hw.of_agree fun i hi ↦ hdrEq (by rw [add_ofNat_add_ofNat]; exact inRange_off0 (by omega) (by decide))
  -- The old buffer.
  have bufEq : ∀ {q}, InRegions ((C.hc0 .mul).block 24) q → st.data.dmem.get? q = m.dmem.get? q := fun {q} hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hk := h.live_ok (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
    have e := (g.buf q ⟨b, hb, hin⟩).1
    exact (eqT (fun hlo ↦ hk.1 (h.low_scr hlo)) (g.buf q ⟨b, hb, hin⟩).2 (by rw [e]; exact hk.2.2)).trans e
  have hlm := hl.rt.2.1.2.2
  refine ⟨σT, hv, ⟨?_, hfr.rsp, hfr.df, rfl⟩, ⟨hF, hy.got, ht.gotHdr, ht.hdrNw, hdrLow, g.keepLow, g.keepHdr⟩,
    ⟨hfr.wend, hfr.wsf, hfr.wtls, Nat.le_trans ht.c0le (chunksOf_mono (Nat.le_add_right _ _)), rfl, rfl⟩,
    ⟨⟨hl.rt, fun q hq ↦ ⟨(hl.lowOk q hq).1, (hl.lowOk q hq).2.1, hl.lowLive q hq⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
      ⟨?_, ?_⟩, ?_, ht.c0cap, ht.cap63, fun b hb ↦ ⟨hl.liveL b (g.bufLive b hb), (hlm b (hl.liveL b (g.bufLive b hb))).1,
        (hlm b (hl.liveL b (g.bufLive b hb))).2.1⟩, fun c hc ↦ ?_, fun c hc ↦ hl.liveL _ (g.chunks c hc), ht.chunkNe,
      ht.chunkInj⟩, hl, hfr, hdone⟩
  · -- The tasks' end and the resize's start are one label.
    exact hpc.trans (((mulTSeg_placed hcode).label (j := Tbl.mul.iEnd) rfl).symm.trans
      ((mulTab_at hcode).seg.label (j := 0) rfl))
  · have hH := g.hdrOff q (hdr32 hq)
    have hm := hdrM hq
    exact ⟨by rw [eqT (hdrLow q hq) hH.1 hm]; exact hm, offT hH.1 hH.2 hm⟩
  · obtain ⟨e, hm, ho, hlv⟩ := g.keep q hq
    have hm0 : (m0.dmem.get? q).isSome := by rw [e]; exact hm
    exact ⟨(eqT (g.keepLow q hq) ho hm0).trans e, hm, offT ho hlv hm0⟩
  · have := hdrW (o := 0) (by omega) (by rw [add_ofNat_zero]; exact ht.vec.1)
    rwa [add_ofNat_zero] at this
  · exact hdrW (o := 8) (by omega) ht.vec.2
  · exact hdrW (o := 16) (by omega) ht.len
  · have hc' : c < C.c0 .mul := hc
    refine (ht.ptrs c hc').of_agree fun i hi ↦ bufEq ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by have := h.c0cap .mul; omega) (by omega) ht.cap63

/-- **From the `MUL` table's tasks' end to its job** (x86-64): from `MulEnd` (its `MulGap`), under `malloc`'s and
`do_reserve_and_handle`'s contracts, `mul_rstart` and `mul_to_job` reach the job (`MJob`, for the context `mulCtx` at the tasks'
end, R12 `C.it`) or a stop. -/
theorem mul_end_job (hcode : Placed code K0) (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : MulEnd K0 rt S C m st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ σT d0, MJob (K0 + b141Offset) rt S m (mulKr C m) (mulCtx C σT d0) st') ∨ AtStop st') st := by
  obtain ⟨m0, σL, -, hT, hhdr, g, -⟩ := hs
  obtain ⟨σT, -, hst, hy, hx, hi, -⟩ := mul_rstart hcode h hT hhdr g
  exact (mul_to_job hcode hmal hres hy hx hi hst).mono fun _ h' ↦ h'.imp_left fun hj ↦ ⟨σT, _, hj⟩

/-- **From the `MUL` table's tasks' loop's start to its job** (x86-64): the loop (`append_mulTasks`), the resize's start
(`mul_rstart`) and the resize and copy (`mul_to_job`), or a stop. -/
theorem mul_start_job (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : MulStart K0 rt S C m st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ σT d0, MJob (K0 + b141Offset) rt S m (mulKr C m) (mulCtx C σT d0) st') ∨ AtStop st') st :=
  Eventually.bind (append_mulTasks hcode hgrow h hs) fun _ h' ↦
    h'.elim (mul_end_job hcode hmal hres h.toAppendCallPre) fun hst ↦ .done _ (.inr hst)

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_rstart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_end_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_start_job
