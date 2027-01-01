module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.MulJob
public import ProverX64V3Clmul.Trace.Append.Body.MulEntry

/-!
# The `MUL` table's resize's start, from its tasks' end (x86-64)

`tab_rstart`: `mul_rstart` for a table `t` and its resize's code `T` (`tblCtx C t`), the loop's end and the resize's start
one label.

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

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **Table `t`'s resize's context**, for the caller's values `C`: the runtime `σ0` and the memory `d0` at its start, the
tasks' end; the word at `F + 8` `IN_TASK`'s address `C.it`. -/
def tblCtx [Kraken.Labels] (C : CallG) (t : Tbl) (σ0 : RtState) (d0 : DataMem) : RCtx where
  F := C.F
  sf := C.sf
  hb := C.sf + BitVec.ofNat 64 t.H
  cb := t.cb
  tls := C.it
  E := C.start t + (C.Q t).rowsBefore (C.Q t).P 0
  c0 := C.c0 t
  cp0 := C.cp0 t
  σ0 := σ0
  d0 := d0
  hc0 := C.hc0 t

/-- **The `MUL` table's resize's context** (`tblCtx` for the `MUL` table). -/
abbrev mulCtx [Kraken.Labels] (C : CallG) (σ0 : RtState) (d0 : DataMem) : RCtx := tblCtx C .mul σ0 d0

end

public section

variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **Table `t`'s resize's start and hypotheses, at its tasks' end**: its loop's end at `kL + t.iEnd`, the resize's first
directive at `k` (one label), the resize's code `T` for the table's `RowSet` words and chunk bytes. -/
theorem tab_rstart {t : Tbl} {T : Tab} (hH : t.H = T.H) (hcb : t.cb = T.cb) {kL k : Nat}
    (hlab : Host.addrOf (kL + t.iEnd) = Host.addrOf (k + 0)) (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {K : BitVec 64 → Prop} {st : MachineState}
    (hT : TEnd t kL rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it
      C.sf st)
    (hhdr : ∀ q, C.Hdr t q → m0.dmem.get? q = m.dmem.get? q) (g : TabGap t S C m m0 σL K) :
    ∃ σT hv, RStart k (tblCtx C t σT st.data.dmem) st ∧
      RHyp S C.F K (tblCtx C t σT st.data.dmem).hb ∧ RFacts T (tblCtx C t σT st.data.dmem) ∧
      RInit rt S m K (tblCtx C t σT st.data.dmem) st.data.dmem ∧
      LoopRt rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame t (C.Q t) C.F C.it C.sf hv ((C.Q t).idx (C.Q t).P 0)
        (C.start t + (C.Q t).rowsBefore (C.Q t).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q t) (C.start t) (C.Q t).P 0 := by
  obtain ⟨hpc, σT, hv, hl, hfr, hdone⟩ := hT
  have hy := (append_call_pre h).thyp t
  have ht := (append_call_pre h).rtab t
  have hF : FrameFit S C.F := h.frameFit
  have hdrLow : ∀ q, hdr (C.sf + BitVec.ofNat 64 t.H) q → ¬ low C.F S q := fun q hq ↦
    hy.keepLow q (hy.zKeep q (ht.zHdr q hq))
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 t.H) q → C.Hdr t q := fun {q} hq ↦ show InRange _ 32 q by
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
  have hdrM : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 t.H) q → (m0.dmem.get? q).isSome := fun {q} hq ↦ by
    rw [hhdr q (hdr32 hq)]
    exact (h.fixed q (.inl (.inl ⟨t, .inl (hdr32 hq)⟩))).1
  have hdrEq : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 t.H) q → st.data.dmem.get? q = m.dmem.get? q := fun {q} hq ↦
    (eqT (hdrLow q hq) (g.hdrOff q (hdr32 hq)).1 (hdrM hq)).trans (hhdr q (hdr32 hq))
  have hdrW : ∀ {o v : Nat}, o + 8 ≤ 24 →
      WordAt m.dmem (C.sf + BitVec.ofNat 64 t.H + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (C.sf + BitVec.ofNat 64 t.H + BitVec.ofNat 64 o) 8 v := fun {o _} ho hw ↦
    hw.of_agree fun i hi ↦ hdrEq (by rw [add_ofNat_add_ofNat]; exact inRange_off0 (by omega) (by decide))
  -- The old buffer.
  have bufEq : ∀ {q}, InRegions ((C.hc0 t).block 24) q → st.data.dmem.get? q = m.dmem.get? q := fun {q} hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hk := h.live_ok (h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))) hin
    have e := (g.buf q ⟨b, hb, hin⟩).1
    exact (eqT (fun hlo ↦ hk.1 (h.low_scr hlo)) (g.buf q ⟨b, hb, hin⟩).2 (by rw [e]; exact hk.2.2)).trans e
  have hlm := hl.rt.2.1.2.2
  refine ⟨σT, hv, ⟨?_, hfr.rsp, hfr.df, rfl⟩, ⟨hF, hy.got, ht.gotHdr, ht.hdrNw, hdrLow, g.keepLow, g.keepHdr⟩,
    ⟨hfr.wend, hfr.wsf, hfr.wtls, Nat.le_trans ht.c0le (chunksOf_mono (Nat.le_add_right _ _)),
      by show C.sf + _ = C.sf + _; rw [hH], hcb⟩,
    ⟨⟨hl.rt, fun q hq ↦ ⟨(hl.lowOk q hq).1, (hl.lowOk q hq).2.1, hl.lowLive q hq⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩,
      ⟨?_, ?_⟩, ?_, ht.c0cap, ht.cap63, fun b hb ↦ ⟨hl.liveL b (g.bufLive b hb), (hlm b (hl.liveL b (g.bufLive b hb))).1,
        (hlm b (hl.liveL b (g.bufLive b hb))).2.1⟩, fun c hc ↦ ?_, fun c hc ↦ hl.liveL _ (g.chunks c hc), ht.chunkNe,
      ht.chunkInj⟩, hl, hfr, hdone⟩
  · -- The tasks' end and the resize's start are one label.
    exact hpc.trans hlab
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
  · have hc' : c < C.c0 t := hc
    refine (ht.ptrs c hc').of_agree fun i hi ↦ bufEq ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by have := h.c0cap t; omega) (by omega) ht.cap63

/-- **The `MUL` table's resize's start and hypotheses, at its tasks' end** (`tab_rstart` for the `MUL` table). -/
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
      DoneAt st.data.dmem hv.ptr (C.Q .mul) (C.start .mul) (C.Q .mul).P 0 :=
  tab_rstart rfl rfl (((mulTSeg_placed hcode).label (j := Tbl.mul.iEnd) rfl).symm.trans
    ((mulTab_at hcode).seg.label (j := 0) rfl)) h hT hhdr g

/-- **From the `MUL` table's tasks' end to its job** (x86-64): from `MulEnd` (its `MulGap`), under `malloc`'s and
`do_reserve_and_handle`'s contracts, `mul_rstart` and `mul_to_job` reach the job (`MJob`, for the context `mulCtx` at the tasks'
end, R12 `C.it`) or a stop. -/
theorem mul_end_job {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S)
    (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : MulEnd K0 rt S C m st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ σT d0, MJob (K0 + b141Offset) rt S m (mulKr C m) (mulCtx C σT d0) st') ∨ Stp st') st := by
  obtain ⟨m0, σL, -, hT, hhdr, g, -⟩ := hs
  obtain ⟨σT, -, hst, hy, hx, hi, -⟩ := mul_rstart hcode h hT hhdr g
  exact (mul_to_job (Stp := Stp) hcode hmal hres hy hx hi hst).mono fun _ h' ↦ h'.imp_left fun hj ↦ ⟨σT, _, hj⟩

/-- **From the `MUL` table's tasks' loop's start to its job** (x86-64): the loop (`append_mulTasks`), the resize's start
(`mul_rstart`) and the resize and copy (`mul_to_job`), or a stop. -/
theorem mul_start_job {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : MulStart K0 rt S C m st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ σT d0, MJob (K0 + b141Offset) rt S m (mulKr C m) (mulCtx C σT d0) st') ∨ Stp st') st :=
  Eventually.bind (append_mulTasks (Stp := Stp) hcode hgrow h hs) fun _ h' ↦
    h'.elim (mul_end_job (Stp := Stp) hcode hmal hres h.toAppendCallPre) fun hst ↦ .done _ (.inr hst)

end


public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`PoolWayNew` survives a resize** (`AState`) from its start `X` (the runtime `X.σ0`, memory `X.d0`) with `PoolWayNew` there: the
resize's frame the call's, its old buffer a block of the `RowSet` live at its start, its header in the `RowSet`'s words. A byte
the resize writes is `low`, its header's or `Fresh` (the runtime's at the start, unmapped there or the old buffer's): none is a
byte that `PoolWayNew` reads; a block live since is made of `Fresh` bytes. For any lines `l`, none of them the old buffer
(`hlB`, from `LinesOff.buf`): a line is live at the start and not the old buffer, so the resize keeps it. -/
theorem PoolWayNew.of_resizeL (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem} {l : Nat → BitVec 64 × Nat}
    (w : PoolWayNew rt C m X.σ0 l X.d0) (hlB : ∀ i < C.T, 0 < (l i).2 → ∀ b ∈ X.hc0.block 24, lineBlock (l i) ≠ b)
    (a : AState rt S m0 K X σ hc cp j len d) (hF : X.F = C.F)
    (hold : ∀ b ∈ X.hc0.block 24, b ∈ C.sfBlks) (hbufL : ∀ b ∈ X.hc0.block 24, b ∈ X.σ0.live)
    (hhdr : ∀ q, hdr X.hb q → ∃ t, C.Hdr t q) : PoolWayNew rt C m σ l d := by
  have E := h.entry hT .xor
  have hla0 : LiveApart X.σ0 X.d0 := w.rt.2.1
  have since := w.since
  have regsOf : ∀ {q}, InRegions (X.hc0.block 24) q → InRegions C.regs q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hold b hb))), hin⟩
  have bufE : ∀ {q}, InRegions (X.hc0.block 24) q → InLive C.σ q := fun ⟨b, hb, hin⟩ ↦
    ⟨b, h.blk_live (List.mem_append_left _ (hold b hb)), hin⟩
  have bufS : ∀ {q}, InRegions (X.hc0.block 24) q → InLive X.σ0 q := fun ⟨b, hb, hin⟩ ↦ ⟨b, hbufL b hb, hin⟩
  have hdrR : ∀ {q}, hdr X.hb q → InRegions C.regs q := fun hq ↦ by
    obtain ⟨t, ht⟩ := hhdr _ hq
    exact ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows h.sfNw t ht⟩
  -- The bytes the resize keeps.
  have keep : ∀ q, ¬ scratchRet m (S + 224) q → ¬ hdr X.hb q → (X.d0.get? q).isSome → ¬ X.σ0.own q →
      ¬ InRegions (X.hc0.block 24) q → d.get? q = X.d0.get? q := fun q hr hh hm ho hb ↦ a.same q fun h' ↦ by
    rcases h' with h' | h' | h' | h' | h'
    · exact hr (h.low_scr (hF ▸ h'))
    · exact hh h'
    · exact ho h'
    · exact isSome_not_isNone hm h'
    · exact hb h'
  have offR : ∀ q, (m.dmem.get? q).isSome → ¬ C.σ.own q →
      ¬ InRegions ((⟨C.tbs, C.off, C.lines⟩ : ProverAsm.Statement.Commit.X64.Scratches).regions C.T ++ C.regs) q →
      ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro q hm ho hn ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, hin⟩)
    · exact ho h1
    · exact isSome_not_isNone hm h1
    · exact hn ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact hn ⟨r, List.mem_append_right _ hr, hin⟩
  -- A byte not loose at the entry, mapped there, in no region of the call: kept.
  have keepL : ∀ q, (m.dmem.get? q).isSome → ¬ Loose C.σ C.T C.lines C.regs m.dmem q → ¬ scratchRet m (S + 224) q →
      ¬ InRegions C.regs q → d.get? q = X.d0.get? q := fun q hm hn hr hreg ↦
    keep q hr (fun hh ↦ hreg (hdrR hh)) (since.kept q hn hm) (fun ho ↦ hn (since.own _ ho)) fun hb ↦ hreg (regsOf hb)
  have pool : ∀ q, PoolMem C.p C.wp C.T m.dmem q → d.get? q = X.d0.get? q := fun q hq ↦ by
    have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
    have hm := (h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact keepL q hm (offR q hm h'.2.1 h'.2.2.2) h'.1 fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  -- A worker's `WORKER_ID`: of the pool's threads' bytes, as the pool's.
  have ids : ∀ q, IdMem C.T X.σ0.tls q → d.get? q = X.d0.get? q := fun q ⟨i, _, hi, hx⟩ ↦ by
    rw [since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    have h' := E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))
    have hm := E.poolBytes_mapped hT (.inr (.inl ⟨i, hi, .inr hx⟩))
    exact keepL q hm (offR q hm h'.2.1 h'.2.2.2) h'.1 fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  have inPool : ∀ {o}, o + 8 ≤ poolBytes → ∀ i < 8, PoolMem C.p C.wp C.T m.dmem (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) ho (by decide))⟩
  have lineL : ∀ i < C.T, 0 < (C.lines i).2 → lineBlock (C.lines i) ∈ C.σ.live := fun i hi hp ↦ ((h.scratch hT) i hi).2.1 hp
  -- A byte in no block live at the resize's start, mapped there and not the runtime's: in no block live at `σ`.
  have notNew : ∀ q, (X.d0.get? q).isSome → ¬ X.σ0.own q → (∀ b ∈ X.σ0.live, ¬ InRange b.1 b.2 q) →
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun q hm ho hl b hb hin ↦ by
    by_cases hb' : b ∈ X.σ0.live
    · exact hl b hb' hin
    · rcases a.growR b hb hb' q hin with h1 | h1 | ⟨b1, hb1, hin1⟩
      · exact ho h1
      · exact isSome_not_isNone hm h1
      · exact hl b1 (hbufL b1 hb1) hin1
  exact
    { since := CallSince.trans since
        (CallSince.of_agree
          (fun q hn hm ↦ a.kept q (fun h' ↦ hn (h'.elim (fun ho ↦ .inl (.inl ho)) fun hb ↦ .inr (regsOf hb))) hm)
          (fun q hq ↦ by
            rcases a.ownR q hq with h1 | h1 | h1
            · exact .inl (.inl h1)
            · exact .inl (.inr (.inl h1))
            · exact .inr (regsOf h1))
          (fun w hw _ h' ↦ .inl (.inr (.inr ⟨w, hw, h'⟩))) a.threads (PoolAt.array (h.pool hT).pool).2
          (fun q hq ↦ pool q ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide)
            (by decide))) fun hq ↦ .inr (.inl hq)⟩) ids)
      live := fun b0 hb0 hnl hnr ↦ a.blk b0 (w.live b0 hb0 hnl hnr) fun hb ↦ hnr
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hold b0 hb))))
      new := fun b hb hn q hq ↦ by
        by_cases hb' : b ∈ X.σ0.live
        · exact w.new b hb' hn q hq
        · refine since.loose ?_
          rcases a.growR b hb hb' q hq with h1 | h1 | h1
          · exact .inl (.inl h1)
          · exact .inl (.inr (.inl h1))
          · exact .inr (regsOf h1)
      workers := w.workers.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      len := w.len.of_agree fun i hi ↦ pool _ (inPool (by decide) i hi)
      stat := fun q hq ↦ by
        have hF' : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
            InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
          hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
        obtain ⟨h1, h2, h3, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF'))
        have hit : ¬ InRange C.it 1 q := fun hit ↦ by
          obtain rfl := eq_of_inRange_one hit
          have hii : InRange C.it 1 C.it := by simp [InRange]
          rcases hq with ⟨t, ht⟩ | hs | hc
          · have hv := h.vtIt t _ ht
            rw [addr_of_sub'] at hv
            exact hv hii
          · exact h.pub.itStatics hs
          · exact h.pub.itCell hc
        have hreg : ¬ InRegions C.regs q := fun ⟨r, hr, hin⟩ ↦ by
          rcases List.mem_cons.mp hr with rfl | hr
          · obtain ⟨tb, htb⟩ := rows_hdr h.sfNw hin
            exact h.noHdr hF' tb htb
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hit hin
          · exact h3 ⟨r, h.blk_live hr, hin⟩
        have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
          rintro ((h5 | h5 | ⟨i, hi, h5⟩) | h5)
          · exact h2 h5
          · exact isSome_not_isNone h1 h5
          · have hp : 0 < (C.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
              simp only [lineBlock, lineBytes, InRange, h0] at h5
              omega
            exact h3 ⟨_, lineL i hi hp, h5⟩
          · exact hreg h5
        exact (keepL q h1 hn h4 hreg).trans (w.stat q hq)
      ro := fun q hq ↦ by
        have h' := E.shared.2.2.2.2.1 hT q hq
        have hm := (E.shared.2.2.2.2.2 hT).1 q (.inr hq)
        have hn : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := offR q hm h'.2.1 fun ⟨r, hr, hin⟩ ↦ by
          rcases List.mem_append.mp hr with hr | hr
          · exact h'.2.2.2.1 ⟨r, hr, hin⟩
          · exact E.ro hT q hq ⟨r, hr, hin⟩
        exact (keepL q hm hn h'.1 (E.ro hT q hq)).trans (w.ro q hq)
      rt := a.rs.rt
      tls := fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
        have cellM : ∀ q, InRange (scratchCell (C.tbs i) C.off) scratchCellBytes q → (X.d0.get? q).isSome := fun q hq ↦ by
          have := t1.2.2.2.2.2.2.2.2.1 (q - scratchCell (C.tbs i) C.off).toNat hq
          rwa [addr_of_sub'] at this
        have notBuf : ∀ q, (∀ b ∈ X.σ0.live, ¬ InRange b.1 b.2 q) → ¬ InRegions (X.hc0.block 24) q :=
          fun q hl hb ↦ by obtain ⟨b, hb, hin⟩ := bufS hb; exact hl b hb hin
        have notFr : ∀ q, (X.d0.get? q).isSome → ¬ X.σ0.own q → (∀ b ∈ X.σ0.live, ¬ InRange b.1 b.2 q) → ¬ X.Fresh q :=
          fun q hm ho hl h' ↦ by
            rcases h' with h' | h' | h'
            · exact ho h'
            · exact isSome_not_isNone hm h'
            · exact notBuf q hl h'
        refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ ?_) fun j hj ↦ ?_, fun hp ↦ ?_, t3,
          fun q hq ↦ ⟨fun ho ↦ ?_, (t4 q hq).2⟩, by rw [a.threads.1]; exact t5, fun q hq ↦ ⟨?_, fun ho ↦ ?_, (t6 q hq).2.2⟩,
          fun q hq ↦ ?_⟩
        · obtain ⟨-, -, -, h4, -⟩ := h.fixed q (.inr ⟨hT, i, hi, hq⟩)
          exact keep q h4 (fun hh ↦ by
              obtain ⟨t, ht⟩ := hhdr _ hh
              exact h.scrApart q ⟨hT, i, hi, .inl hq⟩ (.inl ⟨t, .inl ht⟩))
            (cellM q hq) (t4 q hq).1 (notBuf q (t7 q (.inl hq)))
        · have hp : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0] at hj
            simp at hj
          have hl := t2 hp
          have hin : InRange (lineBlock (l i)).1 (lineBlock (l i)).2
              ((l i).1 + BitVec.ofNat 64 j) := by
            rw [show (lineBlock (l i)).1 = (l i).1 from rfl]
            exact inRange_off0 hj (by have := (hla0.2.2 _ hl).2.2.2.1; omega)
          refine a.kept _ (fun h' ↦ h'.elim (InLive.not_own hla0 ⟨_, hl, hin⟩) fun ⟨b, hb, hin'⟩ ↦ ?_)
            (t1.2.2.2.2.2.2.2.1 j hj)
          exact inRange_live_apart hla0 hl (hbufL b hb) (fun e ↦ hlB i hi hp b hb e) hin hin'
        · exact a.blk _ (t2 hp) fun hb ↦ hlB i hi hp _ hb rfl
        · exact notFr q (cellM q hq) (t4 q hq).1 (t7 q (.inl hq)) (a.ownR q ho)
        · exact a.kept q (fun h' ↦ h'.elim (t6 q hq).2.1 (notBuf q (t7 q (.inr hq)))) (t6 q hq).1
        · exact notFr q (t6 q hq).1 (t6 q hq).2.1 (t7 q (.inr hq)) (a.ownR q ho)
        · rcases hq with hq | hq
          · exact notNew q (cellM q hq) (t4 q hq).1 (t7 q (.inl hq))
          · exact notNew q (t6 q hq).1 (t6 q hq).2.1 (t7 q (.inr hq)) }


/-- **`PoolWayNew` survives a resize**, for the entry's lines (`PoolWayNew.of_resizeL` at `C.lines`). -/
theorem PoolWayNew.of_resize (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d : DataMem}
    (w : PoolWayNew rt C m X.σ0 C.lines X.d0) (a : AState rt S m0 K X σ hc cp j len d) (hF : X.F = C.F)
    (hold : ∀ b ∈ X.hc0.block 24, b ∈ C.sfBlks) (hbufL : ∀ b ∈ X.hc0.block 24, b ∈ X.σ0.live)
    (hhdr : ∀ q, hdr X.hb q → ∃ t, C.Hdr t q) : PoolWayNew rt C m σ C.lines d :=
  PoolWayNew.of_resizeL h hT w (fun i hi _ b hb e ↦ h.linesB hT i hi (List.mem_append_left _ (e ▸ hold b hb))) a hF hold hbufL
    hhdr

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_rstart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_rstart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_end_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_start_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWayNew.of_resizeL
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWayNew.of_resize
