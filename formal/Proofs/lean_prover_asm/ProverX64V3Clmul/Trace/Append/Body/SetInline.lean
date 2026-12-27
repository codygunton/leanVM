module

public import ProverX64V3Clmul.Trace.Append.Body.SetLoopIn

/-!
# The `SET` table's inline path, from its tasks' end (x86-64)

THE JOB'S INVARIANT. The `SET` table's inline loop (`SetLoopIn.lean`) takes the job's invariant for `SET` rows (`SCtx`) at
`SInline`'s memory for the `SET` table's layout (`tLayout .set`). It is `tabCtxK` (`XJob.lean`, the one proof for the tables'
jobs, here for `.srow` rows) on `SRaw.jobSt`: the tasks' loop's end (`LoopRt`, `TFrame`, `DoneAt`, `TabGap .set`, from
`set_end_pub`) carried through the resize and the copy by what `AState` proves, the job's words and `IN_TASK`'s set; the parts by
`TabGap.parts`. It is `MRaw.jobSt`'s proof with the `SET` table's job's writes: `sJobW` (the job's words and the task count at
`F + 24`), not `jobW`. The task count is the word at `F + 24` (`SRaw.n24`): the job's head copied the tasks' count there.

`set_end_inline`: from `SetEndAt`, the resize, the copy, the job's head, `IN_TASK`'s test and set, then with fewer than two tasks
or threads every task's rows written, to `.LRowSetAppend_311` (`SDone` for `tLayout .set`), `IN_TASK` still `1`; or `POOL`'s
test (`SPool`, an end cut); or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- A frame byte below `F + 24`, from `F + 32` to `F + 96`, from `F + 128` to `F + 136` or from `F + 152` to `F + 168` is neither
the `SET` table's job's writes nor the call's stack. -/
theorem slot_off_sjob {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat}
    (hon : o + n ≤ 24 ∨ (32 ≤ o ∧ o + n ≤ 96) ∨ (128 ≤ o ∧ o + n ≤ 136) ∨ (152 ≤ o ∧ o + n ≤ 168))
    (hq : InRange (slot F o) n q) : ¬ sJobW F q ∧ ¬ callSt F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  have e24 := hF.slot_toNat (o := 24) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq
  unfold sJobW jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `SET` table's job at its inline path's memory `md`**: the resize's and the copy's state at their memory `dJ`
(`AState`, the runtime `σ`, the chunks' `Vec` `hc`, the chunks `cp`; `dst` at `dp`, `DstOk`), for the context `tblCtx C .set` at
the tasks' end; from `dJ` memory kept and changed only in the `SET` job's writes, the call's stack and `IN_TASK`; the job's words
(`XWords`); `IN_TASK` `1`; the task count at `F + 24`. -/
structure SRaw (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) : Prop where
  a : AState rt S m (setKr C m) (tblCtx C .set σT dT) σ hc cp (chunksOf (tblCtx C .set σT dT).E)
    (chunksOf (tblCtx C .set σT dT).E) dJ
  dst : DstOk (tblCtx C .set σT dT) σ hc cp dp dJ
  kept : Kept dJ md.dmem
  same : SameOutside dJ md.dmem (fun q ↦ sJobW C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q)
  words : XWords C.F (chunksOf (tblCtx C .set σT dT).E) dp md.dmem
  it1 : WordAt md.dmem C.it 1 1
  n24 : WordAt md.dmem (slot C.F 24) 8 ((C.Q .set).idx (C.Q .set).P 0)

/-- **The job at `SInline`** (`SRaw`), from the tasks' count at `F + 72` at the tasks' end. -/
theorem SInline.raw (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    (hwn : WordAt dT (slot C.F 72) 8 ((C.Q .set).idx (C.Q .set).P 0)) {T : Nat} {σ : RtState} {st : MachineState}
    (hs : SInline K0 rt S m (setKr C m) (tblCtx C .set σT dT) T σ st) :
    ∃ hc cp dp dJ, SRaw rt S C m σT dT σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨-, -, s, r15, hj, -, -, -, -, -, -, hks, hss, hit1⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, a, hd, hkJ, hsJ, hw, ⟨n0, hn0, hn0v⟩, -⟩ := hj
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hss _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  have hn : n0 = (C.Q .set).idx (C.Q .set).P 0 := hn0v _ (a.word hF (by omega) hwn)
  refine ⟨hc, cp, dp, dJ, a, hd, fun p hp ↦ hks p (hkJ p hp), fun q hq ↦ ?_,
    ⟨ws (by omega) hw.data, ws (by omega) hw.dcap, ws (by omega) hw.dptr, ws (by omega) hw.dlen, ws (by omega) hw.tasks,
      ws (by omega) hw.dst⟩, hit1, hn ▸ ws (by omega) hn0⟩
  exact (hss q fun hin ↦ hq (.inr (.inr hin))).trans (hsJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))

/-- **The `SET` table's job's facts at its inline path** (`JobSt .set`, at `SInline`'s memory), from the tasks' loop's end
(`LoopRt`, the tasks' words and entries, `TabGap .set`) carried through the resize and the copy (`AState`, `DstOk`), the job's
words and `IN_TASK`'s set: `MRaw.jobSt`'s proof for the `SET` table. Also a byte in no live block in no row; `IN_TASK` and the
table's `RowSet` words in no live block. -/
theorem SRaw.jobSt (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} (hl : LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv dT)
    (hle : (C.Q .set).idx (C.Q .set).P 0 ≤ hv.cap.toNat) (hptr : WordAt dT (slot C.F 64) 8 hv.ptr.toNat)
    (hwn : WordAt dT (slot C.F 72) 8 ((C.Q .set).idx (C.Q .set).P 0))
    (hdone : DoneAt dT hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0) (g : TabGap .set S C m m0 σL (setKr C m))
    (hown : ¬ σL.own C.it) (hit0 : (m0.dmem.get? C.it).isSome)
    (hhdrM : ∀ q, C.Hdr .set q → m0.dmem.get? q = m.dmem.get? q) {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64}
    {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : SRaw rt S C m σT dT σ hc cp dp dJ md) :
    JobSt S C m .set hv dp cp σ md ∧
      (∀ q, ¬ InLive σ q → OffRows .srow (tLayout .set C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr .set q → ¬ InLive σ q) := by
  have a := r.a
  have hd := r.dst
  have hF : FrameFit S C.F := h.frameFit
  have hla0 : LiveApart C.σ m.dmem := h.pre.2.2.1
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have itLow : ¬ low C.F S C.it := fun hl' ↦ hfx.2.2.2.1 (h.low_scr hl')
  have notIt : ∀ {q}, InRange C.it 1 q → ¬ low C.F S q := fun hq hl' ↦ itLow (eq_of_inRange_one hq ▸ hl')
  have oldBlk : ∀ {b}, b ∈ (C.hc0 .set).block 24 → b ∈ C.σ.live := fun hb ↦
    h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb)))
  set N := chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) with hN
  have hNE : chunksOf (tblCtx C .set σT dT).E = N := rfl
  -- Memory at `SInline` from the copy's end `dJ`: changed only in the job's writes, the call's stack (`low`) and `IN_TASK`.
  have hkst : Kept dJ md.dmem := r.kept
  have eqst : ∀ q, ¬ low C.F S q → ¬ InRange C.it 1 q → md.dmem.get? q = dJ.get? q := fun q hlo hit ↦
    r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (sJobW_low hF h')) fun h' ↦ h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit
  have wF : ∀ {o v : Nat}, 32 ≤ o → o + 8 ≤ 96 → WordAt dT (slot C.F o) 8 v → WordAt md.dmem (slot C.F o) 8 v :=
    fun {o _} ho hon hw' ↦ (a.word hF (by omega) hw').of_agree fun i hi ↦ by
      have hq := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
      exact r.same _ fun h' ↦ h'.elim (slot_off_sjob hF (.inr (.inl ⟨ho, hon⟩)) hq).1
        fun h' ↦ h'.elim (slot_off_sjob hF (.inr (.inl ⟨ho, hon⟩)) hq).2 fun hin ↦ notIt hin (slot_range_low hF (by omega) hq)
  -- The old buffer: mapped at `m0`, not the runtime's at `σL`.
  have oldMapped : ∀ q, InRegions ((C.hc0 .set).block 24) q → (m0.dmem.get? q).isSome ∧ ¬ σL.own q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hk := h.live_ok (oldBlk hb) hin
    obtain ⟨e, ho⟩ := g.buf q ⟨b, hb, hin⟩
    exact ⟨by rw [e]; exact hk.2.2, ho⟩
  have notOldT : ∀ q, InRegions (hv.block 32) q → ¬ InRegions ((C.hc0 .set).block 24) q := fun q hq ho ↦
    (hl.freshT q hq).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
  have itTask : ¬ InRegions (hv.block 32) C.it := fun hq ↦
    (hl.freshT _ hq).elim hown (isSome_not_isNone hit0)
  -- The live blocks.
  have laJ : LiveApart σ dJ := a.rs.rt.2.1
  have la : LiveApart σ md.dmem :=
    ⟨laJ.1, laJ.2.1, fun b hb ↦ ⟨fun i hi ↦ hkst _ ((laJ.2.2 b hb).1 i hi), (laJ.2.2 b hb).2⟩⟩
  -- `IN_TASK`: not fresh at the resize's start.
  have hitT : dT.get? C.it = m0.dmem.get? C.it :=
    hl.same _ fun h' ↦ h'.elim itLow fun h' ↦ h'.elim hown (isSome_not_isNone hit0)
  have notFreshIt : ¬ (tblCtx C .set σT dT).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · exact (hl.ownL _ ho).elim hown (isSome_not_isNone hit0)
    · change (dT.get? C.it).isNone = true at hn
      rw [hitT] at hn
      exact isSome_not_isNone hit0 hn
    · exact hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  -- The tasks.
  have taskEq : ∀ q, InRegions (hv.block 32) q → md.dmem.get? q = dT.get? q := fun q hq ↦ by
    have hlo : ¬ low C.F S q := fun hlo ↦ (hl.lowOk q hlo).2.2 hq
    rw [eqst q hlo fun hin ↦ itTask (eq_of_inRange_one hin ▸ hq)]
    exact (a.fixed q (inLive_of_block hl.live hq) (notOldT q hq)).2.2
  have tasks : DoneAt md.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0 :=
    hdone.of_agree fun p' c' hc' hb j hj ↦
      taskEq _ (entry_inBlock (Nat.lt_of_lt_of_le ((C.Q .set).idx_lt_of_before hc' hb) hle) hj hl.cap)
  have tlive : BlocksLive σ md.dmem (hv.block 32) := fun b hb ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have hbl : (hv.ptr, 32 * hv.cap.toNat) ∈ σ.live := a.blk _ (hl.live _ hb).1 fun hb' ↦ by
      have hin : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by
        have := cap_pos h0
        simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]
        omega
      exact notOldT hv.ptr ⟨_, hb, hin⟩ ⟨_, hb', hin⟩
    exact ⟨hbl, (la.2.2 _ hbl).1, (hl.live _ hb).2.2⟩
  -- The parts.
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.set.H) q → C.Hdr .set q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have parts : ∀ b ∈ C.Bp, ∀ q, InRange b.1 b.2 q → md.dmem.get? q = m.dmem.get? q ∧ InLive σ q := by
    intro b hb q hq
    obtain ⟨bL, hbm⟩ := g.parts b hb
    have hb0 : b ∈ C.σ.live := h.blk_live (List.mem_append_right _ hb)
    have hq0 : InLive C.σ q := ⟨b, hb0, hq⟩
    have notOldB : b ∉ (C.hc0 .set).block 24 := fun h' ↦ h.bpOther b hb (CallG.mem_sfBlks (CallG.buf_sfBlk h'))
    have hlo : ¬ low C.F S q := fun hlo ↦ h.stackLive q (h.low_scr hlo) hq0
    have hnit : ¬ InRange C.it 1 q := fun hin ↦ hfx.2.2.1 (eq_of_inRange_one hin ▸ hq0)
    have hm0 : m0.dmem.get? q = m.dmem.get? q := hbm q hq
    have hmap0 : (m0.dmem.get? q).isSome := by rw [hm0]; exact hq0.mapped hla0
    have hσL : ¬ σL.own q := InLive.not_own hl.laL ⟨b, bL, hq⟩
    have hdT : dT.get? q = m0.dmem.get? q :=
      hl.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hσL (isSome_not_isNone hmap0)
    refine ⟨(eqst q hlo hnit).trans ((a.same q fun h' ↦ ?_).trans (hdT.trans hm0)),
      b, a.blk b (hl.liveL b bL) notOldB, hq⟩
    rcases h' with h' | h' | h' | h' | ⟨b', hb', hq'⟩
    · exact hlo h'
    · exact (h.fixed q (.inl (.inl ⟨.set, .inl (hdr32 h')⟩))).2.2.1 hq0
    · exact (hl.ownL q h').elim hσL (isSome_not_isNone hmap0)
    · change (dT.get? q).isNone = true at h'
      rw [hdT] at h'
      exact isSome_not_isNone hmap0 h'
    · exact inRange_live_apart hla0 hb0 (oldBlk hb') (fun e ↦ notOldB (e ▸ hb')) hq hq'
  -- The chunks: an old one is a block of the entry, live at `σL`; a new one, if live before, in the old buffer.
  have chM : ∀ c < C.c0 .set, (C.cp0 .set c, Tbl.set.cb) ∈ C.sfBlks := fun c hc ↦
    CallG.mem_sfBlks (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))
  have rowOff : ∀ c < N, ∀ q, InRange (cp c) Tbl.set.cb q →
      ¬ InRegions (hv.block 32) q ∧ ∀ b ∈ C.Bp, ¬ InRange b.1 b.2 q := by
    intro c hc q hin
    by_cases hc0 : c < C.c0 .set
    · have e : cp c = C.cp0 .set c := a.old c hc0
      rw [e] at hin
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have hq : InLive σL q := ⟨_, g.chunks c hc0, hin⟩
        exact (hl.freshT q h1).elim (hq.not_own hl.laL) (isSome_not_isNone (hq.mapped hl.laL))
      · exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb))
          (h.blk_live (List.mem_append_left _ (chM c hc0))) (fun e ↦ h.bpOther b hb (e ▸ chM c hc0)) h1 hin
    · have hc0' : (tblCtx C .set σT dT).c0 ≤ c := by show C.c0 .set ≤ c; omega
      refine ⟨fun h1 ↦ ?_, fun b hb h1 ↦ ?_⟩
      · have ho := a.new c hc0' hc q hin (inLive_of_block hl.live h1)
        exact (hl.freshT q h1).elim (oldMapped q ho).2 (isSome_not_isNone (oldMapped q ho).1)
      · obtain ⟨b', hb', hq'⟩ := a.new c hc0' hc q hin ⟨b, hl.liveL b (g.parts b hb).1, h1⟩
        exact inRange_live_apart hla0 (h.blk_live (List.mem_append_right _ hb)) (oldBlk hb')
          (fun e ↦ h.bpOther b hb (e ▸ CallG.mem_sfBlks (CallG.buf_sfBlk hb'))) h1 hq'
  -- A byte in no live block at `σ`: in no row (each row is in its chunk, a live block).
  have offOf : ∀ q, ¬ InLive σ q → OffRows .srow (tLayout .set C hv dp cp) q := by
    intro q hq i _ hi hr
    have hposn := (C.Q .set).tpos_idx0 (C.start .set) _ (Nat.le_refl _)
    have hc : i / 16384 < N := by
      have hi' : i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) := hi
      rw [hposn] at hi'
      rw [hN]
      unfold chunksOf
      omega
    have hcl : (cp (i / 16384), RowKind.srow.size * 16384) ∈ σ.live := a.chunks _ hc
    have hw := (la.2.2 _ hcl).2.1
    exact hq ⟨_, hcl, inBlock_inRange (row_inBlock .srow cp i hw) hw hr⟩
  -- A byte off `low`, neither the runtime's nor in a live block at `σL`, mapped at `m0` and not the old buffer's: in no live
  -- block at `σ`.
  have notLive : ∀ q, ¬ low C.F S q → ¬ σL.own q → ¬ InLive σL q → (m0.dmem.get? q).isSome →
      ¬ InRegions ((C.hc0 .set).block 24) q → ¬ InLive σ q := by
    rintro q hlo ho hnl hm hob ⟨b, hb, hin⟩
    by_cases hbT : b ∈ σT.live
    · by_cases hbL : b ∈ σL.live
      · exact hnl ⟨b, hbL, hin⟩
      · exact (hl.growL b hbT hbL q hin).elim ho (isSome_not_isNone hm)
    · rcases a.growR b hb hbT q hin with h' | h' | h'
      · exact (hl.ownL q h').elim ho (isSome_not_isNone hm)
      · change (dT.get? q).isNone = true at h'
        rw [hl.same q fun h'' ↦ h''.elim hlo fun h'' ↦ h''.elim ho (isSome_not_isNone hm)] at h'
        exact isSome_not_isNone hm h'
      · exact hob h'
  have itNL : ¬ InLive σ C.it :=
    notLive C.it itLow hown g.itOff hit0 fun ⟨b, hb, hin⟩ ↦ hfx.2.2.1 ⟨b, oldBlk hb, hin⟩
  have hdrNL : ∀ q, C.Hdr .set q → ¬ InLive σ q := fun q hH ↦ by
    have fx := h.fixed q (.inl (.inl ⟨.set, .inl hH⟩))
    exact notLive q (fun hl' ↦ fx.2.2.2.1 (h.low_scr hl')) (g.hdrOff q hH).1 (g.hdrOff q hH).2
      (by rw [hhdrM _ hH]; exact fx.1) fun ⟨b, hb, hin⟩ ↦ fx.2.2.1 ⟨b, oldBlk hb, hin⟩
  refine ⟨⟨la, fun q hq ↦ ⟨hkst _ (a.rs.lowOk q hq).1, (a.rs.lowOk q hq).2.2⟩, parts, hle, hl.cap,
    wF (by omega) (by omega) hptr, wF (by omega) (by omega) hwn, tasks, tlive, a.chunks, r.words, hd.live, hd.noChunk,
    fun c hc ↦ ?_, rowOff⟩, offOf, itNL, hdrNL⟩
  refine (hd.copied c hc).of_agree fun i hi ↦ ?_
  have hdl := hd.live (by omega)
  have hsz := (laJ.2.2 _ hdl).2.2.2.1
  have hq : InRange dp (8 * N) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i) :=
    inRange_of_add (inRange_off0 hi (by decide)) (by omega) (by omega)
  exact eqst _ (fun hlo ↦ (a.rs.lowOk _ hlo).2.2 ⟨_, hdl, hq⟩)
    (fun hin ↦ notFreshIt (eq_of_inRange_one hin ▸ hd.fresh _ hq))

/-- **The `SET` inline loop's context** at `SInline`'s memory: `tabCtxK` for `.srow` rows, with the task count at `F + 24`, in
no live block (a frame byte), so in no row. -/
theorem SRaw.ctx (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {hv : VecHdr} {σ : RtState}
    {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData}
    (r : SRaw rt S C m σT dT σ hc cp dp dJ md) (J : JobSt S C m .set hv dp cp σ md)
    (offOf : ∀ q, ¬ InLive σ q → OffRows .srow (tLayout .set C hv dp cp) q) :
    SCtx (tLayout .set C hv dp cp) C.F md := by
  have hF : FrameFit S C.F := h.frameFit
  have K := tabCtxK (k := .srow) rfl (by decide) (by decide) h J
  exact ⟨K.hc, K.inv, K.data, K.frameMapped, K.frameNw, hF.hi, K.spillJ, r.n24, fun i hi ↦
    offOf _ (J.lowOk _ (slot_range_low hF (o := 24) (n := 8) (by omega) (inRange_off0 hi (by decide)))).2⟩

/-- **From the `SET` table's tasks' end to its inline path's end** (x86-64): from `SetEndAt`, for a call with `AppendCallSite`,
the pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the resize, the copy, the job's head,
`IN_TASK`'s test and set, then with fewer than two tasks or threads every task's rows written, to `.LRowSetAppend_311` (`SDone`
for `tLayout .set`, before `SET`'s `IN_TASK` clear), `IN_TASK` still `1`; or `POOL`'s test (`SPool`, the pooled path's opening,
an end cut), with two threads or more `PoolWay` at the job's runtime; or a stop. -/
theorem set_end_inline (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ hv dp cp md, SDone (tLayout .set C hv dp cp) C.F md st' ∧
      WordAt st'.data.dmem C.it 1 1) ∨
      (∃ σT d0 σ, SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∧
        (2 ≤ C.T → PoolWay rt C m σ l st'.data.dmem)) ∨ AtStop st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (hP.low_scr hl')
  obtain ⟨-, -, hhdr, hit0, hown, g, -⟩ := id hE
  have hm0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_pub hcode hmal hres h hE
  refine hw.bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨σ, h1 | h1, hway⟩ | h1
  · obtain ⟨hc, cp, dp, dJ, r⟩ := SInline.raw hP hfr.wn h1
    obtain ⟨J, offOf, itNL, -⟩ := r.jobSt hP hl hfr.le hfr.ptr hfr.wn hdone g hown hm0 hhdr
    exact (set_inline_loop (X := tblCtx C .set σT st.data.dmem) hcode hF itLow h1 (r.ctx hP J offOf)
      (offOf _ itNL)).mono fun _ h' ↦ .inl ⟨hv, dp, cp, st1.data, h'⟩
  · exact .done _ (.inr (.inl ⟨σT, _, σ, h1, hway⟩))
  · exact .done _ (.inr (.inr h1))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.slot_off_sjob
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SInline.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.ctx
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_inline
