module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.SetLoopIn
public import ProverX64V3Clmul.Trace.Append.Body.JobMem

/-!
# The `SET` table's inline path, from its tasks' end (x86-64)

THE JOB'S INVARIANT. The `SET` table's inline loop (`SetLoopIn.lean`) takes the job's invariant for `SET` rows (`SCtx`) at
`SInline`'s memory for the `SET` table's layout (`tLayout .set`). It is `tabCtxK` (`XJob.lean`, the one proof for the tables'
jobs, here for `.srow` rows) on `SRaw.jobSt`: the tasks' loop's end (`LoopRt`, `TFrame`, `DoneAt`, `TabGap .set`, from
`set_end_pub`) carried through the resize and the copy by what `AState` proves, the job's words and `IN_TASK`'s set; the parts by
`TabGap.parts`. It is `JobMem.jobSt` with the `SET` table's job's writes: `sJobW` (the job's words and the task count at
`F + 24`), not `jobW`. The task count is the word at `F + 24` (`SRaw.n24`): the job's head copied the tasks' count there.

`set_end_inline`: from `SetEndAt`, the resize, the copy, the job's head, `IN_TASK`'s test and set, then with fewer than two tasks
or threads every task's rows written, to `.LRowSetAppend_311` (`SDone` for `tLayout .set`), `IN_TASK` still `1`; or `POOL`'s
test (`SPool`, an end cut); or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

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
words and `IN_TASK`'s set: `JobMem.jobSt` for the `SET` table. Also a byte in no live block in no row; `IN_TASK` and the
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
  have hF : FrameFit S C.F := h.frameFit
  have r' : JobMem .set (setKr C m) (sJobW C.F) rt S C m σT dT σ hc cp dp dJ md := ⟨r.a, r.dst, r.kept, r.same, r.words, r.it1⟩
  exact r'.jobSt h (fun _ ↦ sJobW_low hF) (fun _ hq ↦ slot_off_sjob hF (.inr (.inl ⟨by omega, by omega⟩)) hq) hl hle hptr hwn
    hdone g hown hit0 hhdrM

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
an end cut), with two threads or more `PoolWayNew` at the job's runtime; or a stop. -/
theorem set_end_inline {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ hv dp cp md, SDone (tLayout .set C hv dp cp) C.F md st' ∧
      WordAt st'.data.dmem C.it 1 1) ∨
      (∃ σT d0 σ, SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st' ∧
        (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem)) ∨ Stp st') st := by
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
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_pub (Stp := Stp) hcode hmal hres h hE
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

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SInline.raw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SRaw.ctx
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_inline
