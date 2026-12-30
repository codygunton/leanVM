module

public import ProverX64V3Clmul.Trace.Append.Body.TabEntry
public import ProverX64V3Clmul.Trace.Append.Body.JobMem
public import ProverX64V3Clmul.Trace.Append.Body.MulPub

/-!
# A `.drow` table's job after `IN_TASK`'s set (x86-64)

For any table `tb` whose rows are `.drow` (`MUL`, `DEREF`, `JUMP`), at its publication's end (`MPubAt`, at `POOL`'s test or at the
inline path's entry), with the tasks' loop's end facts (`TLoopEndAt`):

- `JRaw`: the job there: the resize's and the copy's state (`AState`, `DstOk`), what changed since, the job's words,
  `IN_TASK` `1`, R15 the task count. `JRaw.of_job` gives it from the job's own witnesses, `JRaw.of_pub` for some.
- `JRaw.jobSt`: the job's facts there (`JobMem.jobSt`) and what the table's end reads (`tabClG`); `JRaw.toT`: `TRaw`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **A `.drow` table's job after `IN_TASK`'s set, at the memory `md`** (its inline path's entry or `POOL`'s test): the
resize's and the copy's state at their memory `dJ` (`AState`, the runtime `σ`, the chunks' `Vec` `hc`, the chunks `cp`; `dst`
at `dp`, `DstOk`), for the context `tblCtx C tb` at the tasks' end; from `dJ` memory kept and changed only in the job's
words, the call's stack and `IN_TASK`; the job's words (`XWords`); `IN_TASK` `1`; R15 the task count. -/
structure JRaw (tb : Tbl) (K : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState)
    (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (md : MachineData) : Prop where
  a : AState rt S m K (tblCtx C tb σT dT) σ hc cp (chunksOf (tblCtx C tb σT dT).E) (chunksOf (tblCtx C tb σT dT).E) dJ
  dst : DstOk (tblCtx C tb σT dT) σ hc cp dp dJ
  kept : Kept dJ md.dmem
  same : SameOutside dJ md.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q ∨ InRange C.it 1 q)
  words : XWords C.F (chunksOf (tblCtx C tb σT dT).E) dp md.dmem
  it1 : WordAt md.dmem C.it 1 1
  r15 : reg md .r15 = BitVec.ofNat 64 ((C.Q tb).idx (C.Q tb).P 0)

end

end

public section

/-- A frame byte below `F + 96`, from `F + 128` to `F + 136` or from `F + 152` to `F + 168` is neither the job's words nor the
call's stack. -/
theorem slot_off_job {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat}
    (hon : o + n ≤ 96 ∨ (128 ≤ o ∧ o + n ≤ 136) ∨ (152 ≤ o ∧ o + n ≤ 168))
    (hq : InRange (slot F o) n q) : ¬ jobW F q ∧ ¬ callSt F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  rw [Sym.inRange_iff (by omega)] at hq
  unfold jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {K : BitVec 64 → Prop}

/-- **A table's job's facts at its inline path** (`JobSt tb`, at `MInline`'s memory), from the tasks' loop's end
(`MLoopEnd`: `LoopRt`, the tasks' words and entries, `TabGap`) carried through the resize and the copy (`AState`, `DstOk`), the
job's words (`MJobW`) and `IN_TASK`'s set (`MPubAt`): the frame's words by `AState.word`, the tasks' entries by `AState.fixed`
(their block was live at the loop's end, none of it the old buffer's), the parts by `AState.same` and `AState.blk`; a chunk is an
old one (a block of the entry, live at `σL`) or a new one (in the old buffer if it was live before). Also R15 the task count;
a byte in no live block (the frame's, the table's `RowSet` words', `IN_TASK`) in no row; and what the table's end reads
(`XClG`, its header `tb.H` above the `RowSet`, the chunks' `Vec` `hc` the resize's) and the parts' word at `F + 88`. -/
theorem JRaw.jobSt (hk : tb.kind = .drow) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData}
    {σL : RtState}
    {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) {σ : RtState} {hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} (r : JRaw tb K rt S C m σT dT σ hc cp dp dJ md) :
    JobSt S C m tb hv dp cp σ md ∧
      (∀ q, ¬ InLive σ q → OffRows .drow (tLayout tb C hv dp cp) q) ∧ ¬ InLive σ C.it ∧
      (∀ q, C.Hdr tb q → ¬ InLive σ q) ∧
      XClG C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it tb.H
        (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
        (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) md.dmem ∧
      WordAt md.dmem (slot C.F 88) 8 (C.Q tb).pp.toNat := by
  obtain ⟨hl, hle, hptr, hwn, hdone, g, hown, hit0, hwtls, hwsf, hwend, hwpp, hhdrM, -, -⟩ := hE
  have hF : FrameFit S C.F := h.frameFit
  have r' : JobMem tb K (jobW C.F) rt S C m σT dT σ hc cp dp dJ md := ⟨r.a, r.dst, r.kept, r.same, r.words, r.it1⟩
  have off : ∀ {o n : Nat}, o + n ≤ 96 → ∀ q, InRange (slot C.F o) n q → ¬ jobW C.F q ∧ ¬ callSt C.F S q := fun ho _ hq ↦
    slot_off_job hF (.inl ho) hq
  obtain ⟨J, offOf, itNL, hdrNL⟩ := r'.jobSt h (fun _ ↦ jobW_low hF) (off (by omega)) hl hle hptr hwn hdone g hown hit0 hhdrM
  exact ⟨J, by rw [← hk]; exact offOf, itNL, hdrNL, tabClG h r.a hl g hhdrM r.kept
    (fun q hlo hit ↦ r.same q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦
      h'.elim (fun h' ↦ hlo (callSt_low hF h')) hit) r.it1 J.la itNL hdrNL
    (r'.frameW h (by omega) (off (by omega)) hwtls) (r'.frameW h (by omega) (off (by omega)) hwsf)
    (r'.frameW h (by omega) (off (by omega)) hwend), r'.frameW h (by omega) (off (by omega)) (hwpp (fun e ↦ by rw [e] at hk; exact absurd hk (by decide)))⟩

/-- **The job after `IN_TASK`'s set** (`JRaw`), from `MPubAt`'s own job witnesses (`hA` to `hSs`); R15 through the job's state
of `MPubAt`'s `MJobW`. -/
theorem JRaw.of_job {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}
    (h : AppendCallPre rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT d0 m0 σL hv l) {st s : MachineState}
    {k : Nat} (hs : MPubAt k rt S m K (tblCtx C tb σT d0) st)
    (hA : AState rt S m K (tblCtx C tb σT d0) σ hc cp (chunksOf (tblCtx C tb σT d0).E) (chunksOf (tblCtx C tb σT d0).E) dJ)
    (hD : DstOk (tblCtx C tb σT d0) σ hc cp dp dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hXW : XWords C.F (chunksOf (tblCtx C tb σT d0).E) dp s.data.dmem)
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    JRaw tb K rt S C m σT d0 σ hc cp dp dJ st.data := by
  have hF : FrameFit S C.F := h.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have itLow : ¬ low C.F S C.it := fun hl' ↦
    (h.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))).2.2.2.1 (h.low_scr hl')
  obtain ⟨s', hj', -, -, -, -, -, hr15, -, -, hit1⟩ := hs
  obtain ⟨-, σ', hc', cp', dp', dJ', a', -, -, -, -, -, -, -, -, hr15J⟩ := hj'
  have hwn := hE.2.2.2.1
  have ws : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt s.data.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v :=
    fun {o _} ho hw' ↦ hw'.of_agree fun i hi ↦ hSs _ fun hin ↦ by
      have e : slot C.F o + BitVec.ofNat 64 i = C.it := eq_of_inRange_one hin
      exact itLow (e ▸ slot_range_low hF ho (inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)))
  exact
    { a := hA
      dst := hD
      kept := fun p hp ↦ hKs p (hKJ p hp)
      same := fun q hq ↦ (hSs q fun hin ↦ hq (.inr (.inr hin))).trans
        (hSJ q fun h' ↦ hq (h'.elim .inl fun h' ↦ .inr (.inl h')))
      words := ⟨ws (by omega) hXW.data, ws (by omega) hXW.dcap, ws (by omega) hXW.dptr, ws (by omega) hXW.dlen,
        ws (by omega) hXW.tasks, ws (by omega) hXW.dst⟩
      it1 := hit1
      r15 := hr15.trans (hr15J _ (a'.word hF (by omega) hwn)) }

/-- **The job after `IN_TASK`'s set** (`JRaw`), for the witnesses that `MPubAt` holds. -/
theorem JRaw.of_pub (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState}
    {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt tb K rt S C m σT d0 m0 σL hv l) {st : MachineState} {k : Nat}
    (hs : MPubAt k rt S m K (tblCtx C tb σT d0) st) : ∃ σ hc cp dp dJ, JRaw tb K rt S C m σT d0 σ hc cp dp dJ st.data := by
  obtain ⟨s, hj, -, -, -, -, -, -, hKs, hSs, -⟩ := id hs
  obtain ⟨-, σ, hc, cp, dp, dJ, hA, hD, hKJ, hSJ, hXW, -⟩ := hj
  exact ⟨σ, hc, cp, dp, dJ, JRaw.of_job h hE hs hA hD hKJ hSJ hXW hKs hSs⟩

/-- **The job for the frees** (`TRaw`): `JRaw` and its job's facts (`JRaw.jobSt`); the job's head writes `jobW`, in `tJobW`. -/
theorem JRaw.toT (hk : tb.kind = .drow) (h : AppendCallPre rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {ln : Nat → BitVec 64 × Nat} (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) {σ : RtState}
    {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData}
    (r : JRaw tb K rt S C m σT dT σ hc cp dp dJ md) : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md := by
  obtain ⟨J, offOf, itNL, hdrNL, -, -⟩ := r.jobSt hk h hE
  exact ⟨r.a, r.dst, r.kept, fun q hq ↦ r.same q fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inl (.inl h'))) .inr), r.words, r.it1, J,
    by rw [hk]; exact offOf, itNL, hdrNL⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.slot_off_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JRaw.jobSt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JRaw.of_job
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JRaw.of_pub
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JRaw.toT
