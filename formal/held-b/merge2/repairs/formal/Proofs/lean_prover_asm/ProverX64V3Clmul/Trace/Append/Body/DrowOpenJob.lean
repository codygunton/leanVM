module

public import ProverX64V3Clmul.Trace.Append.Body.DrowOpening
public import ProverX64V3Clmul.Trace.Append.Body.JobDispatch
public import ProverX64V3Clmul.Trace.Append.Body.DrowRelease
public import ProverX64V3Clmul.Trace.Append.Body.XRelSel

/-!
# A `.drow` table's opening with its job (x86-64)

`AtDOpen.openJob`: from the opening `o` (`AtDOpen`), with `MPubAt`'s own job witnesses destructured once (the runtime `σ`,
the chunks `cp`, `dst` at `dp`), the `Opening` at the view `P.view K0 C Sd o` (`drow_opening`) and the job's `JobOk` and
invariant there (`job_viewJob`), for the tasks' loop's lines `l`. `dview_agree`, `dview_st`: the view's memory against
`POOL`'s test. `dopen_poison`, `dopen_resultFree`: the lock's poison byte and the result mutex at the opening, from the
loop's start.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The view's memory is `POOL`'s test's** off the `Pool`'s memory and the frame's stack, and on the job's words from
`F + 56` to `F + 152` (`job_viewJob`'s `hag`). -/
theorem dview_agree (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (K0 : Nat) {σT : RtState} {d0 : DataMem}
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {n : Nat} {mL : MachineData}
    {o : MachineState} (hd : mL.dmem = st.data.dmem) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false)
    (x : OpenG C 24 D.t n mL o.data) :
    ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ InRange (slot C.F 56) 96 q) →
      (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hjob := (dview_mem_facts hX (Sw := Sw) (Sd := Sd) h hT K0 hs hd hrspL hdfL x).2.2.2.2.2
  intro q hpm hq
  rcases hq with hl | hq
  · have hw : ¬ WinW C.p q := fun hw ↦ hpm ⟨hT, .inl (WinW.pool hw).1⟩
    rw [dview_mem, Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))]
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
    refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
    rcases hx with hx | hx | hx
    · exact hpm ⟨hT, .inl (xlockIn hx)⟩
    · exact hl (slot_range_low hF (by omega) hx)
    · exact hw hx.win
  · exact hjob q hq

/-- **The view's memory is `POOL`'s test's** but for the `Pool`, the return slot at `F - 8` and the guard's word at
`F + 24`: the lock and the window write the `Pool`, the guard `F + 24`, the call `F - 8`. -/
theorem dview_st (K0 : Nat) {st : MachineState} {n : Nat} {mL : MachineData} {o : MachineState}
    (hd : mL.dmem = st.data.dmem) (x : OpenG C 24 D.t n mL o.data) :
    ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
      (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  intro q hp hr hg
  have hw : ¬ WinW C.p q := fun hw ↦ hp (WinW.pool hw).1
  rw [dview_mem, Open.put_off hr]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
  refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
  rcases hx with hx | hx | hx
  · exact hp (xlockIn hx)
  · exact hg hx
  · exact hw hx.win

/-- **`GLOBAL_PANIC_COUNT` at the table's `POOL` test** is the entry's `0` (`NoPanic`): a static, kept by the job's state
(`MJobW.keepK`) and `IN_TASK`'s set. -/
theorem DPool.gpc {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem}
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) :
    WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hpe := (append_call_pre hP).pub D.t
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnp⟩ := (h.pool hT).pool
  obtain ⟨s, hj, -, -, -, -, -, -, -, hso, -⟩ := hs.2.2.2
  refine (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0).of_agree fun i hi ↦ ?_
  have hst : Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := .inr (.inr (inRange_off0 hi (by decide)))
  have hfx := hP.fixed _ (.inl (CallG.fixed_of (.inr (.inl hst))))
  have hlo : ¬ low C.F S (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
  have hK : tabKr D.t C m (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := ⟨hpe.pubK _ (.inl hst), fun hin ↦ by
    have e := eq_of_inRange_one hin
    exact hP.pub.itStatics (e ▸ hst)⟩
  exact (hso _ hK.2).trans (MJobW.keepK hj hF hlo hK)

/-- **A table's opening with its job** (`xor_opening`'s for the table): from `AtDOpen`, for `MPubAt`'s own job
witnesses (`σ`, `hv`, `cp`, `dp`; `JRaw` at `POOL`'s test) and the loop's lines `l`, the `Opening` at the view
`P.view K0 C Sd o`, the job's `JobOk` and its claims' invariant there; and what the release reads at the view: RSP, R13, RBP,
the guard's word, and the bytes it tests (`XVals`) when the result mutex is free at the opening. -/
theorem AtDOpen.openJob (hX : P.Ok) {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtDOpen P K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l ∧ DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st ∧
      JRaw D.t (tabKr D.t C m) rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (P.view K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWayNew rt C m σ l (P.view K0 C Sd o.data).dmem ∧
      rspOf (P.view K0 C Sd o.data) = C.F - 8#64 ∧ reg (P.view K0 C Sd o.data) .r13 = C.p ∧
      reg (P.view K0 C Sd o.data) .rbp = 0 ∧
      WordAt (P.view K0 C Sd o.data).dmem (slot C.F 24) 8 (C.p + BitVec.ofNat 64 536).toNat ∧
      (ResultFree C o.data.dmem → XVals C.p (P.view K0 C Sd o.data).dmem) ∧
      Opening rt S Sd C D.t (slot C.F 96) (tLayout D.t C hv dp cp).n m σ l o (P.view K0 C Sd o.data)
        (xwaitCtx C.p (P.view K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + P.oWait + 18))
        (fun st ↦ ∃ r, Open.Pos ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head
          60 r st)
        (Quiet.Inv (xwaitCtx C.p (P.view K0 C Sd o.data)) (K0 + P.oWait) P.waitTable) (fun _ ↦ False) ∧
      (∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off (appendJob .drow (slot C.F 96) (Tbl.vt D.t) (tLayout D.t C hv dp cp).n)
        C.cell σ l 0 (P.view K0 C Sd o.data) (xwaitCtx C.p (P.view K0 C Sd o.data)).Slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
        ((tLayout D.t C hv dp cp).J .drow) (fun _ ↦ (tLayout D.t C hv dp cp).Reads .drow)
        (appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n)) ∧
      ∀ c d, ClaimOf C.T (tLayout D.t C hv dp cp).n c →
        (∀ q, (tLayout D.t C hv dp cp).Reads .drow q ∨
          appendW .drow cp (tLayout D.t C hv dp cp).pos (tLayout D.t C hv dp cp).len (tLayout D.t C hv dp cp).n c q →
            d.get? q = (P.view K0 C Sd o.data).dmem.get? q) →
        (∀ q, (tLayout D.t C hv dp cp).J .drow q → (d.get? q).isSome) → AppendInv .drow (tLayout D.t C hv dp cp) d := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, hrspL, hdfL, hpc, h2, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  -- `MPubAt`'s own job witnesses, once.
  obtain ⟨s, hj, -, -, -, -, -, -, hKs, hSs, -⟩ := hs.2.2.2
  obtain ⟨-, σ, hc, cp, dp, dJ, hA, hD, hKJ, hSJ, hXW, -⟩ := hj
  have r := JRaw.of_job h.toAppendCallPre hE hs.2.2.2 hA hD hKJ hSJ hXW hKs hSs
  have O := drow_opening hX (Sw := Sw) h hcode hbud hE hs hd hrspL hdfL hpc h2 x hA hKJ hSJ hKs hSs
  obtain ⟨hK, w, hpw, -⟩ := dview_mem_facts hX (Sw := Sw) (Sd := Sd) h hT K0 hs hd hrspL hdfL x
  obtain ⟨hrsp, -, hr13, -, hrbp, -⟩ := dview_regs hX (C := C) (Sd := Sd) K0 x hdfL
  have hag := dview_agree hX (Sw := Sw) (Sd := Sd) h hT K0 hs hd hrspL hdfL x
  have J := job_viewJob h hT hE.jobLoop hA hD (r.jobSt hX.tab.kind h.toAppendCallPre hE).1 hK
    (fun q hp hq ↦ hag q hp (hq.imp_right (JobFr.wide56 h.toAppendCallPre.frameFit))) hrsp O
  rw [hX.tab.kind] at J
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hmem := dview_mem (P := P) (C := C) (Sd := Sd) K0 o.data
  -- The guard's word: the window's, off the return slot.
  have hguard : WordAt (P.view K0 C Sd o.data).dmem (slot C.F 24) 8 (C.p + BitVec.ofNat 64 536).toNat :=
    w.guard.of_agree fun i hi ↦ by
      have hq : InRange (slot C.F 24) 8 (slot C.F 24 + BitVec.ofNat 64 i) := inRange_ofLt hi
      rw [hmem]
      refine Open.put_off fun hr ↦ ?_
      have := hF.lo
      have := hF.hi
      unfold InRange at hr hq
      simp only [slot] at hr hq
      bv_omega
  -- The tested bytes at the view: the lock the window's; the mutex and the payload the opening's; `GLOBAL_PANIC_COUNT`
  -- `POOL`'s test's, the entry's.
  have hvals : ResultFree C o.data.dmem → XVals C.p (P.view K0 C Sd o.data).dmem := fun hrf ↦ by
    have hrW : ResultFree C (xmW C o.data).dmem := hrf.of_agree fun q hq ↦ by
      show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
      rw [Open.put_off fun h1 ↦ by unfold InRange at h1 hq; bv_omega,
        Open.put_off fun h0 ↦ by unfold InRange poolEntry at h0; unfold InRange at hq; bv_omega]
    refine ⟨hpw (by decide) (w.lock : WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 536) 4 1),
      hpw (by decide) hrW.mutex, hpw (by decide) hrW.payload, (DPool.gpc h hT hs).of_agree fun i hi ↦ ?_⟩
    have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      inRange_off0 hi (by decide)
    have hfx := h.toAppendCallPre.fixed _ (.inl (CallG.fixed_of (.inr (.inl (.inr (.inr hq))))))
    exact hag _ (fun hp ↦ ((h.pool hT).statics _ hp).2 hq) (.inl fun hl ↦ hfx.2.2.2.1 (h.toAppendCallPre.low_scr hl))
  exact ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hK, dview_st (Sd := Sd) K0 hd x, O.way,
    hrsp, hr13, hrbp, hguard, hvals, O, J⟩

end


section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The dispatch lock's poison byte `0` at the opening** from the dispatch lock free at its loop's start `m0`: the
`Pool`'s bytes at `POOL`'s test are `m0`'s (`DPool.pool`), and the lock, the guard and the window (`OpenG`) do not write
`p + 540`. -/
theorem dopen_poison (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {n : Nat} {mL o : MachineData}
    (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 24 D.t n mL o) (hlf : LockFree C m0.dmem) : WordAt o.dmem (C.p + BitVec.ofNat 64 540) 1 0 :=
  hlf.poison.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    have hq : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 540) := by
      unfold InRange ProverAsm.Runtime.poolBytes
      bv_omega
    have e := DPool.pool h hT hE hs _ hq
    refine (x.same _ fun hx ↦ ?_).trans (by rw [hd]; exact e.1)
    rcases hx with hx | hx | hx
    · unfold InRange poolDispatchLock at hx
      bv_omega
    · exact e.2.2 (slot_range_low h.toAppendCallPre.frameFit (by omega) hx)
    · unfold WinP InRange poolCounter poolExited poolJob at hx
      bv_omega

/-- **The result mutex free at the opening** from its loop's start `m0`: the `Pool`'s bytes at `POOL`'s test are `m0`'s
(`DPool.pool`), and the lock, the guard and the window (`OpenG`) do not write `p + 544` to `p + 560`. -/
theorem dopen_resultFree (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {n : Nat} {mL o : MachineData}
    (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 24 D.t n mL o) (hr : ResultFree C m0.dmem) : ResultFree C o.dmem :=
  hr.of_agree fun q hq ↦ by
    have hp : InRange C.p ProverAsm.Runtime.poolBytes q :=
      BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)
    have e := DPool.pool h hT hE hs q hp
    refine (x.same q fun hx ↦ ?_).trans (by rw [hd]; exact e.1)
    rcases hx with hx | hx | hx
    · unfold InRange at hx hq
      unfold poolDispatchLock at hx
      bv_omega
    · exact e.2.2 (slot_range_low h.toAppendCallPre.frameFit (by omega) hx)
    · unfold WinP InRange poolCounter poolExited poolJob at hx
      unfold InRange at hq
      bv_omega

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dview_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dview_st
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DPool.gpc
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtDOpen.openJob
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dopen_poison
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dopen_resultFree
