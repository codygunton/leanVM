module

public import ProverX64V3Clmul.Ntt.Replicate.FnLock
public import ProverX64V3Clmul.Ntt.Replicate.FnJob
public import ProverX64V3Clmul.Ntt.Replicate.FnOpen
import ProverAsm.Heavy

/-!
# `replicate`'s dispatch (x86-64)

`pool_dispatch`: from the store that opens the dispatch (95, `AtOpen`) to the end of the site's wait (127, `AtWait`)
under the pool's
dispatches (`TaskDrains`, `repl_dispatch`), the window up to `drain`'s call by its check (`open_check`), the
wait by
`repl_quiet`. `RInv.drain` carries the run's invariant across it; a worker may start late, so the workers' array is as
`Woken` says.
`repl_jobOk`: the job's bytes are mapped, off the pool and its threads, off the runtime and off `drain`'s stack.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads replStack)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of)

/-! ## The run's invariant across the dispatch -/

public section

variable [Kraken.Labels] {rt : Runtime} {X : RX}

/-- **Across a dispatch**, from the runtime at `σ1` with the entry's lines to `σ'` with `lines'`. -/
theorem RInv.drain {σ1 σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hi : RInv rt X σ1 X.sc.lines m.dmem)
    (hstep : RtStep rt X.T X.sc.tbs X.sc.off σ1 X.sc.lines σ' lines' m m')
    (hnl : NewLiveIn σ1 σ' X.T X.sc.lines lines' []) (hk : KeptOff (RtMem σ1 X.T X.sc.lines m.dmem) m.dmem m'.dmem)
    (hh : HoleKept m m') (hw : Woken X.T X.wp σ1.thr m.dmem m'.dmem)
    (hsame : ∀ q, ¬ X.Chg q → m'.dmem.get? q = m.dmem.get? q)
    (hids : WorkerIdsSet X.T X.wp X.sc.tbs m.dmem → WorkerIdsSet X.T X.wp X.sc.tbs m'.dmem) : RInv rt X σ' lines' m'.dmem := by
  obtain ⟨hrt, htls, hnewl, hlive, hown, hnewlive, hthr⟩ := hstep
  refine ⟨fun q hn hq ↦ hk q (fun hr ↦ hn (hi.loose hr)) (hi.kept q hn hq), fun q hq ↦ (hsame q hq).trans
      (hi.same q hq), hrt,
    fun b hb hnb ↦ hlive b (hi.live b hb hnb) hnb, fun q ho ↦ hi.loose (hown q ho), htls,
    fun i hi' q hq ↦ hi.loose (hnewl i hi' q hq), fun b hb hnb q hq ↦ ?_, fun b hb hc ↦ ?_,
    ⟨hthr.1.trans hi.threads.1, hthr.2.trans hi.threads.2⟩, fun p hp hn ↦ hh p hp (hi.hole p hp hn), fun hT ↦ ?_,
    hids hi.ids⟩
  · by_cases hb1 : b ∈ σ1.live
    · exact hi.newLive b hb1 hnb q hq
    · exact hi.loose (hnewlive b hb hb1 q hq)
  · by_cases hb1 : b ∈ σ1.live
    · rcases hi.newIn b hb1 hc with hx | hx
      · cases hx
      · exact hnl b hb (.inr hx)
    · exact hnl b hb (.inl hb1)
  · rw [hi.threads.2] at hw
    exact (hi.woken hT).trans hw

namespace RX.Pre

omit [Kraken.Labels] in
/-- **The captures are in the frame**, from `fb + 16`. -/
theorem reads_frame (hFnw : X.fb.toNat + 184 ≤ 2 ^ 64) {r : BitVec 64 × Nat} (hr : r ∈ Replicate.reads X.env X.cap) :
    X.fb.toNat + 16 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ X.fb.toNat + 176 := by
  have key : ∀ (o n : Nat), 16 ≤ o → o + n ≤ 176 → X.fb.toNat + 16 ≤ (X.fb + BitVec.ofNat 64 o).toNat ∧
      (X.fb + BitVec.ofNat 64 o).toNat + n ≤ X.fb.toNat + 176 := fun o n h1 h2 ↦ by
    rw [toNat_add (by omega)]; omega
  simp only [Replicate.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 48 8 (by decide) (by decide)
  · exact key 88 40 (by decide) (by decide)
  · exact key 64 8 (by decide) (by decide)
  · exact key 23 1 (by decide) (by decide)
  · exact key 56 8 (by decide) (by decide)
  · exact key 72 8 (by decide) (by decide)
  · exact key 80 8 (by decide) (by decide)

/-- **A byte of the job** is the frame's, from `fb + 16`, or an argument's. -/
theorem job_byte (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : replJ X.env X.cap q) :
    (scratchRet X.m0 X.S q ∧ X.fb.toNat + 16 ≤ q.toNat) ∨ ∃ r ∈ X.rs, InRange r.1 r.2 q := by
  obtain ⟨-, -, -, -, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  rcases hq with ⟨r, hr, hq⟩ | hq | ⟨hip, hq⟩
  · have hrf := reads_frame hFnw hr
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    exact .inl ⟨h.fb_scratchRet hS (by rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]; omega), by omega⟩
  · rw [h.capWin] at hq
    exact .inr ⟨_, win_mem, hq⟩
  · have hz : reg X.m0 .rdx ≠ 0 := fun hz ↦ by
      have : X.cap.inPlace = true := decide_eq_true hz
      rw [this] at hip; cases hip
    have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
    have hL : X.msgW.length = X.L := (h.msg hz).2
    refine .inr ⟨_, msg_mem hz, ?_⟩
    rw [hm'] at hq
    show InRange (reg X.m0 .rdx) (8 * X.msgW.length) q
    rw [hL]
    exact hq

/-- **A byte of the job is none of the pool's**, off the GOT, and none that the runtime may change but the unmapped. -/
theorem job_free (h : X.Pre rt) (hS : 176 ≤ X.S) {q : BitVec 64} (hq : replJ X.env X.cap q) :
    ¬ X.PB q ∧ GotApart q 1 ∧ ¬ X.σ.own q ∧ ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q := by
  rcases h.job_byte hS hq with ⟨hs, -⟩ | ⟨r, hr, hq⟩
  · refine ⟨fun hb ↦ (h.preads hb).1 hs, fun l hl i hi hin ↦ ?_, h.rtPre.2.2.2.1 q hs, fun s hs' hqs ↦ h.sh.scr q
        ⟨s, hs', hqs⟩ hs⟩
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin] at hs
    exact h.rtPre.2.2.2.2.2 l hl i hi hs
  · obtain ⟨-, h2, h3⟩ := h.region_byte hr hq
    exact ⟨fun hb ↦ (h.preads hb).2.2.2 ⟨r, List.mem_append_right _ hr, hq⟩, h3, h2, fun s hs hqs ↦
        h.region_sc hr hs hq hqs⟩

/-- **The words that only the threads' code reads are none that the run may change.** -/
theorem ro_not_chg (h : X.Pre rt) (hT : 2 ≤ X.T) {q : BitVec 64} (hq : ThreadRo q) : ¬ X.Chg q := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h.shared.2.2.2.2.1 hT q hq
  obtain ⟨n1, n2⟩ := (h.ready.2.2.2.1 hT).2.2 q hq
  have hm := (h.shared.2.2.2.2.2 hT).1 q (.inr hq)
  rintro ((hx | hx | hx | ⟨-, hx⟩) | hx | ⟨-, hx | ⟨i, -, hi, hx⟩⟩)
  · exact h1 (Trace.scratchRet_of_scratch hx)
  · exact h.sh.itRo hT (hx ▸ hq)
  · exact absurd (h5 _ win_mem hx) List.not_mem_nil
  · exact n1 ⟨hT, .inl hx⟩
  · exact not_rt h2 hm (fun s hs hqs ↦ h4 ⟨s, hs, hqs⟩) hx
  · exact n2 hx
  · exact n1 ⟨hT, .inr (.inl (RX.Pre.entry_arr hi hx))⟩

end RX.Pre

/-- A byte that is not the entry runtime's and in no scratch is off the runtime along the run. -/
theorem RInv.offRt {σc : RtState} {d : DataMem} (hi : RInv rt X σc X.sc.lines d) {q : BitVec 64} (h1 : ¬ X.σ.own q)
    (h2 : (X.m0.dmem.get? q).isSome) (h3 : GotApart q 1) (h4 : ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q) :
    OffRt σc X.T X.sc.tbs X.sc.off X.sc.lines q :=
  ⟨fun ho ↦ RX.Pre.not_rt h1 h2 h4 (hi.own q ho), h3, fun _ hi' hin ↦
    hin.elim (fun hc ↦ h4 _ (RX.Pre.cell_mem hi') hc) fun hl ↦ h4 _ (RX.Pre.line_mem hi') hl⟩

/-- The dispatcher's `WORKER_ID` is no byte that a claim writes or reads. -/
theorem RX.Pre.cell_off (h : X.Pre rt) (hS : 176 ≤ X.S) {i : Nat} (hi : i < 8) (hR : 0 < X.R) :
    ¬ InRange X.cap.dst X.cap.winBytes (X.cell + BitVec.ofNat 64 i) ∧ ¬ replR X.env X.cap
        (X.cell + BitVec.ofNat 64 i) := by
  have hr : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem (X.cell + BitVec.ofNat 64 i) :=
    .inr (.inr (.inr (.inl (inRange_add_lt hi))))
  have hnJ : ¬ replJ X.env X.cap (X.cell + BitVec.ofNat 64 i) := fun hj ↦ (h.job_free hS hj).1 (.inl hr)
  refine ⟨fun hw ↦ hnJ (.inr (.inl hw)), ?_⟩
  rintro (hq | hq | hq)
  · exact hnJ (.inl hq)
  · obtain ⟨j, hj, he⟩ := eq_add_of_inRange' hq
    exact (h.reads hr).2.2.1 "memcpy" (by simp [runtimeSyms]) j hj (by rw [he]; exact inRange_self' _)
  · by_cases hz : reg X.m0 .rdx = 0
    · refine hnJ (.inr (.inl ?_))
      have hm : X.cap.msg = X.cap.dst := by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]
      rw [hm] at hq
      have : 8 * X.cap.msgLen ≤ X.cap.winBytes := by
        show 8 * X.L ≤ 8 * (X.R * X.L)
        have := Nat.le_mul_of_pos_left X.L hR; omega
      exact Nat.lt_of_lt_of_le hq this
    · exact hnJ (.inr (.inr ⟨decide_eq_false hz, hq⟩))

end

/-! ## The job at the dispatch -/

public section

variable [Host] {rt : Runtime} {X : RX}

/-- **The job's invariant** at the dispatch. -/
theorem Pub.replInv (h : X.Pre rt) (hS : 176 ≤ X.S) (hR : 0 < X.R) {σ1 : RtState} {d : DataMem} (hP : Pub rt X σ1 d) :
    ReplInv X.env X.cap X.B d := by
  obtain ⟨-, -, -, -, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  refine ⟨hP.frame.cap, hR, fun i hi ↦ hP.inv.wr_some h (.inr (.inr (.inl ?_))), by rw [h.capWin]; exact h.winNw, ?_,
    fun k' hk' ↦ ?_, fun r hr ↦ ?_, fun i hi ↦ (h.region_byte RX.Pre.win_mem ?_).2.2⟩
  · rw [← h.capWin]
    exact inRange_add_lt hi
  · by_cases hz : reg X.m0 .rdx = 0
    · exact .inl ⟨decide_eq_true hz, by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]⟩
    · right
      have hm' : X.cap.msg = reg X.m0 .rdx := by show X.msgA = _; unfold RX.msgA; rw [ite_eq_right hz]
      have hL : X.msgW.length = X.L := (h.msg hz).2
      have ha := h.msg_apart hz
      have hnw := (h.regions.1 _ (RX.Pre.msg_mem hz)).1.1
      rw [hL] at ha hnw
      refine ⟨decide_eq_false hz, by rw [hm']; exact hnw, ?_⟩
      rw [hm', h.capWin]
      unfold Apart at ha
      show (reg X.m0 .rdx).toNat + 8 * X.L ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ (reg X.m0 .rdx).toNat
      omega
  · have hms := msg_same h hR (n := 0) (Nat.zero_le _) hP.inv (fun q hq ↦ (hP.win q hq).trans rfl) hk'
    rw [show X.cap.msg = X.msgA from rfl, hms]
    show X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k') = some ((X.m0.dmem.get? (X.msgA + BitVec.ofNat 64 k')).getD 0)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.msg_geo hR).1 k' hk')
    rw [hv]
    rfl
  · have hrf := RX.Pre.reads_frame hFnw hr
    rw [h.capWin]
    have hwf' : X.w.toNat + X.winB ≤ X.fb.toNat ∨ X.fb.toNat + 184 ≤ X.w.toNat := win_fb h hS
    show r.1.toNat + r.2 ≤ X.w.toNat ∨ X.w.toNat + X.winB ≤ r.1.toNat
    omega
  · show InRange X.w X.winB _
    rw [← h.capWin]
    exact inRange_add_lt hi

/-- **The job's bytes at the dispatch** (`JobOk`), with `md` the sequential view of the call of `drain`. -/
theorem repl_jobOk (h : X.Pre rt) (hT : 2 ≤ X.T) (hR : 0 < X.R) {σ1 : RtState} {md : MachineData}
    {Sd : Nat} (hSd : Sd + drainFrame + 176 ≤ X.S) (hrsp : rspOf md = X.fb) (hP : Pub rt X σ1 md.dmem)
    (L : CallSince X.T X.pool X.wp [] X.σ X.sc.lines X.m0.dmem σ1 X.sc.lines md.dmem)
    {slot priv : BitVec 64 → Prop} (A : SiteOn X.m0 md X.S Sd X.pool slot priv) (hslot : ∀ q, ¬ slot q)
        (hpriv : ∀ q, ¬ priv q)
    (stop : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) :
    JobOk (dispOf rt Sd X.T X.sc.tbs X.sc.off (replJob X.env X.cap) X.cell σ1 X.sc.lines 0 md slot priv stop stk mem)
      (replJ X.env X.cap) (fun _ ↦ replR X.env X.cap) (regionsW (taskReg X.cap) (ntask X.cap)) := by
  have hS : 176 ≤ X.S := by omega
  obtain ⟨hfb, h1, h2, -, hFnw⟩ := h.geo hS
  unfold NoWrap at hFnw
  have hS1 := h.stackOk.1
  have hinv := hP.replInv h hS hR
  have hw : NoWrap X.cap.dst X.cap.winBytes := by rw [h.capWin]; exact h.winNw
  have hm0 : ∀ q, replJ X.env X.cap q → (X.m0.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq | ⟨-, hq⟩
    · rcases h.job_byte hS (.inl hq) with ⟨hs, -⟩ | ⟨r, hr, hq'⟩
      · exact mapped_at h.stackOk.2.2 hs
      · exact absurd hq' fun hq' ↦ by
          obtain ⟨r', hr', hq⟩ := hq
          have hrf := RX.Pre.reads_frame hFnw hr'
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
          exact (h.region_byte hr hq').1 (h.fb_scratchRet hS (by rw [ProverX64V3Clmul.Runtime.inRange_iff hFnw]; omega))
    · rw [h.capWin] at hq
      exact mapped_at h.winMapped hq
    · exact mapped_at (h.msg_geo hR).1 hq
  have hmap : ∀ q, replJ X.env X.cap q → (md.dmem.get? q).isSome := fun q hq ↦
    let ⟨_, _, h3, h4⟩ := h.job_free hS hq
    hP.inv.kept q (RX.Pre.not_rt h3 (hm0 q hq) h4) (hm0 q hq)
  refine ⟨hmap, fun q hq ↦ ?_, fun _ q _ hq ↦ ?_, fun c q _ hq ↦ ?_⟩
  · obtain ⟨n1, n2, n3, n4⟩ := h.job_free hS hq
    obtain ⟨a1, a2⟩ := free_byte (job := replJob X.env X.cap) (S' := Sd)
      (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (stop := stop) hT h.entryOk L A.rdi n1 n2 (hpriv q)
    refine ⟨fun hs ↦ ?_, a2, a1, hP.inv.offRt n3 (hm0 q hq) n2 n4⟩
    have hs' : scratchRet md (Sd + drainFrame) q := Trace.scratchRet_of_scratch hs
    rcases h.job_byte hS hq with ⟨-, hge⟩ | ⟨r, hr, hq'⟩
    · have hfsd : (X.fb - BitVec.ofNat 64 (Sd + drainFrame)).toNat = X.fb.toNat - (Sd + drainFrame) :=
          toNat_sub_of (by omega)
      unfold scratchRet at hs'
      rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfsd]; omega), hfsd] at hs'
      omega
    · exact (h.region_byte hr hq').1 (A.sub q hs')
  · rcases hq with hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inr ⟨"memcpy", by simp, hq⟩
    · by_cases hz : reg X.m0 .rdx = 0
      · refine .inl (.inr (.inl ?_))
        have hm : X.cap.msg = X.cap.dst := by show X.msgA = X.w; unfold RX.msgA RX.w; rw [ite_eq_left hz]
        rw [hm] at hq
        have : 8 * X.cap.msgLen ≤ X.cap.winBytes := by
          show 8 * X.L ≤ 8 * (X.R * X.L)
          have := Nat.le_mul_of_pos_left X.L hR; omega
        exact Nat.lt_of_lt_of_le hq this
      · exact .inl (.inr (.inr ⟨decide_eq_false hz, hq⟩))
  · obtain ⟨t, -, -, ht, hr⟩ := hq
    have hin := taskReg_win ht hR hw hr
    have hJ : replJ X.env X.cap q := .inr (.inl hin)
    obtain ⟨n1, n2, -, -⟩ := h.job_free hS hJ
    rw [h.capWin] at hin
    have hin' : InRange (winRegion X.w X.numNtts X.held).1 (winRegion X.w X.numNtts X.held).2 q := hin
    refine ⟨hJ, free_write (rt := rt) (S' := Sd) (σ := σ1) (sc := X.sc) (md := md)
      (job := replJob X.env X.cap) (lines := X.sc.lines) (c0 := 0) (stk := stk) (mem := mem)
      (slot := slot) (priv := priv) (stop := stop) n1 n2
      (fun hv ↦ (h.sh.vt q hv).2.2.1 ⟨_, List.mem_append_right _ RX.Pre.win_mem, hin'⟩) (fun hr ↦ ?_) (hslot q)
      fun hro ↦ absurd ((h.shared.2.2.2.2.1 hT q hro).2.2.2.2 _ RX.Pre.win_mem hin') List.not_mem_nil⟩
    rw [hrsp] at hr
    exact (h.region_byte RX.Pre.win_mem hin').1 (h.fb_scratchRet hS (by unfold InRange at hr ⊢; omega))

end

#guard_axioms RInv.drain
#guard_axioms Pub.replInv
#guard_axioms repl_jobOk

end ProverX64V3Clmul.Ntt.ReplicateFn
