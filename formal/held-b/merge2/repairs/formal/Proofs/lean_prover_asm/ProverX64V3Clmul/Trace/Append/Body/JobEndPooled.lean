module

public import ProverX64V3Clmul.Trace.Append.Body.JobPooled
public import ProverX64V3Clmul.Trace.Append.Body.TabFrees

/-!
# A table's rows done by its pooled dispatch (x86-64)

`jobDone_pooled`: after the release, the pool contract's `DrainEnd` from the view of `drain`'s call gives `JobDone`, the same state as the
inline path (`jobDone_inline`), for any table: what the contract leaves unstated (`drain`'s stack, the counter and the counts, `LateFree`,
the runtime's memory at the view) is none of the bytes that `JobDone` speaks of.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {K : BitVec 64 → Prop}
  {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr}
  {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} {ln : Nat → BitVec 64 × Nat}
  {job : Job} {pr : Reg64}

/-- **A table's rows done by its pooled dispatch**: from the view `mv` of `drain`'s call, whose memory is the job's but for the `Pool`, the
return slot at `F - 8` and the guard's `gn` bytes at `F + gs`, through `DrainEnd` to `dout` (the runtime `σ2`, the lines `l2`) and the
release to `d`. The frame's words are kept but the guard's. -/
theorem jobDone_pooled (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {mv : MachineData} {gs gn : Nat} (hg : gs + gn ≤ 168)
    (hKv : Kept md.dmem mv.dmem)
    (hsv : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F gs) gn q →
      mv.dmem.get? q = md.dmem.get? q)
    (hway : PoolWayNew rt C m σ ln mv.dmem) (hrsp : rspOf mv = C.F - 8#64) (hrdi : reg mv .rdi = C.p)
    (hjob : job.tasks = (tLayout tb C hv dp cp).n) {dout : DataMem} {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat}
    (hD : DrainEnd Sd C.T job 0 (appendEff tb.kind cp (tLayout tb C hv dp cp).bytes (tLayout tb C hv dp cp).pos
      (tLayout tb C hv dp cp).len (tLayout tb C hv dp cp).n) (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off ln mv
      { mv with dmem := dout } σ2 l2)
    (hwk : Woken C.T C.wp σ.thr mv.dmem dout) {d : MachineData} (hR : XRelL pr C.p C.F dout d) :
    JobDone tb rt S C m ln σ md hv cp dp (fun o ↦ o + 8 ≤ 168 ∧ (o + 8 ≤ gs ∨ gs + gn ≤ o)) mv.dmem d.dmem σ2 l2 := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have la := r.job.la
  have hcon := (tabCtxK rfl (by cases tb <;> decide) (by cases tb <;> decide) hP r.job).hc
  obtain ⟨hrt2, -, hlines2, hlive2, hown2, hnew2, hthr⟩ := hD.step
  have hkept := hD.saved.2
  -- A mapped byte that the runtime does not own and that is in no line is not the runtime's memory at the view.
  have nrt : ∀ {q}, (md.dmem.get? q).isSome → ¬ σ.own q →
      (∀ i < C.T, ¬ InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q) → ¬ RtMem σ C.T ln mv.dmem q := by
    rintro q hm ho hl (h1 | h1 | ⟨i, hi, h1⟩)
    · exact ho h1
    · exact isSome_not_isNone (hKv q hm) h1
    · exact hl i hi h1
  have lowRt : ∀ {q}, low C.F S q → ¬ RtMem σ C.T ln mv.dmem q := fun {q} hq ↦
    nrt (r.job.lowOk q hq).1 (r.a.rs.lowOk q hq).2.1 (r.offLine h hE (r.job.lowOk q hq).2 hT)
  have mapO : ∀ {q}, (md.dmem.get? q).isSome → ¬ RtMem σ C.T ln mv.dmem q → (d.dmem.get? q).isSome := fun {q} hm hr ↦
    hR.kept q (hkept q hr (hKv q hm))
  have relP : ∀ q, (InRange (C.p + BitVec.ofNat 64 536) 4 q ∨ InRange (C.p + BitVec.ofNat 64 544) 4 q ∨
      InRange (C.p + BitVec.ofNat 64 552) 8 q) → InRange C.p ProverAsm.Runtime.poolBytes q := by
    intro q hq
    rcases hq with hq | hq | hq <;> exact BarFix.sub hq (by unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  -- A byte of the frame's stack: off the pool and what its threads may write.
  have lowP : ∀ {q}, low C.F S q → ¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q := fun {q} hq ↦
    have key := fun hpb ↦ (E.shared.2.2.2.1 q hpb).1 (hP.low_scr hq)
    ⟨fun hp ↦ key (poolBytes_of hT (.inl hp)), fun hl ↦ key (poolBytes_of hT (.inr hl))⟩
  have hthr' := hway.since.threads.2
  -- Off the frame: the view's memory is the job's, and the rows are done over it.
  have viewO : ∀ {q}, ¬ PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q → mv.dmem.get? q = md.dmem.get? q := fun {q} hp hlo ↦
    hsv q (fun hq ↦ hp ⟨hT, .inl hq⟩) (fun hr ↦ hlo (low_of_frame hF (inRange_le hr (by omega))))
      fun hq ↦ hlo (slot_range_low hF hg hq)
  have doneO := fun {q} ↦ job_poolKeep (tb := tb) (q := q) hrdi hjob hD hR
  have notLive2 : ∀ {q}, ¬ RtMem σ C.T ln mv.dmem q → ¬ InLive σ q → ¬ InLive σ2 q := by
    rintro q hr hn ⟨b, hb, hin⟩
    by_cases hb0 : b ∈ σ.live
    · exact hn ⟨b, hb0, hin⟩
    · exact hr (hnew2 b hb hb0 q hin)
  -- A line that is live has a byte.
  have linePos : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → ∀ {i}, b = lineBlock (ln i) → 0 < (ln i).2 := fun {b} hb {i} e ↦ by
    have hpos := (la.2.2 _ hb).2.2.2.2.1
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [e] at hpos
    simp [lineBlock, lineBytes, h0] at hpos
  exact
    { rtAt := RtAt.of_same hrt2 hR.kept hR.same (fun q hq ho ↦ hway.poolRt h hT (relP q hq) (hown2 q ho))
        fun l' hl' i hi hq ↦ (h.pool hT).got l' hl' i hi ⟨hT, .inl (relP _ hq)⟩
      threads := hthr
      base := fun q ho hlo _ _ ↦ viewO (ho hT).1.1 hlo
      keep := fun q ho hlo hm hoq ↦
        have hr := nrt hm hoq (ho hT).2
        ⟨doneO (fun hs ↦ hlo (drain_low hP hrsp (scratchRet_of_scratch hs))) (fun hp ↦ (ho hT).1.1 ⟨hT, .inl hp⟩)
          (notLateFree h hT hthr' (ho hT).1.1 (ho hT).1.2) hr, mapO hm hr, fun ho2 ↦ hr (hown2 q ho2)⟩
      lowOk := fun q hq ↦ ⟨mapO (r.job.lowOk q hq).1 (lowRt hq), fun ho2 ↦ lowRt hq (hown2 q ho2),
        notLive2 (lowRt hq) (r.job.lowOk q hq).2⟩
      word := fun o v ⟨ho8, hog⟩ hw ↦ hw.of_agree fun i hi ↦ by
        have hin : InRange (slot C.F o) 8 (slot C.F o + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
        have hlow := slot_range_low hF ho8 hin
        have hh := hF.hi
        have hflo := hF.lo
        have eo := hF.slot_toNat (o := o) (by omega)
        have np : ¬ InRange C.p ProverAsm.Runtime.poolBytes (slot C.F o + BitVec.ofNat 64 i) := fun hp ↦ (lowP hlow).1 ⟨hT, .inl hp⟩
        refine (doneO (fun hs ↦ ?_) np (notLateFree h hT hthr' (lowP hlow).1 (lowP hlow).2) (lowRt hlow)).trans
          ((doneTo_out hcon (r.off _ (r.job.lowOk _ hlow).2) 0 _ 0 _).trans (hsv _ np (fun hr ↦ ?_) fun hq ↦ ?_))
        · have hsd := hP.sd
          have hpf := hP.frameLo
          have e2 : drainFrame = 128 := rfl
          rw [e2] at hs hsd
          unfold scratch at hs
          rw [hrsp] at hs
          unfold InRange slot at *
          bv_omega
        · unfold InRange slot at *
          bv_omega
        · have eg := hF.slot_toNat (o := gs) (by omega)
          rw [Sym.inRange_iff (by omega)] at hin hq
          omega
      notLive := fun q hm ho hn ↦ notLive2 (nrt hm ho (r.offLine h hE hn hT)) hn
      live := fun b hb hne ↦ hlive2 b hb fun i hi e ↦ hne hT i hi (linePos hb e) e.symm
      lines := fun _ b hb hne i hi _ ↦ newLines_ne la hKv hlines2 (fun j hj hp ↦ (hway.tls j hj).2.1 hp) hb hne i hi
      way := fun _ ↦ PoolWayNew.of_release h hT (job_wayOut h hT hE.jobLoop r.a r.job hway hrsp hrdi hjob hD hwk) hR.kept hR.same
        fun q hq ↦ by
          have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
          unfold NoWrap ProverAsm.Runtime.poolBytes at pnw
          rcases hq with hq | hq | hq <;> (unfold InRange at hq ⊢; bv_omega) }

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jobDone_pooled
