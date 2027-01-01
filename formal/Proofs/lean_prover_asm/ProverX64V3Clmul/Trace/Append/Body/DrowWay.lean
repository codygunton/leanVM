module

public import ProverX64V3Clmul.Trace.Append.Body.DrowView

/-!
# The pool's way at a `.drow` table's `drain` call (x86-64)

`drow_way_st`: `PoolWayNew` at `POOL`'s test for the job's runtime `σ` (`MJobW`'s) and the loop's lines `l`: from `TLoopEndAt`'s
`PoolWayNew` at `m0` through the tasks' loop (`PoolWayNew.of_loop`), the resize (`PoolWayNew.of_resizeL`, the lines off the old buffer by
`LinesOff.buf`), the job's words (`PoolWayNew.of_writeL`: the frame) and `IN_TASK`'s set (`PoolWayNew.of_writeL`: `IN_TASK`, not the
job runtime's). `PoolWayNew.of_winLow`: `PoolWayNew` through writes to the window's words, the lock and the stack. `dview_way`: at the
view of `drain`'s call.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **`PoolWayNew` at the table's `POOL` test** for the job's runtime `σ` and the loop's lines `l`, from `MPubAt`'s own
witnesses (the job's state `s`, its resize state `dJ`). -/
theorem drow_way_st (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st s : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dJ : DataMem}
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    PoolWayNew rt C m σ l st.data.dmem := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨hl, -, -, -, -, g, hown, hmap0, -, -, -, -, -, -, hw0, -, -⟩ := hE
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 D.t.H) q → C.Hdr D.t q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have wT : PoolWayNew rt C m σT l d0 := PoolWayNew.of_loop h hT (hw0 hT).1 hl
  have w1 := PoolWayNew.of_resizeL (X := tblCtx C D.t σT d0) h hT wT
    (fun _ hi hp _ hb ↦ (hw0 hT).2.buf (t' := D.t) (Nat.le_refl _) hi hp hb) hA rfl
    (fun b hb ↦ CallG.mem_sfBlks (CallG.buf_sfBlk hb)) (fun b hb ↦ hl.liveL b (g.bufLive b hb))
    fun q hq ↦ ⟨D.t, hdr32 hq⟩
  have w2 := PoolWayNew.of_writeL h hT D.t w1 hKJ hSJ fun q hq ↦ by
    have hlow : low C.F S q := hq.elim (jobW_low hF) (callSt_low hF)
    exact ⟨.inl (hP.low_scr hlow), (hA.rs.lowOk q hlow).2.1,
      GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega)⟩
  refine PoolWayNew.of_writeL h hT D.t w2 hKs hSs fun q hq ↦ ?_
  have e := eq_of_inRange_one hq
  subst e
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  refine ⟨.inr (.inr (.inl hii)), fun ho ↦ ?_, hfx.2.2.2.2⟩
  rcases hA.ownR _ ho with h1 | h1 | ⟨b, hb, hin⟩
  · rcases hl.ownL _ h1 with h2 | h2
    · exact hown h2
    · exact isSome_not_isNone hmap0 h2
  · exact isSome_not_isNone (hl.kept _ hown hmap0) h1
  · exact hfx.2.2.1 ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩


omit [Host] in
/-- The window's words and the dispatch lock are in the `Pool`, off its words of the workers' array and its count. -/
theorem winLock_pool {p q : BitVec 64} (h : WinW p q ∨ InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 q) :
    InRange p ProverAsm.Runtime.poolBytes q ∧ ∀ {o : Nat}, (o = poolWorkers ∨ o = poolWorkersLen) →
      ∀ i < 8, q ≠ p + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  refine ⟨h.elim (fun hw ↦ (WinW.pool hw).1) xlockIn, fun {o} ho i hi e ↦ ?_⟩
  subst e
  rcases h with hw | hw <;> rcases ho with rfl | rfl <;>
    simp only [WinW, InRange, poolCounter, poolEntry, poolExited, poolJob, poolDispatchLock, poolWorkers,
      poolWorkersLen] at hw <;> bv_omega

/-- **`PoolWayNew` survives writes to the `Pool`'s window and dispatch lock and to the frame's stack** (`low`) that the runtime at
`σ` does not own: `PoolWayNew.of_release` for those words. -/
theorem PoolWayNew.of_winLow (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {l : Nat → BitVec 64 × Nat}
    {d d' : DataMem} {W : BitVec 64 → Prop} (w : PoolWayNew rt C m σ l d) (hk : Kept d d') (hs : SameOutside d d' W)
    (hW : ∀ q, W q → (WinW C.p q ∨ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q) ∨ low C.F S q)
    (hlow : ∀ q, low C.F S q → ¬ σ.own q) : PoolWayNew rt C m σ l d' := by
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  have anw : NoWrap C.wp (workerBytes * C.T) := (PoolAt.array PP.pool).2
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have pm : ∀ {q}, (WinW C.p q ∨ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q) → PoolMem C.p C.wp C.T m.dmem q :=
    fun hq ↦ ⟨hT, .inl (winLock_pool hq).1⟩
  have own : ∀ q, W q → ¬ σ.own q := fun q hq ho ↦ by
    rcases hW q hq with hq | hq
    · have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl (pm hq))
      have h' := E.shared.2.2.2.1 q hpb
      rcases w.since.own q ho with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩
      · exact h'.2.1 h1
      · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
      · exact h'.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
      · exact h'.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
    · exact hlow q hq ho
  have wordOff : ∀ {o : Nat}, (o = poolWorkers ∨ o = poolWorkersLen) → ∀ i < 8,
      ¬ W (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o} ho i hi hw ↦ by
    rcases hW _ hw with hq | hq
    · exact (winLock_pool hq).2 ho i hi rfl
    · refine poolLow _ ⟨hT, .inl ?_⟩ hq
      rcases ho with rfl | rfl
      · exact xpool_off (by decide) hi
      · exact xpool_off (by decide) hi
  have arrOff : ∀ {q}, InRange C.wp (workerBytes * C.T) q → ¬ W q := fun ha hw ↦ by
    rcases hW _ hw with hq | hq
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers PP.pool.2.2.2.1 anw ha (winLock_pool hq).1
    · exact poolLow _ ⟨hT, .inr (.inl ha)⟩ hq
  have wkOff : ∀ {q}, InRange (C.p + BitVec.ofNat 64 poolWorkers) 8 q → ¬ W q := fun {q} hq hw ↦ by
    have e : q = C.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 (q - (C.p + BitVec.ofNat 64 poolWorkers)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [e] at hw
    exact wordOff (.inl rfl) _ hq hw
  refine
    { since := w.since.trans (CallSince.write hk anw (fun q hq ↦ hs q (hq.elim wkOff arrOff)) fun q ⟨i, h0, hi, hx⟩ ↦
        -- a worker's `WORKER_ID`: late memory, off the pool, and a byte of the pool's threads, off the stack
        hs q fun hw ↦ by
          rw [w.since.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
          rcases hW q hw with hq | hq
          · exact (E.ready.2.2.1 hT q (Or.inr ⟨i, h0, hi, hx⟩)).1 (winLock_pool hq).1
          · exact (E.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))).1 (hP.low_scr hq))
      live := w.live
      new := w.new
      workers := w.workers.of_agree fun i hi ↦ hs _ (wordOff (.inl rfl) i hi)
      len := w.len.of_agree fun i hi ↦ hs _ (wordOff (.inr rfl) i hi)
      stat := fun q hq ↦ (hs q fun hw ↦ ?_).trans (w.stat q hq)
      ro := fun q hq ↦ (hs q fun hw ↦ ?_).trans (w.ro q hq)
      rt := RtAt.of_same w.rt hk hs own fun l hl i hi hq ↦ (hW _ hq).elim (fun hp ↦ PP.got l hl i hi (pm hp))
        fun hlo ↦ hP.got l hl i hi (inRange_le hlo (by omega))
      tls := fun i hi ↦ ?_ }
  · rcases hW q hw with hp | hl
    · rcases hq with ⟨t, ht⟩ | hq | hq
      · have hi : (q - (t.vt + BitVec.ofNat 64 vtableCall)).toNat < 8 := by unfold InRange at ht; exact ht
        have h1 := h.poolVt hT t _ hi
        rw [ProverX64V3Clmul.Runtime.addr_of_sub'] at h1
        exact h1 (pm hp)
      · have h1 := PP.statics q (pm hp)
        rcases hq with hq | hq | hq
        · exact h1.1 (Or.inl hq : DispatchStatics C.cell q)
        · exact h1.1 (Or.inr (Or.inl hq) : DispatchStatics C.cell q)
        · exact h1.2 hq
      · exact (PP.statics q (pm hp)).1 (Or.inr (Or.inr hq) : DispatchStatics C.cell q)
    · have hF' : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
          InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q :=
        hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ .inr (.inl hq)
      exact (hP.fixed q (.inl (CallG.fixed_of hF'))).2.2.2.1 (hP.low_scr hl)
  · rcases hW q hw with hp | hl
    · exact ((E.ready.2.2.2.1 hT).2.2 q hq).1 (pm hp)
    · exact (E.shared.2.2.2.2.1 hT q hq).1 (hP.low_scr hl)
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := w.tls i hi
    refine ⟨LocalJob.scratchAt_congr t1 (fun q hq ↦ hs q ?_) fun j hj ↦ hk _ (t1.2.2.2.2.2.2.2.1 j hj), t2, t3, t4, t5,
      fun q hq ↦ ⟨hk q (t6 q hq).1, (t6 q hq).2.1, (t6 q hq).2.2⟩, t7⟩
    exact fun hw ↦ (hW q hw).elim (fun hp ↦ h.scrPool q ⟨hT, i, hi, .inl hq⟩ ⟨hT, pm hp⟩)
      fun hl ↦ (hP.fixed q (.inr ⟨hT, i, hi, hq⟩)).2.2.2.1 (hP.low_scr hl)

/-- **`PoolWayNew` at the table's view of `drain`'s call** (`mview`) for the job's runtime `σ` and the loop's lines `l`:
`drow_way_st` at `POOL`'s test, then the opening's lock, guard and window (`OpenG`), `xmW`'s window words and the return slot
(`PoolWayNew.of_winLow`); the job's runtime owns no byte of the frame's stack (`AState`'s `lowOk`). -/
theorem dview_way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st s : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dJ : DataMem}
    (hA : AState rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) σ hc cp (chunksOf (tblCtx C D.t σT d0).E)
      (chunksOf (tblCtx C D.t σT d0).E) dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1))
    (K0 : Nat) {n : Nat} {mL : MachineData} {o : MachineState} (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 24 D.t n mL o.data) (hK : Kept st.data.dmem (P.view K0 C Sd o.data).dmem) :
    PoolWayNew rt C m σ l (P.view K0 C Sd o.data).dmem := by
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hmem := dview_mem (P := P) (C := C) (Sd := Sd) K0 o.data
  refine PoolWayNew.of_winLow (W := fun q ↦ (WinW C.p q ∨ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q) ∨ low C.F S q)
    h hT (drow_way_st h hT hE hA hKJ hSJ hKs hSs) hK (fun q hq ↦ ?_) (fun _ hq ↦ hq) fun q hl ↦ (hA.rs.lowOk q hl).2.1
  have hl : ¬ low C.F S q := fun hl ↦ hq (.inr hl)
  have hw : ¬ WinW C.p q := fun hw ↦ hq (.inl (.inl hw))
  rw [hmem, Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
  refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
  rcases hx with hx | hx | hx
  · exact hq (.inl (.inr hx))
  · exact hl (slot_range_low hF (by omega) hx)
  · exact hw hx.win

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_way_st
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.winLock_pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWayNew.of_winLow
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.dview_way
