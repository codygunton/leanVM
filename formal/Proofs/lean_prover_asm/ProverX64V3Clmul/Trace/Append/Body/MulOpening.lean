module

public import ProverX64V3Clmul.Trace.Append.Body.MulWay
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# The `MUL` table's `Opening` at the contract's view (x86-64)

`mul_opening`: `xor_opening`'s `Opening` for the `MUL` table, from one opening `o` (`AtMOpen`'s witnesses, given apart) and the
job's own witnesses of `MPubAt` (its runtime `σ`, its resize state `dJ`, its state `s`), for the loop's lines `l`. The view is
`mview K0 C Sd o`; the way `mview_way`; the window's words `mview_mem_facts`; the opening's `QuietOpen` `AtMOpen.quietOpen` for
`σ` (its threads the entry's, by `PoolWay`); the wait's `QuietWait` `mul_quiet`, on the wait's slots `F + 8` and `F + 24`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

private theorem msub_ret {F q : BitVec 64} {S Sd : Nat} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 224 ≤ 2 ^ 64)
    (hsd : Sd + 128 ≤ S) (hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + 128)) (Sd + 128 + 8) q) :
    InRange (F + BitVec.ofNat 64 216 - BitVec.ofNat 64 (S + 224)) (S + 224 + 8) q := by
  unfold InRange at *; bv_omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` table's `Opening` at the contract's view** (`xor_opening`'s for the `MUL` table), for the job's runtime `σ` and
the loop's lines `l`. -/
theorem mul_opening {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0)
    (hbud : rt.budget ≤ Sd + drainFrame) {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) {mL : MachineData} (hd : mL.dmem = st.data.dmem)
    (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) {o : MachineState} (hpc : o.pc = Host.addrOf (K0 + b183Offset + 8))
    (h2 : 2 ≤ (C.Q .mul).idx (C.Q .mul).P 0) (x : OpenG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mL o.data)
    {s : MachineState} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dJ : DataMem}
    (hA : AState rt S m (mulKr C m) (mulCtx C σT d0) σ hc cp (chunksOf (mulCtx C σT d0).E) (chunksOf (mulCtx C σT d0).E) dJ)
    (hKJ : Kept dJ s.data.dmem) (hSJ : SameOutside dJ s.data.dmem (fun q ↦ jobW C.F q ∨ callSt C.F S q))
    (hKs : Kept s.data.dmem st.data.dmem) (hSs : SameOutside s.data.dmem st.data.dmem (InRange C.it 1)) :
    Opening rt S Sd C .mul (slot C.F 96) ((C.Q .mul).idx (C.Q .mul).P 0) m σ l o (mview K0 C Sd o.data)
      (xwaitCtx C.p (mview K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + mwaitOffset + 18))
      (fun st ↦ ∃ r, Open.Pos ((mctx C Sd o.data).seen mfin (Host.addrOf (K0 + mcert.call + 1)) o.data) mfin code K0 mhead 60
        r st)
      (Quiet.Inv (xwaitCtx C.p (mview K0 C Sd o.data)) (K0 + mwaitOffset) mwaitTable) (fun _ ↦ False) := by
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw : NoWrap C.p 640 := (PoolAt.bytes (h.pool hT).pool).2
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := hnw
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  obtain ⟨hrsp, hrdi, hr13, -, -, hdf, hret⟩ := mview_regs (C := C) (Sd := Sd) K0 x hdfL
  obtain ⟨hK, w, hpw, hstack, halign, -⟩ := mview_mem_facts (Sw := Sw) h hT K0 hs hd hrspL hdfL x
  have W := mview_way h hT hE hA hKJ hSJ hKs hSs K0 hd x hK
  have hσ : σ.thr = C.σ.thr := W.since.threads.2
  -- The wait's site at the view: its slots `F + 8` and `F + 24`, mapped, apart from `Pool::entry`.
  have hsp : rspOf (mview K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eF : ∀ o' : Nat, o' + 8 ≤ 168 → (C.F + BitVec.ofNat 64 o').toNat = C.F.toNat + o' := fun o' ho' ↦ by
    have := hF.hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o' < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + o' < 2 ^ 64 by omega)]
  have hKw : (xwaitCtx C.p (mview K0 C Sd o.data)).Ok := by
    refine xwaitCtx_ok hr13 hnw (fun o' ho' i hi ↦ ?_) (fun o' ho' ↦ ?_) (fun o' ho' ↦ ?_)
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      have hl : low C.F S (slot C.F o' + BitVec.ofNat 64 i) := slot_range_low hF h8 (inRange_ofLt hi)
      rw [hsp]
      exact hK _ (MPool.lowMapped hs hl)
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp, eF o' h8]
      have := hF.hi
      omega
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp]
      have ea : (C.p + BitVec.ofNat 64 poolEntry).toNat = C.p.toNat + 256 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show poolEntry % 2 ^ 64 = 256 from rfl,
          Nat.mod_eq_of_lt (show C.p.toNat + 256 < 2 ^ 64 by omega)]
      unfold Apart
      rw [ea, eF o' h8]
      by_contra hc
      have hb : max (C.p.toNat + 256) (C.F.toNat + o') < 2 ^ 64 := by
        have := hF.hi; omega
      have hq1 : InRange C.p ProverAsm.Runtime.poolBytes (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold ProverAsm.Runtime.poolBytes
        omega
      have hq2 : InRange (slot C.F o') 8 (BitVec.ofNat 64 (max (C.p.toNat + 256) (C.F.toNat + o'))) := by
        have := hF.hi
        rw [Open.inRange_iff (by unfold slot; rw [eF o' h8]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        unfold slot
        rw [eF o' h8]
        omega
      exact poolLow _ hq1 (slot_range_low hF h8 hq2)
  have hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → (xwaitCtx C.p (mview K0 C Sd o.data)).Slot q :=
    fun q hq ↦ ⟨8, by simp, by show InRange (rspOf (mview K0 C Sd o.data) + 8#64 + _) 8 q; rw [hsp]; exact hq⟩
  -- The opening's `QuietOpen` and the wait's `QuietWait`, on one slot set.
  have ho : AtMOpen K0 rt S C m o := ⟨σT, d0, m0, σL, hv, l, st, mL, hE, hs, hd, hrspL, hdfL, hpc, h2, x⟩
  have hopen := AtMOpen.quietOpen hcode h ho xopenCtx_p xopenCtx_wp xopenCtx_F xopenCtx_T xopenCtx_N xopenCtx_thr xopenCtx_C
    xopenCtx_ini hbud hslot hσ
  have hvr := Open.viewRegs_get (K := mctx C Sd o.data) (fin := mfin) o.data.regs
  have hal : (reg (mview K0 C Sd o.data) .rdi).toNat % 128 = 0 := by
    rw [hrdi]; exact (h.pool hT).align
  have hwait := mul_quiet (J := fun st ↦ ∃ r, Open.Pos ((mctx C Sd o.data).seen mfin (Host.addrOf (K0 + mcert.call + 1)) o.data)
      mfin code K0 mhead 60 r st) hcode (fun st₀ hj hpc' h1 h2' ↦
    Open.saved_of (K := (mctx C Sd o.data).seen mfin (Host.addrOf (K0 + mcert.call + 1)) o.data) (fin := mfin) (f := code)
      (k := K0) (hd := mhead) (M := 60) hal hvr.1 hvr.2.1 st₀ hj hpc'
      h1 (h2'.trans (xopenCtx_p (C := C) (Sd := Sd) (cert := mcert) (thr := C.σ.thr) (o := o.data)).symm)) hKw hret
  -- The counter's room: at most `2 ^ 58` tasks (the tasks' `Vec`), fewer than `2 ^ 61` workers.
  have hroom : CounterRoom C.T ((C.Q .mul).idx (C.Q .mul).P 0) 0 := by
    have h1 := hE.2.1
    have h2 := hE.1.cap
    have h3 : 24 * C.T < 2 ^ 64 := mul24_lt (by
      have := (PoolAt.array (h.pool hT).pool).2; unfold NoWrap workerBytes at this; omega)
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [Nat.max_def]
    split <;> omega
  have hsub : ∀ q, scratchRet (mview K0 C Sd o.data) (Sd + drainFrame) q → scratchRet m (S + 224) q := fun q hq ↦ by
    have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := hP.rsp
    unfold scratchRet at hq ⊢
    rw [hrsp] at hq
    rw [e2]
    exact msub_ret hF.lo hP.frameHi hP.sd hq
  have hdata0 : slot C.F 96 ≠ 0 := fun e ↦ by
    have h96 := eF 96 (by omega)
    have := hF.lo
    unfold slot at e
    rw [e] at h96
    simp at h96
  exact ⟨W, ⟨hrdi, hstack, hsub, fun q hq ↦ hq.elim (xwait_slots hP hrsp) False.elim⟩, halign, hdf, hdata0,
    hpw (by decide) w.data, hpw (by decide) w.vtable, hpw (by decide) w.tasks, hpw (by decide) w.counter,
    hpw (by decide) w.entry, hpw (by decide) w.exited, hroom, ⟨_, hopen⟩, hwait, stopsOk_false⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_opening
