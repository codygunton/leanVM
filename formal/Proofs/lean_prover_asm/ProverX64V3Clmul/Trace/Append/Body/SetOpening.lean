module

public import ProverX64V3Clmul.Trace.Append.Body.SetView
public import ProverX64V3Clmul.Trace.Append.Body.DrowWay
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot

/-!
# The `SET` table's `Opening` at the pool's contract's view (x86-64)

`set_opening`: all of `Opening rt S Sd C .set (slot C.F 96) n m σ l o (sview K0 C Sd o.data) …` from the `SET` opening's own
witnesses (`AtSOpen`'s, given apart), for the runtime `σ` and lines `l` of its `PoolWayFreeNew` and the layout's task count `n`:

- `way`: `sview_way`, `PoolWayNew.of_winLow` from `POOL`'s test through the lock, the guard, the window's head (`OpenG`), `xmW`'s two
  `Pool` words and the return slot; the job's runtime owns no byte of the frame's stack (`AState.rs.lowOk`, `SJobAt`).
- `site`, `align`: RDI the pool, `drain`'s stack mapped below `F - 8` (`AtSOpen.lowMapped`'s `POOL`'s test, kept), RSP `F - 8`
  (16-byte aligned but 8), the wait's slots `F + 8` and `F + 160` in the call's stack, off `drain`'s (`swait_slots`).
- `data0` … `exited0`, `room`: `sview_job`.
- `opened`: `AtSOpen.quietOpen` for `σ`, whose threads are the entry's (`CallSince.threads`).
- `quiet`: `set_quiet` at the view, its `hJ` by `Open.saved_of`, its site by `swaitCtx_ok`.
- `stops`: none (`stopsOk_false`).

The one hypothesis beyond `AtSOpen` is `XOR`'s: `hbud : rt.budget ≤ Sd + drainFrame` (`xor_opening`'s, the runtime's budget).

`sview_kept`, `sview_st`, `sview_agree`: the view's memory against `POOL`'s test's.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

omit [Host] in
private theorem ssub_ret {F q : BitVec 64} {S Sd : Nat} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 224 ≤ 2 ^ 64)
    (hsd : Sd + 128 ≤ S) (hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + 128)) (Sd + 128 + 8) q) :
    InRange (F + BitVec.ofNat 64 216 - BitVec.ofNat 64 (S + 224)) (S + 224 + 8) q := by
  unfold InRange at *; bv_omega

/-- **The wait's slots `F + 8` and `F + 160`** at the view `md` (RSP `F - 8`): in the call's stack, off `drain`'s. -/
theorem swait_slots (h : AppendCallPre rt S Sw Sd C m) {p : BitVec 64} {md : MachineData} (hrsp : rspOf md = C.F - 8#64)
    {q : BitVec 64} (hq : (swaitCtx p md).Slot q) : scratchRet m (S + 224) q ∧ ¬ scratchRet md (Sd + drainFrame) q := by
  obtain ⟨o, ho, hin⟩ := hq
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hsd := h.sd
  have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := h.rsp
  have e : drainFrame = 128 := rfl
  rw [e] at hsd ⊢
  have hsp : (swaitCtx p md).sp = C.F - 8#64 + 8#64 := by
    show rspOf md + 8#64 = _
    rw [hrsp]
  rw [hsp] at hin
  unfold scratchRet
  rw [e2, hrsp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> unfold InRange at * <;> constructor <;> bv_omega

/-- **`PoolWayNew` at the `SET` view** for the runtime `σ` and lines `l` of `POOL`'s test: `PoolWayNew.of_winLow` through the lock, the
guard, the window's head, `xmW`'s `Pool` words and the return slot; `σ`, the job's runtime (`SJobAt`'s `AState`), owns no byte of
the frame's stack. -/
theorem sview_way (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {l : Nat → BitVec 64 × Nat}
    {K : BitVec 64 → Prop} {σT : RtState} {dT : DataMem} {st : MachineState}
    (hs : SPool K0 rt S m K (tblCtx C .set σT dT) C.T σ st)
    (w : PoolWayNew rt C m σ l st.data.dmem) {n : Nat} {mL : MachineData} {o : MachineState} (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 160 .set n mL o.data) : PoolWayNew rt C m σ l (sview K0 C Sd o.data).dmem := by
  have hF : FrameFit S C.F := h.toAppendCallPre.frameFit
  have hmem := sview_mem (C := C) (Sd := Sd) K0 o.data
  obtain ⟨-, -, -, s, r15, hj, -⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, ha, -⟩ := hj
  have hK : Kept st.data.dmem (sview K0 C Sd o.data).dmem := fun q hq ↦ by
    rw [hmem]
    exact Open.put_kept (Open.put_kept (Open.put_kept (x.kept q (by rw [hd]; exact hq))))
  refine PoolWayNew.of_winLow (W := fun q ↦ (WinW C.p q ∨ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q) ∨ low C.F S q)
    h hT w hK (fun q hq ↦ ?_) (fun _ hq ↦ hq) fun q hl ↦ (ha.rs.lowOk q hl).2.1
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

/-- **The `SET` table's `Opening` at the contract's view** (`drow_opening` for the `SET` table), from the opening's own witnesses:
the runtime `σ` and the lines `l` of `POOL`'s test, the layout's task count. -/
theorem set_opening (h : AppendCallSite rt S Sw Sd C m) (hcode : Placed code K0) (hbud : rt.budget ≤ Sd + drainFrame)
    {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {σ : RtState} {st : MachineState}
    (hs : SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st) (wf : PoolWayFreeNew rt C m σ l st.data.dmem)
    {mL : MachineData} (hd : mL.dmem = st.data.dmem) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) {o : MachineState}
    (hpc : o.pc = Host.addrOf (K0 + b313Offset + 9)) (h2 : 2 ≤ (C.Q .set).idx (C.Q .set).P 0)
    (x : OpenG C 160 .set ((C.Q .set).idx (C.Q .set).P 0) mL o.data) :
    Opening rt S Sd C .set (slot C.F 96) ((C.Q .set).idx (C.Q .set).P 0) m σ l o (sview K0 C Sd o.data)
      (swaitCtx C.p (sview K0 C Sd o.data)).Slot (fun _ ↦ False) (Host.addrOf (K0 + b316Offset + 19))
      (fun st ↦ ∃ r, Open.Pos ((sctx C Sd o.data).seen sfin (Host.addrOf (K0 + scert.call + 1)) o.data) sfin code K0 shead 60
        r st)
      (Quiet.Inv (swaitCtx C.p (sview K0 C Sd o.data)) (K0 + b316Offset) swaitTable) (fun _ ↦ False) := by
  have ho : AtSOpen K0 rt S C m o := ⟨σT, d0, m0, σL, hv, l, σ, st, mL, hE, hs, wf, hd, hrspL, hdfL, hpc, h2, x⟩
  have hentry := sview_entry (K0 := K0) (Sd := Sd) x hdfL
  have hopenF := fun {slot : BitVec 64 → Prop} (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q) {σ' : RtState}
      (hσ : σ'.thr = C.σ.thr) ↦
    AtSOpen.quietOpen hcode h ho xopenCtx_p xopenCtx_wp xopenCtx_F xopenCtx_T xopenCtx_N xopenCtx_thr xopenCtx_C xopenCtx_ini
      hbud hslot hσ
  have lowO := fun {q} (hl : low C.F S q) ↦ AtSOpen.lowMapped h ho hl
  obtain ⟨hret, hkV, -, hrsp, hrdi, hr13, -, hdf, -⟩ := hentry
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hnw : NoWrap C.p 640 := (PoolAt.bytes (h.pool hT).pool).2
  have hmem := sview_mem (C := C) (Sd := Sd) K0 o.data
  -- Kept from the opening to the view, so a low byte is mapped at the view.
  have hKo : Kept o.data.dmem (sview K0 C Sd o.data).dmem := fun q hq ↦ hkV q (Open.put_kept (Open.put_kept hq))
  have lowV : ∀ {q}, low C.F S q → ((sview K0 C Sd o.data).dmem.get? q).isSome := fun hl ↦ hKo _ (lowO hl)
  obtain ⟨hjob, hctr, hent, hexi, hroom⟩ := sview_job (K0 := K0) (Sw := Sw) (Sd := Sd) h hT hE wf.way rfl hd hrspL hdfL x
  -- The wait's site at the view: its slots `F + 8` and `F + 160`, mapped, apart from `Pool::entry`.
  have hsp : rspOf (sview K0 C Sd o.data) + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eF : ∀ o' : Nat, o' + 8 ≤ 168 → (C.F + BitVec.ofNat 64 o').toNat = C.F.toNat + o' := fun o' ho' ↦ by
    have := hF.hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o' < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + o' < 2 ^ 64 by omega)]
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have hK : (swaitCtx C.p (sview K0 C Sd o.data)).Ok := by
    refine swaitCtx_ok hr13 hnw (fun o' ho' i hi ↦ ?_) (fun o' ho' ↦ ?_) (fun o' ho' ↦ ?_)
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      have hl : low C.F S (slot C.F o' + BitVec.ofNat 64 i) := slot_range_low hF h8 (inRange_ofLt hi)
      rw [hsp]
      exact lowV hl
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp, eF o' h8]
      have := hF.hi
      omega
    · have h8 : o' + 8 ≤ 168 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rw [hsp]
      have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := hnw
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
  have hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → (swaitCtx C.p (sview K0 C Sd o.data)).Slot q :=
    fun q hq ↦ ⟨8, by simp, by show InRange (rspOf (sview K0 C Sd o.data) + 8#64 + _) 8 q; rw [hsp]; exact hq⟩
  have hopen := hopenF hslot (σ' := σ) wf.way.since.threads.2
  have hvr := Open.viewRegs_get (K := sctx C Sd o.data) (fin := sfin) o.data.regs
  have hal : (reg (sview K0 C Sd o.data) .rdi).toNat % 128 = 0 := by
    rw [hrdi]; exact (h.pool hT).align
  have hwait := set_quiet (J := fun st ↦ ∃ r, Open.Pos ((sctx C Sd o.data).seen sfin (Host.addrOf (K0 + scert.call + 1)) o.data)
      sfin code K0 shead 60 r st) hcode (fun st₀ hj hpc h1 h2 ↦
    Open.saved_of (K := (sctx C Sd o.data).seen sfin (Host.addrOf (K0 + scert.call + 1)) o.data) (fin := sfin) (f := code)
      (k := K0) (hd := shead) (M := 60) hal hvr.1 hvr.2.1 st₀ hj hpc
      h1 (h2.trans (xopenCtx_p (C := C) (Sd := Sd) (cert := scert) (thr := C.σ.thr) (o := o.data)).symm)) hK hret
  -- `drain`'s stack below `F - 8`: mapped, within the call's.
  have hFlo := hF.lo
  have hFhi := hF.hi
  have hsd : Sd + 128 ≤ S := hP.sd
  have hal16 := hP.align
  have hfb := hF.fb
  have er : (rspOf (sview K0 C Sd o.data)).toNat = C.F.toNat - 8 := by rw [hrsp, hfb]
  have hmap : Mapped (sview K0 C Sd o.data).dmem (rspOf (sview K0 C Sd o.data) - BitVec.ofNat 64 (Sd + drainFrame))
      (Sd + drainFrame + 8) := fun i hi ↦ by
    have hl : low C.F S (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i) :=
      xstack_low hFlo hFhi (by rw [show drainFrame = 128 from rfl]; omega) hi
    rw [hrsp]
    exact lowV hl
  have hstk : StackOk (sview K0 C Sd o.data) (Sd + drainFrame) :=
    ⟨by rw [er, show drainFrame = 128 from rfl]; omega, by rw [er]; omega, hmap⟩
  have halign : (rspOf (sview K0 C Sd o.data)).toNat % 16 = 8 := by rw [er]; omega
  have hsub : ∀ q, scratchRet (sview K0 C Sd o.data) (Sd + drainFrame) q → scratchRet m (S + 224) q := fun q hq ↦ by
    have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := hP.rsp
    unfold scratchRet at hq ⊢
    rw [hrsp] at hq
    rw [e2]
    exact ssub_ret hF.lo hP.frameHi hP.sd hq
  obtain ⟨hd0, hdat, hvtb, htask, -, -⟩ := hjob
  exact ⟨sview_way h hT hs wf.way hd x, ⟨hrdi, hstk, hsub, fun q hq ↦ hq.elim (swait_slots hP hrsp) False.elim⟩, halign, hdf,
    hd0, hdat, hvtb, htask, hctr, hent, hexi, hroom, ⟨_, hopen⟩, hwait, stopsOk_false⟩

/-- **The `SET` view keeps `POOL`'s test's memory mapped**: through the lock, the guard, the window's head, `xmW`'s two `Pool`
words and the return slot. -/
theorem sview_kept {n : Nat} {mL : MachineData} {o st : MachineState} (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 160 .set n mL o.data) : Kept st.data.dmem (sview K0 C Sd o.data).dmem := fun q hq ↦ by
  rw [sview_mem]
  exact Open.put_kept (Open.put_kept (Open.put_kept (x.kept q (by rw [hd]; exact hq))))

/-- **The `SET` view's memory is `POOL`'s test's** but for the `Pool`, the return slot at `F - 8` and the guard's word at
`F + 160`: the lock and the window write the `Pool`, the guard `F + 160`, the call `F - 8`. -/
theorem sview_st {n : Nat} {mL : MachineData} {o st : MachineState} (hd : mL.dmem = st.data.dmem)
    (x : OpenG C 160 .set n mL o.data) :
    ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 160) 8 q →
      (sview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  intro q hp hr hg
  have hw : ¬ WinW C.p q := fun hw ↦ hp (WinW.pool hw).1
  rw [sview_mem, Open.put_off hr]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
  refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
  rcases hx with hx | hx | hx
  · exact hp (xlockIn hx)
  · exact hg hx
  · exact hw hx.win

/-- **The `SET` view's memory is `POOL`'s test's** off the `Pool`'s memory and the frame's stack, and on the job's words from
`F + 56` to `F + 152` (`job_viewJob`'s `hag`): the lock, the guard's word at `F + 160`, the window's `Pool` words and the return
slot at `F - 8` are none of them. -/
theorem sview_agree (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData}
    {o st : MachineState} (hd : mL.dmem = st.data.dmem) (x : OpenG C 160 .set n mL o.data) :
    ∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → (¬ low C.F S q ∨ InRange (slot C.F 56) 96 q) →
      (sview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  intro q hpm hq
  rcases hq with hl | hq
  · have hw : ¬ WinW C.p q := fun hw ↦ hpm ⟨hT, .inl (WinW.pool hw).1⟩
    rw [sview_mem, Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))]
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off fun h1 ↦ hw (.inl h1), Open.put_off fun h0 ↦ hw (.inr (.inr (.inl h0)))]
    refine (x.same q fun hx ↦ ?_).trans (by rw [hd])
    rcases hx with hx | hx | hx
    · exact hpm ⟨hT, .inl (xlockIn hx)⟩
    · exact hl (slot_range_low hF (by omega) hx)
    · exact hw hx.win
  · have hl : low C.F S q := slot_range_low hF (by omega) hq
    have hnp : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hp ↦ poolLow q hp hl
    have hr : ¬ InRange (C.F - 8#64) 8 q := by
      have := hF.hi
      have := hF.lo
      unfold slot InRange at *
      bv_omega
    rw [sview_mem, Open.put_off hr]
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off fun h0 ↦ hnp (xoff_in0 hnw h0), Open.put_off fun h1 ↦ hnp (xoff_in hnw (by decide) h1)]
    refine (x.same q fun hw ↦ ?_).trans (by rw [hd])
    rcases hw with hw | hw | hw
    · exact hnp (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
    · have := hF.hi
      unfold slot InRange at hw hq
      bv_omega
    · exact hnp hw.win.pool.1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.swait_slots
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_way
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_opening
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_kept
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_st
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_agree
