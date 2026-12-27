module

public import ProverX64V3Clmul.Trace.Append.Body.DrowSite
public import ProverX64V3Clmul.Trace.Append.Body.DrowWait

/-!
# The pool's contract's view of a `.drow` table's `drain` call (x86-64)

`P.view K0 C Sd o` is `Open.quietOpen_view`'s view of the call from the opening `o` (`DrowPool.ctx`, `DrowPool.fin`); its memory
is `xmW C o` (the opening's memory with `Pool::entry` `0` and the generation one more) with the return address at `F - 8`
(`dview_mem`). `drow_winW`: `xmW C o` is a window's end from the lock (`WinG`) and its own wake's end (`XWoken`, no worker woken).
`dview_regs`: its registers; `dview_mem_facts`: its memory against `POOL`'s test's.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The pool's contract's view of a `.drow` table's `drain` call** from the opening `o`, returning after the call. -/
abbrev DrowPool.view [Host] {D : DrowTab} (P : DrowPool D) (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData :=
  (P.ctx C Sd o).view P.fin (Host.addrOf (K0 + P.cert.call + 1)) o

end

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The view's memory** is `xmW`'s with the return address at `F - 8`. -/
theorem dview_mem (K0 : Nat) (o : MachineData) : (P.view K0 C Sd o).dmem =
    Open.put (xmW C o).dmem (C.F - 8#64) (Host.addrOf (K0 + P.cert.call + 1)).toBitVec 8 := by
  have hKp : (P.ctx C Sd o).p = C.p := xopenCtx_p
  have hKF : (P.ctx C Sd o).F = C.F := xopenCtx_F
  have hKg : (P.ctx C Sd o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := xopenCtx_g0
  have hKC : (P.ctx C Sd o).C = P.cert := xopenCtx_C
  show (P.ctx C Sd o).viewMem P.fin _ o.dmem = _
  unfold Open.Ctx.viewMem
  rw [hKC, hKp, hKg, hKF]
  rfl

/-- **The window's end and wake at the view**, from the opening's `OpenG` (`AtXOpen.winW` for the `XOR` table). -/
theorem drow_winW (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData} {o : MachineState}
    (x : OpenG C 24 D.t n mL o.data) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) :
    WinG C 24 D.t n mL (xmW C o.data) ∧ XWoken C Sw (xmW C o.data) (xmW C o.data) := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpa := (h.pool hT).pool
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes hpa).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  -- The two written words: the generation at `p` and `Pool::entry` at `p + 256`.
  have genW : ∀ q, InRange C.p 8 q → WinW C.p q := fun q hq ↦ .inl hq
  have entW : ∀ q, InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q → WinW C.p q := fun q hq ↦ .inr (.inr (.inl hq))
  -- Off both, `xmW`'s memory is `o`'s.
  have offW : ∀ q, ¬ InRange C.p 8 q → ¬ InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q →
      (xmW C o.data).dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ by
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off h1, Open.put_off h2]
  -- A word of the `Pool` at offset `o'` (`8 ≤ o'`, apart from `256` to `264`) is untouched.
  have keepW : ∀ {o' k v : Nat}, 8 ≤ o' → o' + k ≤ 640 → o' + k ≤ 256 ∨ 264 ≤ o' →
      WordAt o.data.dmem (C.p + BitVec.ofNat 64 o') k v → WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 o') k v :=
    fun {o' k v} h8 hk hd hw ↦ hw.of_agree fun i hi ↦ by
      have hq : InRange (C.p + BitVec.ofNat 64 o') k (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := inRange_ofLt hi
      exact offW _ (fun h0 ↦ xoff_apart0 hnw hk h8 h0 hq) (xoff_apart hnw hk (by decide) (by unfold poolEntry; omega) hq)
  -- Off the pool, `xmW`'s memory is `o`'s.
  have offP : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → (xmW C o.data).dmem.get? q = o.data.dmem.get? q :=
    fun q hq ↦ offW q (fun h0 ↦ hq (xoff_in0 hnw h0))
      (fun h1 ↦ hq (xoff_in hnw (by decide) h1))
  -- The generation at the lock and at `o`.
  have hgen0 : wordOf o.data.dmem C.p 8 = wordOf mL.dmem C.p 8 := wordOf_congr fun i hi ↦ by
    have hq : InRange C.p 8 (C.p + BitVec.ofNat 64 i) := inRange_ofLt hi
    refine x.same _ fun hw ↦ ?_
    rcases hw with hl | hs | hw
    · exact xoff_apart0 hnw (by decide) (by decide) hq hl
    · exact poolLow _ (xoff_in0 hnw hq) (slot_range_low hF (by omega) hs)
    · rcases hw with hw | hw | hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
  have hgenB : Open.Bytes (xmW C o.data).dmem C.p 8 (BitVec.ofNat 64 (wordOf o.data.dmem C.p 8) + 1#64) := Open.put_bytes
  have hentB : Open.Bytes (xmW C o.data).dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0#64 := fun i hi ↦ by
    have hq : InRange (C.p + BitVec.ofNat 64 poolEntry) 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := inRange_ofLt hi
    have h0 : ¬ InRange C.p 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := fun h0 ↦
      xoff_apart0 hnw (by decide) (by decide) h0 hq
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? _ = _
    rw [Open.put_off h0]
    exact Open.put_bytes i hi
  have hrsp : reg (xmW C o.data) .rsp = reg mL .rsp :=
    (get64_set64_ne _ _ (by decide)).trans x.rsp
  have hr13 : reg (xmW C o.data) .r13 = C.p := (get64_set64_ne _ _ (by decide)).trans x.r13
  have hrbp : reg (xmW C o.data) .rbp = 0 := (get64_set64_ne _ _ (by decide)).trans x.rbp
  have hlock : WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1 :=
    keepW (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) x.lock
  have kept : Kept mL.dmem (xmW C o.data).dmem := fun q hq ↦ Open.put_kept (Open.put_kept (x.kept q hq))
  refine ⟨?_, ?_⟩
  · refine ⟨kept, fun q hq ↦ ?_, hlock, ?_, ?_, keepW (by unfold poolCounter; omega) (by unfold poolCounter; omega)
      (by unfold poolCounter; omega) x.counter, (Open.Bytes.wordAt hentB (by decide)), keepW (by unfold poolExited; omega)
      (by unfold poolExited; omega) (by unfold poolExited; omega) x.exited, keepW (by unfold poolJob; omega)
      (by unfold poolJob; omega) (by unfold poolJob; omega) x.data, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.vtable, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.tasks, x.df, hrsp, (get64_set64_ne _ _ (by decide)).trans x.r15, hr13,
      (show (o.data.regs.set64 .rbx (BitVec.ofNat 64 (24 * C.T))).get64 .rbx = _ from get64_set64_self _ _ _), hrbp⟩
    · simp only [not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      exact (offW q (fun h0 ↦ h3 (genW q h0)) fun h0 ↦ h3 (entW q h0)).trans
        (x.same q fun hw ↦ hw.elim h1 fun hw ↦ hw.elim h2 fun hw ↦ h3 hw.win)
    · exact x.guard.of_agree fun i hi ↦ offP _ fun hq ↦
        poolLow _ hq (slot_range_low hF (by omega) (inRange_ofLt hi))
    · rw [← hgen0]
      exact Open.Bytes.wordAt hgenB ((BitVec.isLt _).trans_eq (by decide))
  · exact ⟨Woken.refl _ _ _ _, hlock, hrsp.trans hrspL, x.df.trans hdfL, hr13, hrbp⟩


/-- **The view's registers**: RSP `F - 8`, RDI and R13 the pool, R12 `IN_TASK`'s address (`movq 8(%rsp), %r12`), RBP `0`,
the direction flag clear, the return address `drain`'s return in the wait (`P.oWait`). -/
theorem dview_regs (hX : P.Ok) (K0 : Nat) {n : Nat} {mL : MachineData} {o : MachineState} (x : OpenG C 24 D.t n mL o.data)
    (hdfL : mL.df = false) :
    rspOf (P.view K0 C Sd o.data) = C.F - 8#64 ∧ reg (P.view K0 C Sd o.data) .rdi = C.p ∧
      reg (P.view K0 C Sd o.data) .r13 = C.p ∧ reg (P.view K0 C Sd o.data) .r12 = C.it ∧
      reg (P.view K0 C Sd o.data) .rbp = 0 ∧ (P.view K0 C Sd o.data).df = false ∧
      retOf (P.view K0 C Sd o.data) = Host.addrOf (K0 + P.oWait) := by
  have hKp : (P.ctx C Sd o.data).p = C.p := xopenCtx_p
  have hKF : (P.ctx C Sd o.data).F = C.F := xopenCtx_F
  have hKini : (P.ctx C Sd o.data).ini = fun r ↦ o.data.regs.get64 r := xopenCtx_ini
  have hKsl : (P.ctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    rfl
  have hvr := Open.viewRegs_get (K := P.ctx C Sd o.data) (fin := P.fin) o.data.regs
  have hreg : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → P.fin.regs.lookup r = some v →
      reg (P.view K0 C Sd o.data) r = v.eval ((P.ctx C Sd o.data).E 0 1#64) := fun r v hr hlk ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hlk]
    rfl
  refine ⟨hvr.2.1.trans (by rw [hKF]), hvr.1.trans hKp,
    (hreg .r13 (.var 1) (by simp [Open.callee]) hX.fin13).trans hKp,
    (hreg .r12 (.var 108) (by simp [Open.callee]) hX.fin12).trans
      ((Open.v_slot (K := P.ctx C Sd o.data) (t := 0) (w := 1#64) (o := 8)).trans hKsl), ?_,
    (Open.view_df).trans (x.df.trans hdfL), by rw [Open.view_ret]; rfl⟩
  refine (hreg .rbp (.var 27) (by simp [Open.callee]) hX.finBp).trans ?_
  refine (Open.v_reg (K := P.ctx C Sd o.data) (t := 0) (w := 1#64) (i := 7) (by decide)).trans ?_
  rw [hKini]
  show o.data.regs.get64 .rbp = 0
  exact x.rbp

/-- **The view's memory against `POOL`'s test**: kept mapped; the `Pool`'s window words as the window wrote them; drain's
stack mapped (`StackOk`) and RSP 16-byte aligned but 8; the frame's job words from `F + 56` to `F + 152` as at `POOL`'s test
(the lock, the guard at `F + 24`, the window's `Pool` words and the return slot at `F - 8` are none of them). -/
theorem dview_mem_facts (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (K0 : Nat) {σT : RtState} {d0 : DataMem}
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) {n : Nat} {mL : MachineData}
    {o : MachineState} (hd : mL.dmem = st.data.dmem) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false)
    (x : OpenG C 24 D.t n mL o.data) :
    Kept st.data.dmem (P.view K0 C Sd o.data).dmem ∧
      WinG C 24 D.t n mL (xmW C o.data) ∧
      (∀ {o' k v : Nat}, o' + k ≤ 640 → WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 o') k v →
        WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 o') k v) ∧
      StackOk (P.view K0 C Sd o.data) (Sd + drainFrame) ∧ (rspOf (P.view K0 C Sd o.data)).toNat % 16 = 8 ∧
      ∀ q, InRange (slot C.F 56) 96 q → (P.view K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl ⟨hT, .inl hq⟩))).1 (hP.low_scr hl)
  obtain ⟨w, -⟩ := drow_winW (Sw := Sw) h hT x hrspL hdfL
  have hmem := dview_mem (P := P) (C := C) (Sd := Sd) K0 o.data
  have hkW : Kept o.data.dmem (xmW C o.data).dmem := fun q hq ↦ Open.put_kept (Open.put_kept hq)
  have hkV : Kept (xmW C o.data).dmem (P.view K0 C Sd o.data).dmem := fun q hq ↦ by rw [hmem]; exact Open.put_kept hq
  have hK : Kept st.data.dmem (P.view K0 C Sd o.data).dmem := fun q hq ↦ hkV q (hkW q (x.kept q (by rw [hd]; exact hq)))
  -- Off the return slot, the view's memory is `xmW`'s.
  have offRet : ∀ q, ¬ InRange (C.F - 8#64) 8 q → (P.view K0 C Sd o.data).dmem.get? q = (xmW C o.data).dmem.get? q :=
    fun q hq ↦ by rw [hmem]; exact Open.put_off hq
  have hpw : ∀ {o' k v : Nat}, o' + k ≤ 640 → WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 o') k v →
      WordAt (P.view K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 o') k v := fun {o' k v} ho hw ↦ hw.of_agree fun i hi ↦
    offRet _ fun hr ↦ poolLow _ (xpool_off ho hi) (low_of_frame hF (by unfold InRange at *; omega))
  -- The stack below the frame: mapped at `POOL`'s test.
  have hrsp : rspOf (P.view K0 C Sd o.data) = C.F - 8#64 := (dview_regs hX (Sd := Sd) K0 x hdfL).1
  have hFlo := hF.lo
  have hFhi := hF.hi
  have hsd : Sd + 128 ≤ S := hP.sd
  have hal := hP.align
  have hfb := hF.fb
  have e : (rspOf (P.view K0 C Sd o.data)).toNat = C.F.toNat - 8 := by rw [hrsp, hfb]
  have hmap : Mapped (P.view K0 C Sd o.data).dmem (rspOf (P.view K0 C Sd o.data) - BitVec.ofNat 64 (Sd + drainFrame))
      (Sd + drainFrame + 8) := fun i hi ↦ by
    have hl : low C.F S (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i) :=
      xstack_low hFlo hFhi (by rw [show drainFrame = 128 from rfl]; omega) hi
    rw [hrsp]
    exact hK _ (DPool.lowMapped hs hl)
  have h1 : Sd + drainFrame ≤ (rspOf (P.view K0 C Sd o.data)).toNat := by rw [e, show drainFrame = 128 from rfl]; omega
  have h2 : (rspOf (P.view K0 C Sd o.data)).toNat + 8 ≤ 2 ^ 64 := by rw [e]; omega
  have h3 : (rspOf (P.view K0 C Sd o.data)).toNat % 16 = 8 := by rw [e]; omega
  refine ⟨hK, w, hpw, ⟨h1, h2, hmap⟩, h3, fun q hq ↦ ?_⟩
  -- A job word of the frame: not the return slot, not the `Pool`, not the guard's word.
  have hl : low C.F S q := slot_range_low hF (by omega) hq
  have hnp : ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun hp ↦ poolLow q hp hl
  rw [offRet q (by unfold slot InRange at *; bv_omega)]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
  rw [Open.put_off fun h0 ↦ hnp (xoff_in0 hnw h0), Open.put_off fun h1 ↦ hnp (xoff_in hnw (by decide) h1)]
  refine (x.same q fun hw ↦ ?_).trans (by rw [hd])
  rcases hw with hw | hw | hw
  · exact hnp (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
  · unfold slot InRange at hw hq
    bv_omega
  · exact hnp hw.win.pool.1

end

end

#guard_axioms dview_mem
#guard_axioms drow_winW
#guard_axioms dview_regs
#guard_axioms dview_mem_facts

end ProverX64V3Clmul.Trace.Append.Body
