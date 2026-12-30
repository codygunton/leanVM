module

public import ProverX64V3Clmul.Trace.Append.Body.SetOpen
public import ProverX64V3Clmul.Trace.Append.Body.XViewEntry
public import ProverAsm.Heavy

/-!
# The pool's contract's view of the `SET` table's `drain` call (x86-64)

`sview K0 C Sd o` is `Open.quietOpen_view`'s sequential view of `drain`'s call from the `SET` opening `o` (`AtSOpen.quietOpen`'s
view: `Open.Ctx.view` of the site `sctx`, the certificate's callee-saved registers `sfin`, the return address after `drain`'s call).
Its memory is `xmW C o` (`o`'s with `Pool::entry` `0` and the generation one more) with the return address at `F - 8`
(`sview_mem`). It is no state of a run.

- `sopen_winW`: `xmW C o` is a `SET` window's end from the lock (`WinG C 160 .set n`) and its own wake's end (`XWoken`, no worker
  woken), from the opening's `OpenG`.
- `sview_entry`: the view is a `drain` entry: the return address block 316, RSP `F - 8`, RDI and R13 the pool, RBP `0` (the
  opening's: `sfin_rbp`), DF clear, R12 `IN_TASK`'s address (the certificate's own slot `F + 8`, `sctx`'s `sl 8`), memory `xmW`'s
  but the return slot.
- `sview_job`: at the view the job's words, `JobAt` for `setJob C n` with `n` the layout's task count, the counter, `Pool::entry`
  and `exited` `0`, and the counter's room (`CounterRoom C.T n 0`: `n` at most the tasks' `Vec`'s capacity).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The pool's contract's view of the `SET` table's `drain` call** from the opening `o`, returning after the call. -/
abbrev sview [Host] (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData :=
  (sctx C Sd o).view sfin (Host.addrOf (K0 + scert.call + 1)) o

end

public section

/-- RBP at `drain`'s call in `scert`'s values is the opening's (variable `20 + 7`). -/
theorem sfin_rbp : sfin.regs.lookup .rbp = some (.var 27) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The view's memory** is `xmW`'s with the return address at `F - 8`. -/
theorem sview_mem (K0 : Nat) (o : MachineData) : (sview K0 C Sd o).dmem =
    Open.put (xmW C o).dmem (C.F - 8#64) (Host.addrOf (K0 + scert.call + 1)).toBitVec 8 := by
  have hKp : (sctx C Sd o).p = C.p := xopenCtx_p
  have hKF : (sctx C Sd o).F = C.F := xopenCtx_F
  have hKg : (sctx C Sd o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := xopenCtx_g0
  have hKC : (sctx C Sd o).C = scert := xopenCtx_C
  show (sctx C Sd o).viewMem sfin _ o.dmem = _
  unfold Open.Ctx.viewMem
  rw [hKC, hKp, hKg, hKF]
  rfl

/-- **The view before its return address is a `SET` window's end from the lock and its own wake's end**, from the opening's
`OpenG` (the lock's machine `mL`: RSP `F`, DF clear). -/
theorem sopen_winW (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData} {o : MachineData}
    (x : OpenG C 160 .set n mL o) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) :
    WinG C 160 .set n mL (xmW C o) ∧ XWoken C Sw (xmW C o) (xmW C o) := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hpa := (h.pool hT).pool
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes hpa).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have genW : ∀ q, InRange C.p 8 q → WinW C.p q := fun q hq ↦ .inl hq
  have entW : ∀ q, InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q → WinW C.p q := fun q hq ↦ .inr (.inr (.inl hq))
  have offW : ∀ q, ¬ InRange C.p 8 q → ¬ InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q →
      (xmW C o).dmem.get? q = o.dmem.get? q := fun q h1 h2 ↦ by
    show (Open.put (Open.put o.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off h1, Open.put_off h2]
  have keepW : ∀ {o' k v : Nat}, 8 ≤ o' → o' + k ≤ 640 → o' + k ≤ 256 ∨ 264 ≤ o' →
      WordAt o.dmem (C.p + BitVec.ofNat 64 o') k v → WordAt (xmW C o).dmem (C.p + BitVec.ofNat 64 o') k v :=
    fun {o' k v} h8 hk hd hw ↦ hw.of_agree fun i hi ↦ by
      have hq : InRange (C.p + BitVec.ofNat 64 o') k (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := inRange_ofLt hi
      exact offW _ (fun h0 ↦ xoff_apart0 hnw hk h8 h0 hq) (xoff_apart hnw hk (by decide) (by unfold poolEntry; omega) hq)
  have offP : ∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → (xmW C o).dmem.get? q = o.dmem.get? q :=
    fun q hq ↦ offW q (fun h0 ↦ hq (xoff_in0 hnw h0)) (fun h1 ↦ hq (xoff_in hnw (by decide) h1))
  have hgen0 : wordOf o.dmem C.p 8 = wordOf mL.dmem C.p 8 := wordOf_congr fun i hi ↦ by
    have hq : InRange C.p 8 (C.p + BitVec.ofNat 64 i) := inRange_ofLt hi
    refine x.same _ fun hw ↦ ?_
    rcases hw with hl | hs | hw
    · exact xoff_apart0 hnw (by decide) (by decide) hq hl
    · exact poolLow _ (xoff_in0 hnw hq) (slot_range_low hF (by omega) hs)
    · rcases hw with hw | hw | hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
      · exact xoff_apart0 hnw (by decide) (by decide) hq hw
  have hgenB : Open.Bytes (xmW C o).dmem C.p 8 (BitVec.ofNat 64 (wordOf o.dmem C.p 8) + 1#64) := Open.put_bytes
  have hentB : Open.Bytes (xmW C o).dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0#64 := fun i hi ↦ by
    have hq : InRange (C.p + BitVec.ofNat 64 poolEntry) 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := inRange_ofLt hi
    have h0 : ¬ InRange C.p 8 (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := fun h0 ↦
      xoff_apart0 hnw (by decide) (by decide) h0 hq
    show (Open.put (Open.put o.dmem _ _ 8) C.p _ 8).get? _ = _
    rw [Open.put_off h0]
    exact Open.put_bytes i hi
  have hrsp : reg (xmW C o) .rsp = reg mL .rsp := (get64_set64_ne _ _ (by decide)).trans x.rsp
  have hr13 : reg (xmW C o) .r13 = C.p := (get64_set64_ne _ _ (by decide)).trans x.r13
  have hrbp : reg (xmW C o) .rbp = 0 := (get64_set64_ne _ _ (by decide)).trans x.rbp
  have hlock : WordAt (xmW C o).dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1 :=
    keepW (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) (by unfold poolDispatchLock; omega) x.lock
  have kept : Kept mL.dmem (xmW C o).dmem := fun q hq ↦ Open.put_kept (Open.put_kept (x.kept q hq))
  refine ⟨?_, ?_⟩
  · refine ⟨kept, fun q hq ↦ ?_, hlock, ?_, ?_, keepW (by unfold poolCounter; omega) (by unfold poolCounter; omega)
      (by unfold poolCounter; omega) x.counter, (Open.Bytes.wordAt hentB (by decide)), keepW (by unfold poolExited; omega)
      (by unfold poolExited; omega) (by unfold poolExited; omega) x.exited, keepW (by unfold poolJob; omega)
      (by unfold poolJob; omega) (by unfold poolJob; omega) x.data, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.vtable, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.tasks, x.df, hrsp, (get64_set64_ne _ _ (by decide)).trans x.r15, hr13,
      (show (o.regs.set64 .rbx (BitVec.ofNat 64 (24 * C.T))).get64 .rbx = _ from get64_set64_self _ _ _), hrbp⟩
    · simp only [not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      exact (offW q (fun h0 ↦ h3 (genW q h0)) fun h0 ↦ h3 (entW q h0)).trans
        (x.same q fun hw ↦ hw.elim h1 fun hw ↦ hw.elim h2 fun hw ↦ h3 hw.win)
    · exact x.guard.of_agree fun i hi ↦ offP _ fun hq ↦
        poolLow _ hq (slot_range_low hF (by omega) (inRange_ofLt hi))
    · rw [← hgen0]
      exact Open.Bytes.wordAt hgenB ((BitVec.isLt _).trans_eq (by decide))
  · exact ⟨Woken.refl _ _ _ _, hlock, hrsp.trans hrspL, x.df.trans hdfL, hr13, hrbp⟩

/-- **The contract's view is a `drain` entry**: the return address block 316, memory `xmW`'s but the return slot at `F - 8`,
RSP `F - 8`, RDI and R13 the pool, RBP `0`, DF clear, R12 `IN_TASK`'s address. -/
theorem sview_entry {n : Nat} {mL : MachineData} {o : MachineState} (x : OpenG C 160 .set n mL o.data) (hdfL : mL.df = false) :
    retOf (sview K0 C Sd o.data) = Host.addrOf (K0 + b316Offset) ∧
      Kept (xmW C o.data).dmem (sview K0 C Sd o.data).dmem ∧
      SameOutside (xmW C o.data).dmem (sview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) ∧
      rspOf (sview K0 C Sd o.data) = C.F - 8#64 ∧ reg (sview K0 C Sd o.data) .rdi = C.p ∧
      reg (sview K0 C Sd o.data) .r13 = C.p ∧ reg (sview K0 C Sd o.data) .rbp = 0 ∧ (sview K0 C Sd o.data).df = false ∧
      reg (sview K0 C Sd o.data) .r12 = C.it := by
  have hKp : (sctx C Sd o.data).p = C.p := xopenCtx_p
  have hKF : (sctx C Sd o.data).F = C.F := xopenCtx_F
  have hKini : (sctx C Sd o.data).ini = fun r ↦ o.data.regs.get64 r := xopenCtx_ini
  have hKsl : (sctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    rfl
  have hmem := sview_mem (C := C) (Sd := Sd) K0 o.data
  have hvr := Open.viewRegs_get (K := sctx C Sd o.data) (fin := sfin) o.data.regs
  have hreg : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → sfin.regs.lookup r = some v →
      reg (sview K0 C Sd o.data) r = v.eval ((sctx C Sd o.data).E 0 1#64) := fun r v hr hlk ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hlk]
    rfl
  refine ⟨?_, fun q hq ↦ by rw [hmem]; exact Open.put_kept hq, fun q hq ↦ by rw [hmem]; exact Open.put_off hq,
    hvr.2.1.trans (by rw [hKF]), hvr.1.trans hKp, (hreg .r13 (.var 1) (by simp [Open.callee]) scert_fin.1).trans hKp, ?_,
    (Open.view_df).trans (x.df.trans hdfL), (hreg .r12 (.var 108) (by simp [Open.callee]) scert_fin.2).trans
      ((Open.v_slot (K := sctx C Sd o.data) (t := 0) (w := 1#64) (o := 8)).trans hKsl)⟩
  · rw [Open.view_ret]
    congr 1
  · refine (hreg .rbp (.var 27) (by simp [Open.callee]) sfin_rbp).trans ?_
    refine (Open.v_reg (K := sctx C Sd o.data) (t := 0) (w := 1#64) (i := 7) (by decide)).trans ?_
    rw [hKini]
    show o.data.regs.get64 .rbp = 0
    exact x.rbp

/-- **The job at the `SET` view**, for the opening's own witnesses: its words in the `Pool` and `JobAt` for `setJob C n`, `n` the
layout's task count, the counter, `Pool::entry` and `exited` `0`, room for the counter. -/
theorem sview_job (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ σT σL : RtState} {l : Nat → BitVec 64 × Nat}
    {d0 : DataMem} {m0 : MachineData} {hv : VecHdr} (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (w : PoolWayNew rt C m σ l st.data.dmem) {n : Nat} (hnL : n = (C.Q .set).idx (C.Q .set).P 0) {mL : MachineData}
    {o : MachineState} (hd : mL.dmem = st.data.dmem) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false)
    (x : OpenG C 160 .set n mL o.data) :
    JobAt C.p (setJob C n) (sview K0 C Sd o.data).dmem ∧
      WordAt (sview K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0 ∧
      WordAt (sview K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0 ∧
      WordAt (sview K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 poolExited) 8 0 ∧ CounterRoom C.T n 0 := by
  have hsm : SameOutside (xmW C o.data).dmem (sview K0 C Sd o.data).dmem (InRange (C.F - 8#64) 8) := fun q hq ↦ by
    rw [sview_mem]; exact Open.put_off hq
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨wg, -⟩ := sopen_winW (Sw := Sw) h hT x hrspL hdfL
  -- Off the return slot (low), the view is `xmW`.
  have toV : ∀ {a : BitVec 64} {k' v : Nat}, (∀ i < k', ¬ low C.F S (a + BitVec.ofNat 64 i)) →
      WordAt (xmW C o.data).dmem a k' v → WordAt (sview K0 C Sd o.data).dmem a k' v := fun hl hw ↦
    hw.of_agree fun i hi ↦ hsm _ fun hq ↦ hl i hi (low_of_frame hF (by unfold InRange at *; omega))
  have poolV : ∀ {o' k' v : Nat}, o' + k' ≤ 640 → WordAt (xmW C o.data).dmem (C.p + BitVec.ofNat 64 o') k' v →
      WordAt (sview K0 C Sd o.data).dmem (C.p + BitVec.ofNat 64 o') k' v := fun ho' hw ↦
    toV (fun i hi ↦ pool_notLow h hT (xoff_in (PoolAt.bytes (h.pool hT).pool).2 ho' (inRange_ofLt hi))) hw
  -- The vtable's slot: the entry's, off the window's writes and the return slot.
  have hvt := set_vtSlot h hT w hd wg
  have hvtV := toV (fun i hi hl ↦ by
    have hq : InRange (Tbl.vt .set + BitVec.ofNat 64 vtableCall) 8 _ := inRange_ofLt (n := 8) hi
    exact (h.fixed _ (.inl (CallG.fixed_of (.inl ⟨.set, hq⟩)))).2.2.2.1 (h.low_scr hl)) hvt
  have hcap := hE.1.cap
  have hle := hE.2.1
  have h24 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array (h.pool hT).pool).2; unfold NoWrap workerBytes at this; omega)
  refine ⟨⟨slot96_ne (by have := hF.hi; omega), poolV (by decide) wg.data, poolV (by decide) wg.vtable,
      poolV (by decide) wg.tasks, hvtV, h.vtNw .set⟩, poolV (by decide) wg.counter, poolV (by decide) wg.entry,
    poolV (by decide) wg.exited, Nat.zero_le _, ?_⟩
  simp only [Nat.max_def]
  split <;> omega

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sfin_rbp
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_mem
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sopen_winW
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_entry
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_job
