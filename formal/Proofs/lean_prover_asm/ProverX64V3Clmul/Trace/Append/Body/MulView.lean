module

public import ProverX64V3Clmul.Trace.Append.Body.MulOpenSite
public import ProverX64V3Clmul.Trace.Append.Body.MulWait

/-!
# The pool's contract's view of the `MUL` table's `drain` call (x86-64)

As for the `XOR` table (`XViewMW`, `XViewEntry`): `mview K0 C Sd o` is `Open.quietOpen_view`'s view of the call from the
`MUL` opening `o` (`mctx`, `mfin`); its memory is `xmW C o` (the opening's memory with `Pool::entry` `0` and the generation one
more) with the return address at `F - 8` (`mview_mem`). `mul_winW`: `xmW C o` is a window's end from the lock (`WinG` for the
`MUL` table) and its own wake's end (`XWoken`, no worker woken). `mfin_rbp`: the certificate keeps RBP.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The pool's contract's view of the `MUL` table's `drain` call** from the opening `o`, returning after the call. -/
abbrev mview [Host] (K0 : Nat) (C : CallG) (Sd : Nat) (o : MachineData) : MachineData :=
  (mctx C Sd o).view mfin (Host.addrOf (K0 + mcert.call + 1)) o

end

public section

theorem mfin_rbp : mfin.regs.lookup .rbp = some (.var 27) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` view's memory** is `xmW`'s with the return address at `F - 8`. -/
theorem mview_mem (K0 : Nat) (o : MachineData) : (mview K0 C Sd o).dmem =
    Open.put (xmW C o).dmem (C.F - 8#64) (Host.addrOf (K0 + mcert.call + 1)).toBitVec 8 := by
  have hKp : (mctx C Sd o).p = C.p := xopenCtx_p
  have hKF : (mctx C Sd o).F = C.F := xopenCtx_F
  have hKg : (mctx C Sd o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := xopenCtx_g0
  have hKC : (mctx C Sd o).C = mcert := xopenCtx_C
  show (mctx C Sd o).viewMem mfin _ o.dmem = _
  unfold Open.Ctx.viewMem
  rw [hKC, hKp, hKg, hKF]
  rfl

/-- **The `MUL` window's end and wake at the view**, from the opening's `OpenG` (`AtXOpen.winW` for the `XOR` table). -/
theorem mul_winW (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData} {o : MachineState}
    (x : OpenG C 24 .mul n mL o.data) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) :
    WinG C 24 .mul n mL (xmW C o.data) ∧ XWoken C Sw (xmW C o.data) (xmW C o.data) := by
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

end

end

#guard_axioms mfin_rbp
#guard_axioms mview_mem
#guard_axioms mul_winW

end ProverX64V3Clmul.Trace.Append.Body
