module

public import ProverX64V3Clmul.Trace.Append.Body.XOpenOk
public import ProverX64V3Clmul.Trace.Append.Body.XWake

/-!
# The pool's contract's view of `drain`'s call, as a window and a wake (x86-64)

`Open.quietOpen_view` gives `QuietOpen` at its own sequential view of `drain`'s call: the opening's state `o` with `Pool::entry` `0`,
the generation one more, the return address at `F - 8` and the certificate's callee-saved registers (`Open.Ctx.view`). `xmW C o`
is that view before the return address: `o`'s memory with the two pool words written, `o`'s registers but RBX the workers' bytes
`24 T` (what the window leaves). `AtXOpen.winW` shows it is a window's end (`XWin`) from the lock, and its own wake's end (`XWoken`,
no worker woken): so the facts proved of a state after the window and the wake hold of the view. Only the memory that the view
actually has is used: no worker's parker word and no futex stack are written in it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The view before its return address**: `o`'s memory with `Pool::entry` `0` and the generation one more, `o`'s registers but RBX
`24 T`. -/
def xmW [Kraken.Labels] (C : CallG) (o : MachineData) : MachineData :=
  { o with regs := o.regs.set64 .rbx (BitVec.ofNat 64 (24 * C.T)),
           dmem := Open.put (Open.put o.dmem (C.p + BitVec.ofNat 64 poolEntry) 0#64 8) C.p
             (BitVec.ofNat 64 (wordOf o.dmem C.p 8) + 1#64) 8 }

end

public section

/-- Two words of the `Pool` at offsets apart do not share a byte. -/
theorem xoff_apart {p q : BitVec 64} {o1 n1 o2 n2 : Nat} (hnw : p.toNat + 640 ≤ 2 ^ 64) (h1 : o1 + n1 ≤ 640)
    (h2 : o2 + n2 ≤ 640) (hd : o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) (h : InRange (p + BitVec.ofNat 64 o1) n1 q) :
    ¬ InRange (p + BitVec.ofNat 64 o2) n2 q := by
  have hn1 : 0 < n1 := by unfold InRange at h; omega
  intro h'
  have hn2 : 0 < n2 := by unfold InRange at h'; omega
  revert h'
  have e1 : (p + BitVec.ofNat 64 o1).toNat = p.toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64),
      Nat.mod_eq_of_lt (show p.toNat + o1 < 2 ^ 64 by omega)]
  have e2 : (p + BitVec.ofNat 64 o2).toNat = p.toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
      Nat.mod_eq_of_lt (show p.toNat + o2 < 2 ^ 64 by omega)]
  rw [Open.inRange_iff (by rw [e1]; omega), e1] at h
  rw [Open.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- A word of the `Pool` at an offset is in the `Pool`. -/
theorem xoff_in {p q : BitVec 64} {o n : Nat} (hnw : p.toNat + 640 ≤ 2 ^ 64) (h1 : o + n ≤ 640)
    (h : InRange (p + BitVec.ofNat 64 o) n q) : InRange p ProverAsm.Runtime.poolBytes q := by
  have hn : 0 < n := by unfold InRange at h; omega
  have e1 : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64),
      Nat.mod_eq_of_lt (show p.toNat + o < 2 ^ 64 by omega)]
  rw [Open.inRange_iff (by rw [e1]; omega), e1] at h
  rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
  unfold ProverAsm.Runtime.poolBytes
  omega

/-- A byte of the `Pool`'s first word is not in a word at an offset from `8`. -/
theorem xoff_apart0 {p q : BitVec 64} {o2 n2 : Nat} (hnw : p.toNat + 640 ≤ 2 ^ 64) (h2 : o2 + n2 ≤ 640) (h8 : 8 ≤ o2)
    (h : InRange p 8 q) : ¬ InRange (p + BitVec.ofNat 64 o2) n2 q := by
  intro h'
  have hn2 : 0 < n2 := by unfold InRange at h'; omega
  revert h'
  have e2 : (p + BitVec.ofNat 64 o2).toNat = p.toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
      Nat.mod_eq_of_lt (show p.toNat + o2 < 2 ^ 64 by omega)]
  rw [Open.inRange_iff (by omega)] at h
  rw [Open.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- The `Pool`'s first word is in the `Pool`. -/
theorem xoff_in0 {p q : BitVec 64} (hnw : p.toNat + 640 ≤ 2 ^ 64) (h : InRange p 8 q) :
    InRange p ProverAsm.Runtime.poolBytes q := by
  rw [Open.inRange_iff (by omega)] at h
  rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
  unfold ProverAsm.Runtime.poolBytes
  omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **At the opening, the view before its return address is a window's end from the lock and its own wake's end.** -/
theorem AtXOpen.winW {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o) :
    ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData,
      XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data ∧
      XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL (xmW C o.data) ∧ XWoken C Sw (xmW C o.data) (xmW C o.data) := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, hT, r, x⟩ := ho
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
  refine ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, r, x, ?_, ?_⟩
  · refine ⟨kept, fun q hq ↦ ?_, hlock, ?_, ?_, keepW (by unfold poolCounter; omega) (by unfold poolCounter; omega)
      (by unfold poolCounter; omega) x.counter, (Open.Bytes.wordAt hentB (by decide)), keepW (by unfold poolExited; omega)
      (by unfold poolExited; omega) (by unfold poolExited; omega) x.exited, keepW (by unfold poolJob; omega)
      (by unfold poolJob; omega) (by unfold poolJob; omega) x.data, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.vtable, keepW (by unfold poolJob; omega) (by unfold poolJob; omega)
      (by unfold poolJob; omega) x.tasks, x.df, hrsp, (get64_set64_ne _ _ (by decide)).trans x.r15, hr13,
      (get64_set64_ne _ _ (by decide)).trans x.r14,
      (show (o.data.regs.set64 .rbx (BitVec.ofNat 64 (24 * C.T))).get64 .rbx = _ from get64_set64_self _ _ _), hrbp⟩
    · simp only [not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      exact (offW q (fun h0 ↦ h3 (genW q h0)) fun h0 ↦ h3 (entW q h0)).trans
        (x.same q fun hw ↦ hw.elim h1 fun hw ↦ hw.elim h2 fun hw ↦ h3 hw.win)
    · exact x.guard.of_agree fun i hi ↦ offP _ fun hq ↦
        poolLow _ hq (slot_range_low hF (by omega) (inRange_ofLt hi))
    · rw [← hgen0]
      exact Open.Bytes.wordAt hgenB ((BitVec.isLt _).trans_eq (by decide))
  · exact ⟨Woken.refl _ _ _ _, hlock, hrsp.trans r.frame.rsp, x.df.trans r.frame.df, hr13, hrbp⟩

end

end

#guard_axioms xoff_apart
#guard_axioms xoff_in
#guard_axioms xoff_apart0
#guard_axioms xoff_in0
#guard_axioms AtXOpen.winW

end ProverX64V3Clmul.Trace.Append.Body
