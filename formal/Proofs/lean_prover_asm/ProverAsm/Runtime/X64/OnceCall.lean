module

public import ProverAsm.Runtime.X64.OnceState
public import ProverAsm.Runtime.X64.OnceCallWalk
public import ProverAsm.Runtime.Hole
public import Elf.X64.Sym.Cfg.Frame
public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcProverX64.Transcript.Proof.SampleInv
public import ProverAsm.Commit.X64.Twiddle

/-!
# The pinned `Once::call` meets its contract

`onceCallState_spec`: from the pinned code (`Isa.OnceCall.code`), in the sequential view (the word `3` or `0` at the
entry), `OnceCallStateSpec`, for every runtime and every set of states where the closure's run may end. No contract
of the C library is used: from these words the code calls neither `syscall` nor `__errno_location`.
`onceCall_spec` is its case of a closure that leaves the state's word at `0`: `OnceCallSpec`, the call stopping only
where its closure does.

- From the word `0` the code returns: it writes its frame and nothing else.
- From the word `3` it sets the word to `1`, calls the closure with its data and the `OnceState`, whose word is `0`,
  in the frame (`callback`), and at the closure's return stores the state's word in the `Once` word and returns
  (`back_match`). What the closure must keep is what this run reads after it: the frame, the return address and the
  word (`OnceStateReturn`), and the callee-saved registers.

It uses every clause of `OncePre`: the runtime's precondition, the direction flag, RSP's alignment, the word's value,
place and apartness, the `call_mut` word's value, place and apartness from the frame and the word, and
`__errno_location`'s GOT slot (mapped, off the stack, apart from the word), which the prologue loads.

**What it does not cover.** That the futex wait (directive 62), the call of `__errno_location` (65) and the futex wake
(86) are not reached is proved, not assumed: the three walks list every exit from their entries, and no other call is
among them. It holds because this is the run of one thread, in which nobody else writes the word. Another thread can
find the word `1` while the closure runs; it then sets `QUEUED` (`4`), waits, and is woken by the initializer's
wake. It can also win the `lock cmpxchgl` from `3` first, after which this call is the one that waits. Those runs start
from, or pass through, words that `OncePre` excludes. They need a statement of `Once::call` with other threads' writes
to the word, contracts of the futex wait and wake and of `__errno_location`, and that a waiter is woken.
`OnceCallIn` (`Runtime/Pool.lean`) confines the accesses of this same one-thread run. `OnceBeginIn`, `OnceEndIn` and
`OnceDoneIn` there let others run between the start and the publication; nothing here proves the pinned code meets them.
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt stackOk_mapped)

public section

variable {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

/-- The state's address in the frame. -/
theorem state_at (m : MachineData) (i : Nat) :
    rspOf m - 112#64 + BitVec.ofNat 64 (40 + i) = onceStateAt m + BitVec.ofNat 64 i := by
  rw [← addr_add, show rspOf m - 112#64 + BitVec.ofNat 64 40 = onceStateAt m by unfold onceStateAt; bv_omega]

section
variable [Kraken.Labels]

/-- The return address, where a walk's environment holds the entry's. -/
theorem ret_of {env : Env} (hb : env.base 0 = rspOf m - 112#64)
    (hs : ∀ i < 8, env.mem0.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i))
    (hrt : RtPre rt (S + onceFrame) σ m) : Int64.ofBitVec (env.load 0 112 8) = retOf m := by
  obtain ⟨-, hR, htop⟩ := frame_toNat hrt
  refine NativeRustcProverX64.Transcript.Sample.load_retOf (fun i ↦ ?_) hs fun i hi ↦
    stackOk_mapped hrt.1 ((scratchRet_iff hrt.1.1 htop).mpr ?_)
  · rw [hb, ← addr_add, BitVec.sub_add_cancel]
  · rw [toNat_add_of_lt (by omega)]
    omega

/-- A byte of the return address's slot is on the stack, neither in the frame nor in the word. -/
theorem slot_off (hpre : OncePre rt S σ f m) {i : Nat} (hi : i < 8) :
    ¬ (onceFrameAt m (rspOf m + BitVec.ofNat 64 i) ∨ InRange (reg m .rdi) 4 (rspOf m + BitVec.ofNat 64 i)) := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
  rintro (h | h)
  · have h' : InRange (rspOf m - 112#64) 112 (rspOf m + BitVec.ofNat 64 i) := h
    rw [inRange_iff (by omega)] at h'
    omega
  · refine (hpre.2.2.2.2.2.1 _ h).2 ((scratchRet_iff hpre.1.1.1 htop).mpr ?_)
    omega

/-- The frame and the word are data memory. -/
theorem written_mapped (hpre : OncePre rt S σ f m) {p : BitVec 64}
    (hp : onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) : (m.dmem.get? p).isSome = true := by
  rcases hp with hp | hp
  · exact stackOk_mapped hpre.1.1 (frame_scratch hpre.1 hp).2
  · rcases hpre.2.2.2.1 with hw | hw <;> exact hw.1.isSome_of_inRange hp

/-- **The closure's call**: what `Once::call` hands its closure, at the first walk's leaf. -/
theorem callback (hpre : OncePre rt S σ f m) (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64}
    {t : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t) :
    OnceStateCallback rt S σ m t := by
  obtain ⟨hwf, hm0⟩ := entry_match hpre h3 rfl ret
  obtain ⟨hrt, hdf, hal, -, hnw, hoff, hgot, -⟩ := hpre
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  obtain ⟨rsp, -, -, rdi, rsi, hin⟩ := e3_regs
  have hrsp : rspOf t = rspOf m - 112#64 := by
    show t.regs.get64 .rsp = _
    rw [hm.regs .rsp _ rsp]
    show rspOf m - 112#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hk : Kept m.dmem t.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem t.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p := fun p hp ↦
    hm.sameOutside_ro hwf p fun h ↦ hp (written_in rfl rfl hin hrt hnw h)
  have hof : S + onceFrame = S + 112 := rfl
  have hR' := hrt.1.1
  have hsr : ∀ p, scratchRet t S p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp] at hp
    rw [scratchRet_iff hR' htop]
    omega
  refine ⟨⟨⟨112, Nat.le_refl _, hrsp⟩, by rw [hrsp]; omega, ?_, (hm.df.trans hm0.df.symm).trans hdf, hk, hs, ?_⟩,
    ?_, ?_, hrsp⟩
  · show t.regs.get64 .rdi = _
    rw [hm.regs .rdi _ rdi]
    rfl
  · obtain ⟨hst, hinv, hla, hsc, hg, hgo⟩ := hrt
    refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ hk _ (stackOk_mapped hst ?_)⟩,
      rt.inv_frame σ _ _ hinv fun p hp ↦ hs p ?_, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hsc p (hsr p hp),
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi ↦ ?_, fun l hl i hi hp ↦ hgo l hl i hi (hsr _ hp)⟩
    · have hb : (rspOf t - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - 112 - S := by
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hrsp]; omega), hrsp, h112]
      rw [scratchRet_iff hR' htop, toNat_add_of_lt (by omega), hb]
      omega
    · rintro (h | h)
      · exact hsc p (frame_scratch ⟨hst, hinv, hla, hsc, hg, hgo⟩ h).2 hp
      · exact (hoff p h).1 hp
    · rintro (h | h)
      · exact hgo l hl i hi (frame_scratch ⟨hst, hinv, hla, hsc, hg, hgo⟩ h).2
      · exact hgot l hl i hi h
  · show t.regs.get64 .rsi = _
    rw [hm.regs .rsi _ rsi]
    show rspOf m - 112#64 + BitVec.ofInt 64 40 = rspOf m - 72#64
    bv_omega
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have hb := hm.bytesAt_write (r := 0) (o := 40) (n := 4) (b := rspOf m - 112#64) (sz := 120) rfl (by decide)
      e3_state i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at hb
    rw [addr_add, state_at] at hb
    rw [hb]
    simp [Sym.eval, byteOf]

/-- **What the closure keeps of `Once::call`'s stack**: a byte of the frame or of the return address, off the state's
word. -/
theorem frame_kept (hpre : OncePre rt S σ f m) {t m2 : MachineData} (hrsp : rspOf t = rspOf m - 112#64) {w : Nat}
    (hret : OnceStateReturn w m t m2) {q : BitVec 64} {j : Nat} (hq : q.toNat = (rspOf m).toNat - 112 + j)
    (hj : j < 40 ∨ 44 ≤ j) (hj' : j < 120) : m2.dmem.get? q = t.dmem.get? q := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hst : (onceStateAt m).toNat = (rspOf m).toNat - 72 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := rspOf m) (S := 72) (by omega)
  have hd : (rspOf m - rspOf t).toNat = 112 := by rw [hrsp]; bv_omega
  refine hret.2.2.1 q (.inl ⟨?_, ?_⟩)
  · rw [hd, hrsp, inRange_iff (by omega)]
    omega
  · rw [inRange_iff (by omega)]
    omega

/-- A register the entry pushed at `o` in the frame, at the closure's return. -/
theorem pushed (hpre : OncePre rt S σ f m) {ret : BitVec 64} {t m2 : MachineData}
    (hm : Match (envE m f.toBitVec ret) e3W.S0 t) (hrsp : rspOf t = rspOf m - 112#64) {w : Nat}
    (hret : OnceStateReturn w m t m2) (o : Nat) (r : Reg64) (ho : 48 ≤ o) (ho' : o + 8 ≤ 112)
    (hv : ∀ i < 8, findWrite 0 (o + i) e3W.S0.mem = some (.reg r, i)) {i : Nat} (hi : i < 8) :
    m2.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)) = some (byteOf (m.regs.get64 r) i) := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hq : (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)).toNat = (rspOf m).toNat - 112 + (o + i) := by
    rw [toNat_add_of_lt (by omega), h112]
  rw [frame_kept hpre hrsp hret hq (by omega) (by omega)]
  have hb := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := rspOf m - 112#64) (sz := 120) rfl (by omega)
    hv i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add] at hb
  exact hb

/-- A known word of the frame in the return's environment, from its bytes. -/
theorem frame_known {m2 : MachineData} {o j : Nat} {x : BitVec 64} (hx : savedVars m j = x)
    (h : ∀ i < 8, m2.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)) = some (byteOf x i)) :
    ∀ i < 8, (envB m m2).mem0.get? ((envB m m2).base 0 + BitVec.ofNat 64 (o + i)) =
      some (byteOf ((Sym.var j).eval (envB m m2)) i) := by
  subst hx
  exact h

/-- **At the closure's return**, in its memory `m2`, the last walk's environment is well formed. -/
theorem back_wf (hpre : OncePre rt S σ f m) (h3 : WordAt m.dmem (reg m .rdi) 4 3) {m2 : MachineData}
    (hk2 : Kept m.dmem m2.dmem) : (envB m m2).WF := by
  obtain ⟨hsm, hsn⟩ := stack_region hpre.1
  exact Env.wf_of ⟨⟨fun i hi ↦ hk2 _ (hsm i hi), hsn⟩, ⟨fun i hi ↦ hk2 _ (h3.1 i hi), hpre.2.2.2.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (frame_word hpre))

/-- The registers at the closure's return: RBP and RBX as `Once::call` left them. -/
theorem back_base {ret : BitVec 64} {t m2 : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t)
    (hrsp : rspOf t = rspOf m - 112#64) (hsv : Saved t m2) (hrsp2 : rspOf m2 = rspOf t + 8#64) :
    Match (envB m m2) sBack0 m2 := by
  obtain ⟨-, eb, ex, -⟩ := e3_regs
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
  · show rspOf m2 = (rspOf m - 112#64) + BitVec.ofInt 64 8
    rw [hrsp2, hrsp, show BitVec.ofInt 64 8 = 8#64 by decide]
  · show m2.regs.get64 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
    rw [hsv.1 .rbp rfl, hm.regs .rbp _ eb]
    rfl
  · show m2.regs.get64 .rbx = reg m .rdi + BitVec.ofInt 64 0
    rw [hsv.1 .rbx rfl, hm.regs .rbx _ ex]
    rfl

/-- The word at the closure's return: still `1`. -/
theorem back_one {ret : BitVec 64} {t m2 : MachineData} (hm : Match (envE m f.toBitVec ret) e3W.S0 t) {w : Nat}
    (hret : OnceStateReturn w m t m2) :
    ∀ i < 4, (envB m m2).mem0.get? ((envB m m2).base 1 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf ((Sym.lit 1).eval (envB m m2)) i) := by
  intro i hi
  show m2.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (byteOf (BitVec.ofNat 64 1) i)
  have hk : m2.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) =
      t.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) :=
    hret.2.2.1 _ (.inr (inRange_add (show 0 + i < 4 by omega)))
  have hb := hm.bytesAt_write (r := 1) (o := 0) (n := 4) (b := reg m .rdi) (sz := 4) rfl (by decide)
    e3_word i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add] at hb
  rw [hk]
  exact hb

/-- **At the closure's return**, in its memory `m2`, the last walk's state matches: the frame with the registers the
entry pushed, the word still `1`. -/
theorem back_match (hpre : OncePre rt S σ f m) {ret : BitVec 64} {t m2 : MachineData}
    (hm : Match (envE m f.toBitVec ret) e3W.S0 t) (hrsp : rspOf t = rspOf m - 112#64) {w : Nat}
    (hret : OnceStateReturn w m t m2) (hrsp2 : rspOf m2 = rspOf t + 8#64) : Match (envB m m2) sBack m2 := by
  have h0 := back_base hm hrsp hret.1 hrsp2
  have h1 := h0.withKnownBytes (r := 0) (off := 64) (n := 8) (v := .var 0) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 64 .rbx (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).1) hi)
  have h2 := h1.withKnownBytes (r := 0) (off := 72) (n := 8) (v := .var 1) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 72 .r12 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.1) hi)
  have h3 := h2.withKnownBytes (r := 0) (off := 80) (n := 8) (v := .var 2) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 80 .r13 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.1) hi)
  have h4 := h3.withKnownBytes (r := 0) (off := 88) (n := 8) (v := .var 3) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 88 .r14 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.1) hi)
  have h5 := h4.withKnownBytes (r := 0) (off := 96) (n := 8) (v := .var 4) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 96 .r15 (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.2.1) hi)
  have h6 := h5.withKnownBytes (r := 0) (off := 104) (n := 8) (v := .var 5) (frame_known rfl fun i hi ↦
    pushed hpre hm hrsp hret 104 .rbp (by decide) (by decide) (fun i hi ↦ (e3_saved i hi).2.2.2.2.2) hi)
  exact h6.withKnownBytes (r := 1) (off := 0) (n := 4) (v := .lit 1) (back_one hm hret)

/-- The registers at `Once::call`'s return are the entry's. -/
theorem back_saved {m2 v : MachineData} (hmv : Match (envB m m2) backW.S0 v) :
    ∀ r, calleeSaved r = true → v.regs.get64 r = m.regs.get64 r := by
  obtain ⟨-, rbx, r12, r13, r14, r15, rbp, -⟩ := back_regs
  intro r hr
  have hr' := calleeSaved_mem hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hmv.regs _ _ rbx]; rfl
  · rw [hmv.regs _ _ rbp]; rfl
  · rw [hmv.regs _ _ r12]; rfl
  · rw [hmv.regs _ _ r13]; rfl
  · rw [hmv.regs _ _ r14]; rfl
  · rw [hmv.regs _ _ r15]; rfl

/-- The `Once` word at `Once::call`'s return is the state's. -/
theorem word_of_state {m2 v : MachineData} (hmv : Match (envB m m2) backW.S0 v) {w : Nat}
    (hw : WordAt m2.dmem (onceStateAt m) 4 w) : WordAt v.dmem (reg m .rdi) 4 w := by
  refine wordAt_of_digits (by rw [← hw.2]; exact wordOf_lt_pow _ _ _) fun i hi ↦ ?_
  have hb := hmv.bytesAt_write (r := 1) (o := 0) (n := 4) (b := reg m .rdi) (sz := 4) rfl (by decide)
    back_word i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add, Nat.zero_add] at hb
  have hl : byteOf ((envB m m2).load 0 40 4) i =
      (m2.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 (40 + i))).getD 0 := byteOf_load hi (by decide)
  rw [state_at, hw.byte hi] at hl
  exact hb.trans (congrArg some hl)

end

section
variable [Host] {k : Nat}

/-- **From the closure's return to `Once::call`'s**: at `u`, directive 77, in the closure's memory, the run stores the
state's word in the `Once` word and returns, with `OnceStatePost`. -/
theorem return_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h3 : WordAt m.dmem (reg m .rdi) 4 3) {ret : BitVec 64} {t : MachineData}
    (hmt : Match (envE m f.toBitVec ret) e3W.S0 t) {u : MachineState} (hupc : u.pc = Host.addrOf (k + 77))
    (hursp : rspOf u.data = rspOf t + 8#64) {w : Nat} (hret : OnceStateReturn w m t u.data)
    {Q : MachineData → MachineData → MachineData → Prop} (hQ : Q m t u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = retOf m ∧ rspOf v.data = rspOf m + 8#64 ∧
      OnceStatePost rt S σ Q m v.data) u := by
  have hcb := callback hpre h3 hmt
  have hrsp : rspOf t = rspOf m - 112#64 := hcb.2.2.2
  have hkt : Kept m.dmem t.dmem := hcb.1.2.2.2.2.1
  have hst : SameOutside m.dmem t.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p :=
    hcb.1.2.2.2.2.2.1
  have hku : Kept m.dmem u.data.dmem := fun p h ↦ hret.1.2 _ (hkt p h)
  have hwf2 := back_wf hpre h3 hku
  have hm2 := back_match hpre hmt hrsp hret hursp
  refine Eventually.mono (walk_then (st := u) (R := fun v ↦ Leaf.Holds (envB m u.data) k
    ⟨[], backW.S0, .ret (.load 0 112 8)⟩ v) hp back_eq hwf2.toWFRo ⟨trivial, trivial⟩ hupc hm2
    ⟨fun v hv ↦ .done _ hv, trivial⟩) fun v hv ↦ ?_
  obtain ⟨hmv, -, hvpc⟩ := hv
  obtain ⟨rsp, -, -, -, -, -, -, hin⟩ := back_regs
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hk2 : Kept u.data.dmem v.data.dmem := hmv.kept hwf2
  have hs2 : SameOutside u.data.dmem v.data.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p :=
    fun p hp' ↦ hmv.sameOutside hwf2 p fun h ↦ hp' (written_in rfl rfl hin hpre.1 hpre.2.2.2.2.1 h)
  have hslot : ∀ i < 8, u.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 112 + (112 + i) := by
      rw [toNat_add_of_lt (by omega)]
      omega
    rw [frame_kept hpre hrsp hret hq (by omega) (by omega)]
    exact hst _ (slot_off hpre hi)
  refine ⟨hvpc.trans (ret_of (env := envB m u.data) rfl hslot hpre.1), ?_,
    ⟨back_saved hmv, fun p h ↦ hk2 _ (hku p h)⟩, (hmv.df.trans hm2.df.symm).trans hret.2.1, fun _ ↦
      ⟨t, u.data, w, hcb, hret, hQ, hk2, word_of_state hmv hret.2.2.2.1, fun p hp' ↦ hs2 p fun h ↦
        hp' (h.elim (fun h ↦ .inr (frame_scratch hpre.1 h).1) .inl)⟩,
    fun h0 ↦ absurd (h3.2.symm.trans h0.2) (by decide),
    (HoleKept.of_sameOutside hst fun _ ↦ written_mapped hpre).trans (hret.2.2.2.2.trans
      (HoleKept.of_sameOutside hs2 fun p h ↦ hku p (written_mapped hpre h)))⟩
  show v.data.regs.get64 .rsp = _
  rw [hmv.regs .rsp _ rsp]
  show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
  bv_omega

/-- **From the word `0`**: the run returns, with `OnceStatePost`. -/
theorem zero_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : OncePre rt S σ f m)
    (h0 : WordAt m.dmem (reg m .rdi) 4 0) {Q : MachineData → MachineData → MachineData → Prop} :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧
      OnceStatePost rt S σ Q m t.data) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hwf, hm0⟩ := entry_match hpre h0 rfl 0
  refine Eventually.mono (entry0_reaches hp hpre h0) fun t ht ↦ ?_
  obtain ⟨hmt, -, hpc⟩ := ht
  obtain ⟨rsp, hkeeps, hin⟩ := e0_facts
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hs : SameOutside m.dmem t.data.dmem (onceFrameAt m) := fun p hp' ↦
    hmt.sameOutside_ro hwf p fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ hp' (by
      have hw' := List.all_eq_true.mp hin w hw
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
      rw [hw'.1] at hb
      cases hb
      show InRange (rspOf m - 112#64) 112 p
      rw [inRange_iff (by omega)]
      omega)
  refine ⟨hpc.trans (ret_of (env := envE m f.toBitVec 0) rfl (fun _ _ ↦ rfl) hpre.1), ?_,
    ProverAsm.Commit.X64.Twiddle.saved_ro hm0 hmt hwf rfl hkeeps, (hmt.df.trans hm0.df.symm).trans hpre.2.1,
    fun h3 ↦ absurd (h3.2.symm.trans h0.2) (by decide),
    fun _ ↦ ⟨hmt.kept_ro hwf, fun p hp' ↦ hs p fun h ↦ hp' (frame_scratch hpre.1 h).1⟩,
    HoleKept.of_sameOutside hs fun p h ↦ written_mapped hpre (.inl h)⟩
  show t.data.regs.get64 .rsp = _
  rw [hmt.regs .rsp _ rsp]
  show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
  bv_omega

/-- **`Once::call` meets `OnceCallStateSpec`**, from its pinned code. -/
theorem onceCallState_spec (hp : NativeRustcX64.Placed OnceCall.code k) : OnceCallStateSpec rt S := by
  intro Stp σ f P Q hcl m ⟨hP, hpre⟩
  rcases hpre.2.2.2.1 with h3 | h0
  · -- From `3`: the closure's call, its run, the return.
    refine Eventually.bind (entry3_reaches hp hpre h3) fun t ht ↦ ?_
    obtain ⟨hmt, -, hpc, hra⟩ := ht
    have hpc' : t.pc = f := hpc.trans (Int64.ofBitVec_toBitVec f)
    have hrun := hcl m hP t.data (callback hpre h3 hmt)
    rw [← hpc'] at hrun
    refine Eventually.bind hrun fun u hu ↦ ?_
    rcases hu with ⟨hupc, hursp, ⟨w, hret⟩, hQ⟩ | hu
    · exact Eventually.mono (return_run hp hpre h3 hmt (hupc.trans hra) hursp hret hQ) fun _ h ↦ .inl h
    · exact .done _ (.inr hu)
  · exact Eventually.mono (zero_run hp hpre h0) fun _ h ↦ .inl h

/-- A closure that keeps `Once::call`'s frame leaves the state's word `0`. -/
theorem state_kept {m1 m2 : MachineData} (hcb : OnceStateCallback rt S σ m m1) (hret : OnceReturn m m1 m2) :
    WordAt m2.dmem (onceStateAt m) 4 0 :=
  hcb.2.2.1.of_agree fun i hi ↦ hret.2.2.1 _ (.inl (by
    have hrsp : rspOf m1 = rspOf m - 112#64 := hcb.2.2.2
    unfold InRange onceStateAt
    rw [hrsp]
    bv_omega))

/-- **`OnceCallSpec` from `OnceCallStateSpec`**: a closure that keeps `Once::call`'s frame leaves the state's word
`0`, which the `Once` word then holds. The closure's stops are the call's, no other. -/
theorem onceCall_of_state (h : OnceCallStateSpec rt S) : OnceCallSpec rt S := by
  intro Stp σ f P Q hcl m hPm
  have key := h (fun st ↦ AtStop st ∧ Stp st) σ f P (fun m m1 m2 ↦ OnceReturn m m1 m2 ∧ Q m m1 m2) (fun m hP m1 hcb ↦
    Eventually.mono (hcl m hP m1 hcb.1) fun st hst ↦ hst.imp_left fun ⟨h1, h2, hret, hQ⟩ ↦
      ⟨h1, h2, ⟨0, hret.1, hret.2.1, fun p hp ↦ hret.2.2.1 p (hp.imp_left (·.1)),
        state_kept hcb hret, hret.2.2.2⟩, hret, hQ⟩) m hPm
  refine Eventually.mono key fun st hst ↦ hst.imp_left fun ⟨h1, h2, hsv, hdf, hw3, hw0, hhk⟩ ↦
    ⟨h1, h2, hsv, hdf, fun h3 ↦ ?_, hw0, hhk⟩
  obtain ⟨m1, m2, w, hcb, hsr, ⟨hret, hQ⟩, hk, hw, hs⟩ := hw3 h3
  obtain rfl : w = 0 := hsr.2.2.2.1.2.symm.trans (state_kept hcb hret).2
  exact ⟨m1, m2, hcb.1, hret, hQ, hk, hw, hs⟩

/-- **`Once::call` meets `OnceCallSpec`**, from its pinned code: the contract `Contracts` assumes. -/
theorem onceCall_spec (hp : NativeRustcX64.Placed OnceCall.code k) : OnceCallSpec rt S := onceCall_of_state (onceCallState_spec hp)

end

end

end ProverAsm.Runtime.OnceWalk

#guard_axioms ProverAsm.Runtime.OnceWalk.onceCallState_spec
#guard_axioms ProverAsm.Runtime.OnceWalk.onceCall_spec
