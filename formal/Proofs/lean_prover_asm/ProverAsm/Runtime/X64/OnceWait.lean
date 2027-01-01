module

public import ProverAsm.Runtime.X64.OnceMoves
public import ProverAsm.Commit.X64.LeafHash.Basic
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.OnceCallWalk
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import ProverAsm.Heavy

/-!
# A caller of `Once::call` that waits, in the pinned code

On the pool's machine a claim at `Once::call` with the word RUNNING has no move (`SegEnd`'s last case): it goes on from
a later state, where the word is another one (`OnceDoneIn`). The code does this with a futex wait. This module has the
code's two parts, on the two sides of that call:

- `wait_run`: from the entry with the word `1` or `5`, the code sets the bit of a waiting caller (the word is then `5`)
  and is at `syscall`, with `FUTEX_WAIT_BITSET` on the word for the value `5` and no timeout. It has written its frame
  and that bit, nothing else;
- `resume_run`: from a return of that call with RAX `0`, in any memory with `Once::call`'s frame as it was and the word
  `0`, the code returns to its caller, as on a COMPLETE word.

**Between them** is the call of `syscall` for `FUTEX_WAIT_BITSET` (operation `137`). `FutexWakeSpec` is for the wake operations only, and no contract is assumed here. `OnceAgain.lean`
has the code after any return of that call, also with RAX negative, where it calls `__errno_location`.
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt stackOk_mapped)

@[expose] public section

/-- The state at the wait's return, RAX `0`, before what the frame holds. -/
def sResume0 : SState := init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0), (.rax, .lit 0)]

/-- The state at the wait's return, RAX `0`: the frame holds the six pushed registers, the word is `0`. -/
def sResume : SState := (withSaves sResume0).withKnownBytes 1 0 4 (.lit 0)

end

set_option Elab.async false

sym_walk w1W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 1)
sym_walk w5W := run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 5)
sym_walk resW := run OnceCall.code OnceCall.jumpTargets [] 63 sResume

@[expose] public section

/-- **From the word `1`**: the one exit is the futex wait, returning to directive 63. -/
theorem wait1_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 1) =
    some [⟨[], w1W.S0, .callAt (.load 2 0 8) 63⟩] := w1W

/-- **From the word `5`**: the same exit. -/
theorem wait5_eq : run OnceCall.code OnceCall.jumpTargets [] 0 (sEntry 5) =
    some [⟨[], w5W.S0, .callAt (.load 2 0 8) 63⟩] := w5W

/-- **From the wait's return, the word `0`**: the one exit is the return. -/
theorem resume_eq : run OnceCall.code OnceCall.jumpTargets [] 63 sResume =
    some [⟨[], resW.S0, .ret (.load 0 112 8)⟩] := resW

/-- What a walk to the wait has at its end: the call's arguments, RSP at the return address's slot, RBP and RBX as the
code uses them after it, the six registers in the frame, and writes in the frame and the word only. -/
def WaitEnd (S₁ : SState) : Prop :=
  (S₁.reg .rsp = some (.ptr 0 0) ∧ S₁.reg .rbp = some (.ptr 0 104) ∧ S₁.reg .rbx = some (.ptr 1 0) ∧
    S₁.reg .rdi = some (.lit 202) ∧ S₁.reg .rsi = some (.ptr 1 0) ∧ S₁.reg .rdx = some (.lit 137) ∧
    S₁.reg .rcx = some (.lit 5) ∧ S₁.reg .r8 = some (.lit 0)) ∧ inFrame S₁ = true ∧
  ∀ i < 8, findWrite 0 (64 + i) S₁.mem = some (.reg .rbx, i) ∧ findWrite 0 (72 + i) S₁.mem = some (.reg .r12, i) ∧
    findWrite 0 (80 + i) S₁.mem = some (.reg .r13, i) ∧ findWrite 0 (88 + i) S₁.mem = some (.reg .r14, i) ∧
    findWrite 0 (96 + i) S₁.mem = some (.reg .r15, i) ∧ findWrite 0 (104 + i) S₁.mem = some (.reg .rbp, i)

theorem w1_end : WaitEnd w1W.S0 := by unfold WaitEnd; decide +kernel
theorem w5_end : WaitEnd w5W.S0 := by unfold WaitEnd; decide +kernel

/-- From `1` the code writes the word `5`; from `5` it leaves the word. -/
theorem w1_word : ∀ i < 4, findWrite 1 (0 + i) w1W.S0.mem = some (.lit 5, i) := by decide +kernel
theorem w5_word : ∀ i < 4, findWrite 1 (0 + i) w5W.S0.mem = none := by decide +kernel

/-- The registers at the return are the entry's, and the code writes nothing. -/
theorem res_regs : resW.S0.reg .rsp = some (.ptr 0 120) ∧ (resW.S0.reg .rbx = some (.var 0) ∧
    resW.S0.reg .r12 = some (.var 1) ∧ resW.S0.reg .r13 = some (.var 2) ∧ resW.S0.reg .r14 = some (.var 3) ∧
    resW.S0.reg .r15 = some (.var 4) ∧ resW.S0.reg .rbp = some (.var 5)) ∧ resW.S0.mem = [] := by
  decide +kernel

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData}

/-- **`Once::call`, entered at `m`, is at its futex wait** in the state `s`: at `syscall`, to return to directive 63,
with the arguments `(202, word, 137, 5, 0)`, the word `5`, and the frame as the code needs it after the call. -/
structure AtWait (k : Nat) (m : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Kraken.label! "syscall"
  ret : retOf s.data = Host.addrOf (k + 63)
  rsp : rspOf s.data = rspOf m - 112#64
  rbp : reg s.data .rbp = rspOf m - 8#64
  rbx : reg s.data .rbx = reg m .rdi
  args : reg s.data .rdi = 202#64 ∧ reg s.data .rsi = reg m .rdi ∧ reg s.data .rdx = 137#64 ∧
    reg s.data .rcx = 5#64 ∧ reg s.data .r8 = 0#64
  df : s.data.df = false
  word : WordAt s.data.dmem (reg m .rdi) 4 5
  pushed : Pushed m s.data.dmem
  kept : Kept m.dmem s.data.dmem
  same : SameOutside m.dmem s.data.dmem fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p

omit [Host] in
/-- The word `5` in memory that a walk wrote so. -/
theorem word_five [Kraken.Labels] {ret : BitVec 64} {S₁ : SState} {t : MachineData}
    (hm : Match (envE m f.toBitVec ret) S₁ t) (h : ∀ i < 4, findWrite 1 (0 + i) S₁.mem = some (.lit 5, i)) :
    WordAt t.dmem (reg m .rdi) 4 5 := by
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hb := hm.bytesAt_write (r := 1) (o := 0) (n := 4) (b := reg m .rdi) (sz := 4) rfl (by decide)
    h i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [addr_add, Nat.zero_add] at hb
  rw [hb]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
/-- The word in memory that a walk did not write there. -/
theorem word_left [Kraken.Labels] {ret : BitVec 64} {S₁ : SState} {t : MachineData} {w : Nat}
    (hm : Match (envE m f.toBitVec ret) S₁ t) (h : ∀ i < 4, findWrite 1 (0 + i) S₁.mem = none)
    (hw : WordAt m.dmem (reg m .rdi) 4 w) : WordAt t.dmem (reg m .rdi) 4 w := by
  refine hw.of_agree fun i hi ↦ ?_
  have hb := hm.mem 1 (reg m .rdi) 4 rfl i hi
  unfold memByte at hb
  rw [show findWrite 1 i S₁.mem = none by simpa using h i hi] at hb
  exact hb

/-- A walk's end is the wait. -/
theorem atWait_of_leaf (hpre : EntryOk rt S σ f m) {S₁ : SState} (he : WaitEnd S₁)
    (hwf : (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec).WFRo)
    {w : Nat} (hm0 : Match (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec) (sEntry w) m)
    {s : MachineState} (h : Leaf.Holds (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec) k
      ⟨[], S₁, .callAt (.load 2 0 8) 63⟩ s) (h5 : WordAt s.data.dmem (reg m .rdi) 4 5) : AtWait k m s := by
  obtain ⟨hm, -, hpc, hra⟩ := h
  obtain ⟨⟨rsp, rbp, rbx, rdi, rsi, rdx, rcx, r8⟩, hin, hsv⟩ := he
  have hsys := (hpre.1.2.2.2.2.1.1 "syscall" (by simp [runtimeSyms])).1
  have hz : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a ↦ by
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hslot : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 120 →
      (∀ i < 8, findWrite 0 (o + i) S₁.mem = some (.reg r, i)) → ∀ i < 8,
      s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 (o + i)) = some (byteOf (reg m r) i) := by
    intro o r ho hv i hi
    have hb := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := rspOf m - 112#64) (sz := 120) rfl ho
      hv i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at hb
    rw [addr_add] at hb
    exact hb
  refine
    { pc := hpc.trans ?_
      ret := hra
      rsp := (hm.regs .rsp _ rsp).trans (hz _)
      rbp := (hm.regs .rbp _ rbp).trans ?_
      rbx := (hm.regs .rbx _ rbx).trans (hz _)
      args := ⟨hm.regs .rdi _ rdi, (hm.regs .rsi _ rsi).trans (hz _), hm.regs .rdx _ rdx, hm.regs .rcx _ rcx,
        hm.regs .r8 _ r8⟩
      df := (hm.df.trans hm0.df.symm).trans hpre.2.1
      word := h5
      pushed := fun i hi ↦ ⟨hslot 64 _ (by decide) (fun i hi ↦ (hsv i hi).1) i hi,
        hslot 72 _ (by decide) (fun i hi ↦ (hsv i hi).2.1) i hi,
        hslot 80 _ (by decide) (fun i hi ↦ (hsv i hi).2.2.1) i hi,
        hslot 88 _ (by decide) (fun i hi ↦ (hsv i hi).2.2.2.1) i hi,
        hslot 96 _ (by decide) (fun i hi ↦ (hsv i hi).2.2.2.2.1) i hi,
        hslot 104 _ (by decide) (fun i hi ↦ (hsv i hi).2.2.2.2.2) i hi⟩
      kept := hm.kept_ro hwf
      same := fun p hp ↦ hm.sameOutside_ro hwf p fun h ↦ hp (written_in rfl rfl hin hpre.1 hpre.2.2.2.1 h) }
  · have hl : (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec).load 2 0 8 = (Kraken.label! "syscall").toBitVec := by
      refine (ProverAsm.Commit.X64.LeafHash.load_of_wordAt (v := (Kraken.label! "syscall").toBitVec.toNat) (by decide)
        ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      show WordAt m.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hsys
    exact (congrArg Int64.ofBitVec hl).trans (Int64.ofBitVec_toBitVec _)
  · show rspOf m - 112#64 + BitVec.ofInt 64 104 = _
    bv_omega

/-- **A caller that finds the word RUNNING gets to the futex wait**, the word then `5`. -/
theorem wait_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : EntryOk rt S σ f m)
    (hr : OnceRunning m.dmem (reg m .rdi)) :
    Eventually (step1 Host.exe) (AtWait k m) ⟨m, Kraken.label! onceCallLabel⟩ := by
  rw [entry_pc hp]
  rcases hr with h1 | h5
  · obtain ⟨hwf, hm⟩ := hpre.entry_match h1 rfl (Host.addrOf (k + 63)).toBitVec
    exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp wait1_eq hwf ⟨rfl, trivial⟩ rfl hm
      ⟨fun s h ↦ .done _ (atWait_of_leaf hpre w1_end hwf hm h (word_five h.1 w1_word)), trivial⟩
  · obtain ⟨hwf, hm⟩ := hpre.entry_match h5 rfl (Host.addrOf (k + 63)).toBitVec
    exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp wait5_eq hwf ⟨rfl, trivial⟩ rfl hm
      ⟨fun s h ↦ .done _ (atWait_of_leaf hpre w5_end hwf hm h (word_left h.1 w5_word h5)), trivial⟩

/-- **After the wait, on a COMPLETE word**: from the return `u` of the wait entered at `s`, RAX `0`, in a memory with
`Once::call`'s frame above its call and the return address as at `s`, the frame data memory and the word `0`, the code
returns to its caller. It writes nothing. -/
theorem resume_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : EntryOk rt S σ f m) {s u : MachineState}
    (hs : AtWait k m s) (hpc : u.pc = retOf s.data) (hrsp : rspOf u.data = rspOf s.data + 8#64)
    (hsv : ∀ g, calleeSaved g = true → u.data.regs.get64 g = s.data.regs.get64 g) (hax : reg u.data .rax = 0#64)
    (hfr : ∀ j, 8 ≤ j → j < 120 → u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j))
    (hfm : Mapped u.data.dmem (rspOf m - 112#64) 120) (h0 : WordAt u.data.dmem (reg m .rdi) 4 0) :
    Eventually (step1 Host.exe) (Returned m 0 (fun _ ↦ False) u) u := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hwf : (envB m u.data).WF := Env.wf_of ⟨⟨hfm, (stack_region hpre.1).2⟩, ⟨h0.1, hpre.2.2.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr hpre.frame_word)
  have hpush : Pushed m u.data.dmem := fun i hi ↦ by
    have h := hs.pushed i hi
    exact ⟨(hfr _ (by omega) (by omega)).trans h.1, (hfr _ (by omega) (by omega)).trans h.2.1,
      (hfr _ (by omega) (by omega)).trans h.2.2.1, (hfr _ (by omega) (by omega)).trans h.2.2.2.1,
      (hfr _ (by omega) (by omega)).trans h.2.2.2.2.1, (hfr _ (by omega) (by omega)).trans h.2.2.2.2.2⟩
  have hm0 : Match (envB m u.data) sResume0 u.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf u.data = (rspOf m - 112#64) + BitVec.ofInt 64 8
      rw [hrsp, hs.rsp, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show u.data.regs.get64 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
      rw [hsv .rbp rfl]
      refine hs.rbp.trans ?_
      bv_omega
    · show u.data.regs.get64 .rbx = reg m .rdi + BitVec.ofInt 64 0
      rw [hsv .rbx rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact hs.rbx
    · exact hax
  have hm : Match (envB m u.data) sResume u.data := (Pushed.match hpush hm0 rfl vars_back).withKnownBytes
    (r := 1) (off := 0) (n := 4) (v := .lit 0) (word_known h0 rfl)
  refine walk_then (st := u) hp resume_eq hwf.toWFRo ⟨trivial, trivial⟩ (hpc.trans hs.ret) hm
    ⟨fun v hv ↦ .done _ ?_, trivial⟩
  obtain ⟨hmv, -, hvpc⟩ := hv
  obtain ⟨vsp, hregs, hmem⟩ := res_regs
  have hsame : ∀ p, v.data.dmem.get? p = u.data.dmem.get? p := fun p ↦ hmv.sameOutside hwf p fun ⟨x, hx, _⟩ ↦ by
    rw [hmem] at hx
    cases hx
  have hof : S + onceFrame = S + 112 := rfl
  refine ⟨hvpc.trans (ret_of (env := envB m u.data) rfl (fun i hi ↦ ?_) hpre.1), ?_, saved_of_vars hmv hregs vars_back,
    hmv.df.trans hm.df.symm, fun p h ↦ by rw [hsame]; exact h, h0.of_agree fun i _ ↦ hsame _, fun p _ ↦ hsame p⟩
  · have e : rspOf m + BitVec.ofNat 64 i = rspOf m - 112#64 + BitVec.ofNat 64 (112 + i) := by
      rw [← addr_add, BitVec.sub_add_cancel]
    have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
    refine Eq.trans ?_ (hs.same _ ?_)
    · rw [e]
      exact hfr _ (by omega) (by omega)
    · rintro (h | h)
      · have h' : InRange (rspOf m - 112#64) 112 (rspOf m + BitVec.ofNat 64 i) := h
        rw [inRange_iff (by omega)] at h'
        omega
      · exact (hpre.2.2.2.2.1 _ h).2 ((scratchRet_iff hpre.1.1.1 htop).mpr (by omega))
  · show v.data.regs.get64 .rsp = _
    rw [hmv.regs .rsp _ vsp]
    show rspOf m - 112#64 + BitVec.ofInt 64 120 = _
    bv_omega

end

#guard_axioms wait_run
#guard_axioms resume_run

end ProverAsm.Runtime.OnceWalk
