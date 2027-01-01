module

public import ProverAsm.Runtime.X64.OnceWait
public import ProverAsm.Runtime.X64.Hrk.Contract
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.OnceWait
public meta import ProverAsm.Runtime.X64.OnceCallWalk
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import ProverAsm.Heavy
-- the states at the ends of the walks to the wait
import all ProverAsm.Runtime.X64.OnceWait

/-!
# A caller of `Once::call` that waits, and what it does after any return of the wait

`OnceWait.lean` has the code to the wait, and the code after a return with RAX `0` on a COMPLETE word. Here the return may be any: RAX negative too.

- `waits_run`: from the entry with the word RUNNING, the code is at its futex wait with all that the code after it reads (`WaitReady`).
- `resumes_run`: from any return of the wait, with the word COMPLETE or RUNNING then, the code returns to its caller or is at its wait again. If RAX is negative it calls
  `__errno_location` and compares the word there with `EINTR`. Both results lead to one of the same two ends.

Both are runs of the code alone. Another thread can write the word between the code's load and the futex call; the kernel then returns with `EAGAIN`, which is again a return
of the wait. No theorem here speaks of that.
-/

namespace ProverAsm.Runtime.OnceWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff scratch_iff toNat_add_of_lt toNat_sub_of_le stackOk_mapped)

@[expose] public section

/-- The state at a return of the wait, and at the call of `__errno_location`, before what memory holds. -/
def sAgain0 : SState := init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0), (.r12, .lit 5)]

/-- What the frame and the word `w` hold: the six pushed registers, and the byte that says "no timeout". -/
def withFrame (w : Nat) (S₀ : SState) : SState := ((withSaves S₀).withKnownBytes 0 40 1 (.lit 0)).withKnownBytes 1 0 4 (.lit w)

/-- The state at the return of `__errno_location`, RAX the address of `errno`. -/
def sErr0 : SState :=
  { init [120, 4, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0), (.r12, .lit 5), (.rax, .ptr 2 0)] with roRegions := [2] }

end

set_option Elab.async false

sym_walk a0W := run OnceCall.code OnceCall.jumpTargets [65] 63 (withFrame 0 sAgain0)
sym_walk a1W := run OnceCall.code OnceCall.jumpTargets [65] 63 (withFrame 1 sAgain0)
sym_walk a5W := run OnceCall.code OnceCall.jumpTargets [65] 63 (withFrame 5 sAgain0)
sym_walk eW := run OnceCall.code OnceCall.jumpTargets [] 65 sAgain0
sym_walk r0W := run OnceCall.code OnceCall.jumpTargets [] 66 (withFrame 0 sErr0)
sym_walk r1W := run OnceCall.code OnceCall.jumpTargets [] 66 (withFrame 1 sErr0)
sym_walk r5W := run OnceCall.code OnceCall.jumpTargets [] 66 (withFrame 5 sErr0)

@[expose] public section

/-- What a walk to the next wait has at its end: the call's arguments, the registers that the code uses after it, and writes below the pushed registers or in the word. -/
def AgainEnd (S₁ : SState) : Prop :=
  (S₁.reg .rsp = some (.ptr 0 0) ∧ S₁.reg .rbp = some (.ptr 0 104) ∧ S₁.reg .rbx = some (.ptr 1 0) ∧ S₁.reg .rdi = some (.lit 202) ∧ S₁.reg .rsi = some (.ptr 1 0) ∧
    S₁.reg .rdx = some (.lit 137) ∧ S₁.reg .rcx = some (.lit 5) ∧ S₁.reg .r8 = some (.lit 0) ∧ S₁.reg .r12 = some (.lit 5) ∧ S₁.reg .r14 = some (.reg .r14) ∧
    S₁.reg .r15 = some (.reg .r15)) ∧ inFrame S₁ = true ∧ (∀ i < 48, findWrite 0 (64 + i) S₁.mem = none) ∧
  (∀ i < 4, findWrite 0 (8 + i) S₁.mem = some (.lit 4294967295, i)) ∧ (findWrite 0 40 S₁.mem = some (.lit 0, 0) ∨ findWrite 0 40 S₁.mem = none)

/-- The word at the next wait is `5`: written, or as it was. -/
def FiveEnd (w : Nat) (S₁ : SState) : Prop := (∀ i < 4, findWrite 1 (0 + i) S₁.mem = some (.lit 5, i)) ∨ w = 5 ∧ ∀ i < 4, findWrite 1 (0 + i) S₁.mem = none

/-- What a walk to the return has at its end: the registers of the entry, and no write. -/
def BackEnd (S₁ : SState) : Prop :=
  S₁.reg .rsp = some (.ptr 0 120) ∧ (S₁.reg .rbx = some (.var 0) ∧ S₁.reg .r12 = some (.var 1) ∧ S₁.reg .r13 = some (.var 2) ∧ S₁.reg .r14 = some (.var 3) ∧
    S₁.reg .r15 = some (.var 4) ∧ S₁.reg .rbp = some (.var 5)) ∧ S₁.mem = []

/-- What the walk to `__errno_location`'s call changes: nothing of these. -/
def SameEnd (S₁ : SState) : Prop :=
  S₁.reg .rsp = some (.ptr 0 8) ∧ S₁.reg .rbp = some (.ptr 0 104) ∧ S₁.reg .rbx = some (.ptr 1 0) ∧ S₁.reg .r12 = some (.lit 5) ∧ S₁.reg .r14 = some (.reg .r14) ∧
    S₁.reg .r15 = some (.reg .r15) ∧ S₁.mem = []

theorem again_ends : AgainEnd a1W.S0 ∧ AgainEnd a5W.S0 ∧ AgainEnd r1W.S0 ∧ AgainEnd r5W.S0 ∧ AgainEnd r5W.S1 :=
  ⟨by unfold AgainEnd; decide +kernel, by unfold AgainEnd; decide +kernel, by unfold AgainEnd; decide +kernel, by unfold AgainEnd; decide +kernel, by unfold AgainEnd; decide +kernel⟩
theorem five_ends : FiveEnd 1 a1W.S0 ∧ FiveEnd 5 a5W.S0 ∧ FiveEnd 1 r1W.S0 ∧ FiveEnd 5 r5W.S0 ∧ FiveEnd 5 r5W.S1 := by unfold FiveEnd; decide +kernel
theorem back_ends : BackEnd a0W.S0 ∧ BackEnd r0W.S0 := by unfold BackEnd; decide +kernel
theorem same_ends : SameEnd a0W.S1 ∧ SameEnd a1W.S1 ∧ SameEnd a5W.S1 := by unfold SameEnd; decide +kernel

/-- At the call of `__errno_location`: RSP at the return address's slot, which is the only write. -/
theorem errno_end : (eW.S0.reg .rsp = some (.ptr 0 0) ∧ eW.S0.reg .rbp = some (.ptr 0 104) ∧ eW.S0.reg .rbx = some (.ptr 1 0) ∧ eW.S0.reg .r12 = some (.lit 5) ∧
    eW.S0.reg .r14 = some (.reg .r14) ∧ eW.S0.reg .r15 = some (.reg .r15)) ∧ (eW.S0.mem.all fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 8)) = true := by decide +kernel

/-- What the walk to the first wait has beside `WaitEnd`. -/
def FirstEnd (S₁ : SState) : Prop :=
  S₁.reg .r12 = some (.lit 5) ∧ S₁.reg .r14 = some (.load 2 0 8) ∧ S₁.reg .r15 = some (.load 3 0 8) ∧ (∀ i < 4, findWrite 0 (8 + i) S₁.mem = some (.lit 4294967295, i)) ∧
    findWrite 0 40 S₁.mem = some (.lit 0, 0)

theorem first_ends : FirstEnd w1W.S0 ∧ FirstEnd w5W.S0 := by unfold FirstEnd; decide +kernel

/-- **The arguments of a futex wait**: `FutexWaitPre` of the thread model (`Runtime/Threads/Design/X64.lean`, a file that no `module` can import), the same by definition. -/
def WaitArgs (m : MachineData) : Prop :=
  (reg m .rdi).toNat = 202 ∧ (reg m .rdx).toNat = 137 ∧ (reg m .rsi).toNat % 4 = 0 ∧ reg m .r8 = 0#64 ∧
    Mapped m.dmem (rspOf m + 8#64) 8 ∧ ∀ j < 4, m.dmem.get? (rspOf m + 8#64 + BitVec.ofNat 64 j) = some 0xff

variable [Host]

/-- **`Once::call`, entered at `m`, is at its futex wait** with all that the wait's contract and the code after it read: `AtWait`, the arguments of the wait (`WaitArgs`: also
the mask of all ones on the stack), the byte that says "no timeout", at `-64(%rbp)`, and three registers: the value that the code expects in the word, and the addresses of
`syscall` and of `__errno_location`. -/
structure WaitReady (k : Nat) (m : MachineData) (s : MachineState) : Prop extends AtWait k m s where
  futex : WaitArgs s.data
  noTimeout : s.data.dmem.get? (rspOf m - 72#64) = some 0
  expected : reg s.data .r12 = 5#64
  syscall : reg s.data .r14 = (Kraken.label! "syscall").toBitVec
  errno : reg s.data .r15 = (Kraken.label! "__errno_location").toBitVec

/-- **The code between two parts of the wait**: at `t` the six pushed registers, the byte "no timeout" and the return address are in the frame, and the registers are as the code
uses them. -/
structure Resting (m : MachineData) (t : MachineData) : Prop where
  rsp : rspOf t = rspOf m - 104#64
  rbp : reg t .rbp = rspOf m - 8#64
  rbx : reg t .rbx = reg m .rdi
  r12 : reg t .r12 = 5#64
  r14 : reg t .r14 = (Kraken.label! "syscall").toBitVec
  r15 : reg t .r15 = (Kraken.label! "__errno_location").toBitVec
  df : t.df = false
  pushed : Pushed m t.dmem
  byte : t.dmem.get? (rspOf m - 72#64) = some 0
  ret : ∀ i < 8, t.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)
  mapped : Mapped t.dmem (rspOf m - 112#64) 120

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m t : MachineData}

/-! ## Bytes that a walk wrote or left -/

section
variable {env : Env} {S₁ : SState} {v : MachineData} {b : BitVec 64} {r sz : Nat}

theorem byte_written (hm : Match env S₁ v) (hb : env.regions[r]? = some (b, sz)) {i j : Nat} {x : Sym} (hi : i < sz) (h : findWrite r i S₁.mem = some (x, j)) :
    v.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf (x.eval env) j) := by
  rw [hm.mem r b sz hb i hi]
  unfold memByte
  rw [h]

theorem byte_left (hm : Match env S₁ v) (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz) (h : findWrite r i S₁.mem = none) :
    v.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  rw [hm.mem r b sz hb i hi]
  unfold memByte
  rw [h]

/-- The word at a wait: `5`. -/
theorem word_after (hm : Match env S₁ v) (hb : env.regions[1]? = some (b, 4)) {w : Nat} (h : FiveEnd w S₁) (hw : WordAt env.mem0 b 4 w) : WordAt v.dmem b 4 5 := by
  rcases h with h | ⟨rfl, h⟩
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have h := h i hi
    rw [Nat.zero_add] at h
    rw [byte_written hm hb hi h]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · refine hw.of_agree fun i hi ↦ ?_
    have h := h i hi
    rw [Nat.zero_add] at h
    exact byte_left hm hb hi h

end

omit [Host] in
private theorem at40 (m : MachineData) : rspOf m - 112#64 + BitVec.ofNat 64 40 = rspOf m - 72#64 := by bv_omega

omit [Host] in
private theorem zero_off (a : BitVec 64) : a + BitVec.ofInt 64 0 = a := by rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

/-- **The wait's arguments**, from the registers and the mask's bytes. -/
theorem futex_pre {env : Env} {S₁ : SState} {s : MachineState} (h : AtWait k m s) (hm : Match env S₁ s.data) (hb : env.regions[0]? = some (rspOf m - 112#64, 120))
    (hwf : env.WFRo) (hmap : Mapped env.mem0 (rspOf m - 112#64) 120) (ha : (reg m .rdi).toNat % 4 = 0)
    (hw : ∀ i < 4, findWrite 0 (8 + i) S₁.mem = some (.lit 4294967295, i)) : WaitArgs s.data := by
  obtain ⟨a1, a2, a3, -, a5⟩ := h.args
  have e : ∀ j, rspOf s.data + 8#64 + BitVec.ofNat 64 j = rspOf m - 112#64 + BitVec.ofNat 64 (8 + j) := fun j ↦ by
    rw [h.rsp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  refine ⟨by rw [a1]; rfl, by rw [a3]; rfl, by rw [a2]; exact ha, a5, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [e]
    exact hm.kept_ro hwf _ (hmap _ (by omega))
  · rw [e, byte_written hm hb (by omega) (hw j hj)]
    have hd : ∀ j < 4, byteOf (BitVec.ofNat 64 4294967295) j = 0xff := by decide
    exact congrArg some (hd j hj)

/-! ## To the first wait -/

/-- A walk's end at the first wait. -/
theorem waitReady_of_leaf (hpre : EntryOk rt S σ f m) (hslot : SlotBound m "__errno_location") (ha : (reg m .rdi).toNat % 4 = 0) {S₁ : SState} (he : WaitEnd S₁) (hf : FirstEnd S₁)
    (hwf : (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec).WFRo) {w : Nat} (hm0 : Match (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec) (sEntry w) m)
    {s : MachineState} (h : Leaf.Holds (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec) k ⟨[], S₁, .callAt (.load 2 0 8) 63⟩ s) (h5 : WordAt s.data.dmem (reg m .rdi) 4 5) :
    WaitReady k m s := by
  have A := atWait_of_leaf hpre he hwf hm0 h h5
  have hm := h.1
  obtain ⟨f12, f14, f15, fm, f0⟩ := hf
  have slot : ∀ (r : Nat) (l : Label), (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec).base r = gotAddr l → WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat →
      (envE m f.toBitVec (Host.addrOf (k + 63)).toBitVec).load r 0 8 = (Kraken.label! l).toBitVec := fun r l hb hw ↦ by
    refine (ProverAsm.Commit.X64.LeafHash.load_of_wordAt (v := (Kraken.label! l).toBitVec.toNat) (by decide) ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hw
  exact { A with
    futex := futex_pre A hm rfl hwf (stack_region hpre.1).1 ha fm
    noTimeout := by
      rw [← at40, byte_written hm (r := 0) rfl (by decide) f0]
      simp [Sym.eval, byteOf]
    expected := hm.regs .r12 _ f12
    syscall := (hm.regs .r14 _ f14).trans (slot 2 _ rfl (hpre.1.2.2.2.2.1.1 "syscall" (by simp [runtimeSyms])).1)
    errno := (hm.regs .r15 _ f15).trans (slot 3 _ rfl hslot) }

/-- **A caller that finds the word RUNNING gets to its futex wait**, with all that the code after it reads. The word is at a multiple of 4, and the GOT slot holds
`__errno_location`. -/
theorem waits_run (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : EntryOk rt S σ f m) (hslot : SlotBound m "__errno_location") (ha : (reg m .rdi).toNat % 4 = 0)
    (hr : OnceRunning m.dmem (reg m .rdi)) : Eventually (step1 Host.exe) (WaitReady k m) ⟨m, Kraken.label! onceCallLabel⟩ := by
  rw [entry_pc hp]
  rcases hr with h1 | h5
  · obtain ⟨hwf, hm⟩ := hpre.entry_match h1 rfl (Host.addrOf (k + 63)).toBitVec
    exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp wait1_eq hwf ⟨rfl, trivial⟩ rfl hm
      ⟨fun s h ↦ .done _ (waitReady_of_leaf hpre hslot ha w1_end first_ends.1 hwf hm h (word_five h.1 w1_word)), trivial⟩
  · obtain ⟨hwf, hm⟩ := hpre.entry_match h5 rfl (Host.addrOf (k + 63)).toBitVec
    exact walk_then (st := ⟨m, Host.addrOf (k + 0)⟩) hp wait5_eq hwf ⟨rfl, trivial⟩ rfl hm
      ⟨fun s h ↦ .done _ (waitReady_of_leaf hpre hslot ha w5_end first_ends.2 hwf hm h (word_left h.1 w5_word h5)), trivial⟩

/-! ## After a return of the wait -/

/-- The entry in another memory. -/
abbrev inMem (m : MachineData) (d : DataMem) : MachineData := { m with dmem := d }

/-- The environment of the walks after the wait, from the machine `t`. -/
abbrev envA (m t : MachineData) (ret : BitVec 64) : Env := Env.ofMachine t [(rspOf m - 112#64, 120), (reg m .rdi, 4)] (savedVars m) ret

/-- The same with the 4 bytes of `errno`, read only. -/
abbrev envR (m t : MachineData) (e ret : BitVec 64) : Env :=
  { Env.ofMachine t [(rspOf m - 112#64, 120), (reg m .rdi, 4), (e, 4)] (savedVars m) ret with roRegions := [2] }

/-- The registers that the walks know. -/
theorem Resting.regs (h : Resting m t) : rspOf t = (rspOf m - 112#64) + BitVec.ofInt 64 8 ∧ reg t .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104 ∧
    reg t .rbx = reg m .rdi + BitVec.ofInt 64 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.rsp]
    bv_omega
  · rw [h.rbp]
    bv_omega
  · rw [h.rbx, zero_off]

/-- What memory holds, in a walk's state. -/
theorem Resting.frame (h : Resting m t) {env : Env} {S₀ : SState} (hm : Match env S₀ t) (h0 : env.mem0 = t.dmem) (hb0 : env.base 0 = rspOf m - 112#64) (hb1 : env.base 1 = reg m .rdi)
    (hv : ∀ i, env.vars i = savedVars m i) {w : Nat} (hw : WordAt t.dmem (reg m .rdi) 4 w) (hwv : (BitVec.ofNat 64 w).toNat = w) : Match env (withFrame w S₀) t := by
  have hp : Pushed m env.mem0 := h0 ▸ h.pushed
  refine ((hp.match hm hb0 ⟨hv 0, hv 1, hv 2, hv 3, hv 4, hv 5⟩).withKnownBytes fun i hi ↦ ?_).withKnownBytes fun i hi ↦ ?_
  · obtain rfl : i = 0 := by omega
    rw [hb0, h0, at40, h.byte]
    simp [Sym.eval, byteOf]
  · rw [hb1, h0]
    exact word_known hw hwv i hi

theorem Resting.match0 (h : Resting m t) (ret : BitVec 64) : Match (envA m t ret) sAgain0 t := by
  obtain ⟨h1, h2, h3⟩ := h.regs
  exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h1, h2, h3, h.r12, trivial⟩ trivial trivial trivial

theorem envA_wf (hpre : EntryOk rt S σ f m) (hmap : Mapped t.dmem (rspOf m - 112#64) 120) (hw : Mapped t.dmem (reg m .rdi) 4) (ret : BitVec 64) : (envA m t ret).WF :=
  Env.wf_of ⟨⟨hmap, (stack_region hpre.1).2⟩, ⟨hw, hpre.2.2.2.1⟩, trivial⟩ (List.pairwise_pair.mpr hpre.frame_word)

/-- **A walk's end at the next wait**, from the machine `t`. -/
theorem wait_of_end (hpre : EntryOk rt S σ f m) (ha : (reg m .rdi).toNat % 4 = 0) (h : Resting m t) {env : Env} (h0 : env.mem0 = t.dmem) (hreg : ∀ r, env.regs r = reg t r)
    (hdf : env.df = t.df) (hb0 : env.regions[0]? = some (rspOf m - 112#64, 120)) (hb1 : env.regions[1]? = some (reg m .rdi, 4)) (hwf : env.WFRo) {S₁ : SState} (he : AgainEnd S₁)
    {w : Nat} (h5 : FiveEnd w S₁) (hw : WordAt t.dmem (reg m .rdi) 4 w) {cs : List (SBool × Bool)} {s : MachineState} (hl : Leaf.Holds env k ⟨cs, S₁, .callAt (.reg .r14) 63⟩ s) :
    WaitReady k (inMem m t.dmem) s := by
  obtain ⟨hm, -, hpc, hra⟩ := hl
  obtain ⟨⟨rsp, rbp, rbx, rdi, rsi, rdx, rcx, r8, r12, r14, r15⟩, hin, hsv, hmask, h40⟩ := he
  have b0 : env.base 0 = rspOf m - 112#64 := by unfold Env.base; rw [hb0]; rfl
  have b1 : env.base 1 = reg m .rdi := by unfold Env.base; rw [hb1]; rfl
  have p0 : ∀ o : Int, (Sym.ptr 0 o).eval env = rspOf m - 112#64 + BitVec.ofInt 64 o := fun o ↦ congrArg (· + BitVec.ofInt 64 o) b0
  have p1 : ∀ o : Int, (Sym.ptr 1 o).eval env = reg m .rdi + BitVec.ofInt 64 o := fun o ↦ congrArg (· + BitVec.ofInt 64 o) b1
  have keep : ∀ o, 64 ≤ o → o < 112 → s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 o) = t.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 o) := fun o h1 h2 ↦ by
    have h := hsv (o - 64) (by omega)
    rw [show 64 + (o - 64) = o by omega] at h
    exact (byte_left hm hb0 (by omega) h).trans (by rw [h0])
  have A : AtWait k (inMem m t.dmem) s :=
    { pc := hpc.trans ((congrArg Int64.ofBitVec ((hreg .r14).trans h.r14)).trans (Int64.ofBitVec_toBitVec _))
      ret := hra
      rsp := (hm.regs .rsp _ rsp).trans ((p0 0).trans (zero_off _))
      rbp := (hm.regs .rbp _ rbp).trans ((p0 104).trans (by show _ = rspOf m - 8#64; bv_omega))
      rbx := (hm.regs .rbx _ rbx).trans ((p1 0).trans (zero_off _))
      args := ⟨hm.regs .rdi _ rdi, (hm.regs .rsi _ rsi).trans ((p1 0).trans (zero_off _)), hm.regs .rdx _ rdx, hm.regs .rcx _ rcx, hm.regs .r8 _ r8⟩
      df := hm.df.trans (hdf.trans h.df)
      word := word_after hm hb1 h5 (h0 ▸ hw)
      pushed := fun i hi ↦ by
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.pushed i hi
        exact ⟨(keep _ (by omega) (by omega)).trans p1, (keep _ (by omega) (by omega)).trans p2, (keep _ (by omega) (by omega)).trans p3, (keep _ (by omega) (by omega)).trans p4, (keep _ (by omega) (by omega)).trans p5, (keep _ (by omega) (by omega)).trans p6⟩
      kept := h0 ▸ hm.kept_ro hwf
      same := h0 ▸ fun p hp ↦ hm.sameOutside_ro hwf p fun h ↦ hp (written_in hb0 hb1 hin hpre.1 hpre.2.2.2.1 h) }
  exact { A with
    futex := futex_pre A hm hb0 hwf (h0 ▸ h.mapped) ha hmask
    noTimeout := by
      show s.data.dmem.get? (rspOf m - 72#64) = some 0
      rw [← at40]
      rcases h40 with h40 | h40
      · rw [byte_written hm hb0 (by decide) h40]
        simp [Sym.eval, byteOf]
      · rw [byte_left hm hb0 (by decide) h40, h0, at40]
        exact h.byte
    expected := hm.regs .r12 _ r12
    syscall := (hm.regs .r14 _ r14).trans ((hreg .r14).trans h.r14)
    errno := (hm.regs .r15 _ r15).trans ((hreg .r15).trans h.r15) }

/-- **A walk's end at the return**, from the machine `t`: nothing is written. -/
theorem back_of_end (hpre : EntryOk rt S σ f m) (h : Resting m t) {env : Env} (h0 : env.mem0 = t.dmem) (hdf : env.df = t.df) (hb0 : env.regions[0]? = some (rspOf m - 112#64, 120))
    (hv : ∀ i, env.vars i = savedVars m i) (hwf : env.WFRo) {S₁ : SState} (he : BackEnd S₁) (hw : WordAt t.dmem (reg m .rdi) 4 0) {cs : List (SBool × Bool)} {s : MachineState} {pc : Int64}
    (hl : Leaf.Holds env k ⟨cs, S₁, .ret (.load 0 112 8)⟩ s) : Returned m 0 (fun _ ↦ False) ⟨t, pc⟩ s := by
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨rsp, hregs, hmem⟩ := he
  have b0 : env.base 0 = rspOf m - 112#64 := by unfold Env.base; rw [hb0]; rfl
  have same : ∀ p, s.data.dmem.get? p = t.dmem.get? p := fun p ↦ (hm.sameOutside_ro hwf p fun ⟨x, hx, _⟩ ↦ by
    rw [hmem] at hx
    cases hx).trans (by rw [h0])
  refine ⟨hpc.trans (ret_of (env := env) b0 (fun i hi ↦ by rw [h0]; exact h.ret i hi) hpre.1), ?_, saved_of_vars hm hregs ⟨hv 0, hv 1, hv 2, hv 3, hv 4, hv 5⟩, hm.df.trans hdf,
    fun p hp ↦ by rw [same]; exact hp, hw.of_agree fun i _ ↦ same _, fun p _ ↦ same p⟩
  show s.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ rsp]
  refine (congrArg (· + BitVec.ofInt 64 120) b0).trans ?_
  bv_omega

/-- **The two ends after a return of the wait**, the code resting at `t`: the word is COMPLETE and the code returned, or it is RUNNING and the code waits again. -/
@[expose] def Ends (k : Nat) (m t : MachineData) (v : MachineState) : Prop :=
  (WordAt t.dmem (reg m .rdi) 4 0 ∧ Returned m 0 (fun _ ↦ False) ⟨t, v.pc⟩ v) ∨ (OnceRunning t.dmem (reg m .rdi) ∧ WaitReady k (inMem m t.dmem) v)

/-- **From `__errno_location`'s return**, whatever `errno` holds. Its 4 bytes are off the call's stack and off the word. -/
theorem errno_back (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : EntryOk rt S σ f m) (ha : (reg m .rdi).toNat % 4 = 0) (h : Resting m t) {e : BitVec 64} (he : reg t .rax = e)
    (e1 : Mapped t.dmem e 4) (e2 : NoWrap e 4)
    (e3 : ∀ i < 4, ¬ scratchRet m (S + onceFrame) (e + BitVec.ofNat 64 i) ∧ ¬ InRange (reg m .rdi) 4 (e + BitVec.ofNat 64 i)) (hword : WordAt t.dmem (reg m .rdi) 4 0 ∨ OnceRunning t.dmem (reg m .rdi)) :
    Eventually (step1 Host.exe) (Ends k m t) ⟨t, Host.addrOf (k + 66)⟩ := by
  have hmw : Mapped t.dmem (reg m .rdi) 4 := by
    rcases hword with h | h | h <;> exact h.1
  have a02 : Apart (rspOf m - 112#64) 120 e 4 := apart_of_no_byte (by decide) (by decide) (stack_region hpre.1).2 fun i hi hin ↦ (e3 i hi).1 (stack_in hpre.1 hin)
  have a12 : Apart (reg m .rdi) 4 e 4 := apart_of_no_byte (by decide) (by decide) hpre.2.2.2.1 fun i hi hin ↦ (e3 i hi).2 hin
  have hwf : (envR m t e (Host.addrOf (k + 63)).toBitVec).WFRo := by
    refine Env.wf_of_ro ⟨⟨h.mapped, (stack_region hpre.1).2⟩, ⟨hmw, hpre.2.2.2.1⟩, ⟨e1, e2⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hpre.frame_word
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a02
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm hpre.frame_word
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a12
    | 0, _ + 3, _, hb' => nomatch hb'
    | 1, _ + 3, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
    | _ + 3, _, hb, _ => nomatch hb
  have hm0 : Match (envR m t e (Host.addrOf (k + 63)).toBitVec) sErr0 t := by
    obtain ⟨h1, h2, h3⟩ := h.regs
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨h1, h2, h3, h.r12, he.trans (zero_off e).symm, trivial⟩ trivial trivial trivial
  have E := again_ends
  have V := five_ends
  rcases hword with hw | hw | hw
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 66)⟩) hp r0W hwf ⟨trivial, trivial, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inl ⟨hw, back_of_end hpre h rfl rfl rfl (fun _ ↦ rfl) hwf back_ends.2 hw hs⟩),
        fun s hs ↦ .done _ (.inl ⟨hw, back_of_end hpre h rfl rfl rfl (fun _ ↦ rfl) hwf back_ends.2 hw hs⟩), trivial⟩
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 66)⟩) hp r1W hwf ⟨rfl, rfl, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inr ⟨.inl hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf E.2.2.1 V.2.2.1 hw hs⟩),
        fun s hs ↦ .done _ (.inr ⟨.inl hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf E.2.2.1 V.2.2.1 hw hs⟩), trivial⟩
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 66)⟩) hp r5W hwf ⟨rfl, rfl, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inr ⟨.inr hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf E.2.2.2.1 V.2.2.2.1 hw hs⟩),
        fun s hs ↦ .done _ (.inr ⟨.inr hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf E.2.2.2.2 V.2.2.2.2 hw hs⟩), trivial⟩

/-- The code at the call of `__errno_location`, with the registers and the memory of `t`. -/
structure AtErrno (k : Nat) (m t : MachineData) (x : MachineState) : Prop where
  pc : x.pc = Host.addrOf (k + 65)
  rest : Resting m x.data
  same : ∀ p, x.data.dmem.get? p = t.dmem.get? p

theorem errno_of_end (h : Resting m t) {ret : BitVec 64} (hwf : (envA m t ret).WF) {S₁ : SState} (he : SameEnd S₁) {cs : List (SBool × Bool)} {x : MachineState}
    (hl : Leaf.Holds (envA m t ret) k ⟨cs, S₁, .at 65⟩ x) : AtErrno k m t x := by
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨rsp, rbp, rbx, r12, r14, r15, hmem⟩ := he
  have same : ∀ p, x.data.dmem.get? p = t.dmem.get? p := fun p ↦ hm.sameOutside hwf p fun ⟨y, hy, _⟩ ↦ by
    rw [hmem] at hy
    cases hy
  refine ⟨hpc, ⟨(hm.regs .rsp _ rsp).trans ?_, (hm.regs .rbp _ rbp).trans ?_, (hm.regs .rbx _ rbx).trans (zero_off _), hm.regs .r12 _ r12, (hm.regs .r14 _ r14).trans h.r14,
    (hm.regs .r15 _ r15).trans h.r15, hm.df.trans h.df, fun i hi ↦ ?_, (same _).trans h.byte, fun i hi ↦ (same _).trans (h.ret i hi), fun i hi ↦ by rw [same]; exact h.mapped i hi⟩, same⟩
  · show rspOf m - 112#64 + BitVec.ofInt 64 8 = _
    bv_omega
  · show rspOf m - 112#64 + BitVec.ofInt 64 104 = _
    bv_omega
  · simp only [same]
    exact h.pushed i hi

/-- **From a return of the wait, the code is at one of its two ends, or at the call of `__errno_location`.** Nothing is said of RAX. -/
theorem wait_back (hp : NativeRustcX64.Placed OnceCall.code k) (hpre : EntryOk rt S σ f m) (ha : (reg m .rdi).toNat % 4 = 0) (h : Resting m t)
    (hword : WordAt t.dmem (reg m .rdi) 4 0 ∨ OnceRunning t.dmem (reg m .rdi)) :
    Eventually (step1 Host.exe) (fun v ↦ Ends k m t v ∨ AtErrno k m t v) ⟨t, Host.addrOf (k + 63)⟩ := by
  have hmw : Mapped t.dmem (reg m .rdi) 4 := by
    rcases hword with h | h | h <;> exact h.1
  have hwf := envA_wf hpre h.mapped hmw (Host.addrOf (k + 63)).toBitVec
  have hm0 := h.match0 (Host.addrOf (k + 63)).toBitVec
  have E := again_ends
  have V := five_ends
  have Q := same_ends
  rcases hword with hw | hw | hw
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 63)⟩) hp a0W hwf.toWFRo ⟨trivial, trivial, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inl (.inl ⟨hw, back_of_end hpre h rfl rfl rfl (fun _ ↦ rfl) hwf.toWFRo back_ends.1 hw hs⟩)), fun s hs ↦ .done _ (.inr (errno_of_end h hwf Q.1 hs)), trivial⟩
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 63)⟩) hp a1W hwf.toWFRo ⟨rfl, trivial, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inl (.inr ⟨.inl hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf.toWFRo E.1 V.1 hw hs⟩)), fun s hs ↦ .done _ (.inr (errno_of_end h hwf Q.2.1 hs)), trivial⟩
  · have hm := h.frame hm0 rfl rfl rfl (fun _ ↦ rfl) hw rfl
    exact walk_then (st := ⟨t, Host.addrOf (k + 63)⟩) hp a5W hwf.toWFRo ⟨rfl, trivial, trivial⟩ rfl hm
      ⟨fun s hs ↦ .done _ (.inl (.inr ⟨.inr hw, wait_of_end hpre ha h rfl (fun _ ↦ rfl) rfl rfl rfl hwf.toWFRo E.2.1 V.2.1 hw hs⟩)), fun s hs ↦ .done _ (.inr (errno_of_end h hwf Q.2.2 hs)), trivial⟩

/-! ## The stack below the frame -/

/-- **`EntryOk` in another memory** that differs on the call's stack only. -/
theorem EntryOk.of_stack (h : EntryOk rt S σ f m) {d : DataMem} (hk : Kept m.dmem d) (hs : SameOutside m.dmem d (scratch m (S + onceFrame))) : EntryOk rt S σ f (inMem m d) := by
  obtain ⟨⟨hst, hinv, hla, hsc, hg, hgo⟩, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have ret : ∀ p, scratch m (S + onceFrame) p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [scratch_iff hst.1] at hp
    rw [scratchRet_iff hst.1 hst.2.1]
    omega
  refine ⟨⟨⟨hst.1, hst.2.1, fun i hi ↦ hk _ (hst.2.2 i hi)⟩, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦ hsc p (ret p h) hp, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, hsc,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi h ↦ hgo l hl i hi (ret _ h), hgo⟩, h2, h3, h4, h5, h6,
    h7.of_agree fun i hi ↦ hs _ fun h ↦ (h9 _ (inRange_add hi)).1 (ret _ h), h8, h9, ⟨fun i hi ↦ hk _ (h10.1 i hi), h10.2⟩, h11⟩

/-- **A call from the code**, its return address at the frame's start: the runtime's premises with `S` bytes of stack. -/
theorem EntryOk.callee (h : EntryOk rt S σ f m) {c : MachineData} (hrsp : rspOf c = rspOf m - 112#64) (hk : Kept m.dmem c.dmem) (hs : SameOutside m.dmem c.dmem (onceFrameAt m)) :
    RtPre rt S σ c ∧ (rspOf c).toNat % 16 = 8 := by
  obtain ⟨hrt, -, hal, -⟩ := h
  obtain ⟨h112, hR, htop⟩ := frame_toNat hrt
  obtain ⟨hst, hinv, hla, hsc, hg, hgo⟩ := hrt
  have hof : S + onceFrame = S + 112 := rfl
  have hR' := hst.1
  have hsr : ∀ p, scratchRet c S p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp] at hp
    rw [scratchRet_iff hR' htop]
    omega
  have fr : ∀ p, onceFrameAt m p → scratchRet m (S + onceFrame) p := fun p hp ↦ (frame_scratch ⟨hst, hinv, hla, hsc, hg, hgo⟩ hp).2
  refine ⟨⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ hk _ (stackOk_mapped hst ?_)⟩, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦ hsc p (fr p h) hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ hsc p (hsr p hp), ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi h ↦ hgo l hl i hi (fr _ h),
    fun l hl i hi hp ↦ hgo l hl i hi (hsr _ hp)⟩, by rw [hrsp]; omega⟩
  have hb : (rspOf c - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - 112 - S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hrsp]; omega), hrsp, h112]
  rw [scratchRet_iff hR' htop, toNat_add_of_lt (by omega), hb]
  omega

/-! ## Any return -/

/-- **After any return `u` of the wait**, in the memory `u` has, with the runtime at `σ'`: if the word is COMPLETE, the code returns to its caller; if it is RUNNING, the code is at
its wait again, for the same call in a memory `d` that differs from `u`'s on the call's stack only. Nothing is said of RAX. -/
theorem resumes_run (hp : NativeRustcX64.Placed OnceCall.code k) {σ' : RtState} {e : BitVec 64} {s u : MachineState} (hpre : EntryOk rt S σ f m) (ha : (reg m .rdi).toNat % 4 = 0)
    (hs : WaitReady k m s) (hnow : EntryOk rt S σ' f (inMem m u.data.dmem)) (herr : Hrk.ErrnoLocationSpec rt S e) (hpc : u.pc = retOf s.data) (hrsp : rspOf u.data = rspOf s.data + 8#64)
    (hdf : u.data.df = false) (hsv : ∀ g, calleeSaved g = true → u.data.regs.get64 g = s.data.regs.get64 g)
    (hfr : ∀ j, 8 ≤ j → j < 120 → u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) = s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j))
    (hword : WordAt u.data.dmem (reg m .rdi) 4 0 ∨ OnceRunning u.data.dmem (reg m .rdi)) :
    Eventually (step1 Host.exe) (fun v ↦ (WordAt u.data.dmem (reg m .rdi) 4 0 ∧ Returned m 0 (scratch m (S + onceFrame)) u v) ∨
      (OnceRunning u.data.dmem (reg m .rdi) ∧ ∃ d, Kept u.data.dmem d ∧ SameOutside u.data.dmem d (scratch m (S + onceFrame)) ∧ EntryOk rt S σ' f (inMem m d) ∧
        WaitReady k (inMem m d) v)) u := by
  obtain ⟨h112, hR, htop⟩ := frame_toNat hpre.1
  have hof : S + onceFrame = S + 112 := rfl
  have hR' := hpre.1.1.1
  have slot : ∀ i < 8, rspOf m + BitVec.ofNat 64 i = rspOf m - 112#64 + BitVec.ofNat 64 (112 + i) := fun i _ ↦ by rw [← addr_add, BitVec.sub_add_cancel]
  have retS : ∀ i < 8, s.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_of_lt (by omega)
    refine hs.same _ ?_
    rintro (h | h)
    · have h' : InRange (rspOf m - 112#64) 112 (rspOf m + BitVec.ofNat 64 i) := h
      rw [inRange_iff (by omega)] at h'
      omega
    · exact (hpre.2.2.2.2.1 _ h).2 ((scratchRet_iff hR' htop).mpr (by omega))
  have R : Resting m u.data :=
    { rsp := by rw [hrsp, hs.rsp]; bv_omega
      rbp := (hsv .rbp rfl).trans hs.rbp
      rbx := (hsv .rbx rfl).trans hs.rbx
      r12 := (hsv .r12 rfl).trans hs.expected
      r14 := (hsv .r14 rfl).trans hs.syscall
      r15 := (hsv .r15 rfl).trans hs.errno
      df := hdf
      pushed := fun i hi ↦ by
        have h := hs.pushed i hi
        exact ⟨(hfr _ (by omega) (by omega)).trans h.1, (hfr _ (by omega) (by omega)).trans h.2.1, (hfr _ (by omega) (by omega)).trans h.2.2.1,
          (hfr _ (by omega) (by omega)).trans h.2.2.2.1, (hfr _ (by omega) (by omega)).trans h.2.2.2.2.1, (hfr _ (by omega) (by omega)).trans h.2.2.2.2.2⟩
      byte := by rw [← at40, hfr 40 (by decide) (by decide), at40]; exact hs.noTimeout
      ret := fun i hi ↦ by rw [slot i hi, hfr _ (by omega) (by omega), ← slot i hi]; exact retS i hi
      mapped := (stack_region hnow.1).1 }
  have hu : u = ⟨u.data, Host.addrOf (k + 63)⟩ := by
    rw [← (show u.pc = _ from hpc.trans hs.ret)]
  have run := wait_back hp hpre ha R hword
  rw [← hu] at run
  refine Eventually.bind run fun x hx ↦ ?_
  rcases hx with (⟨hw, hr⟩ | ⟨hw, hr⟩) | hx
  · exact .done _ (.inl ⟨hw, hr.pc, hr.rsp, hr.saved, hr.df, hr.kept, hr.word, fun p hp ↦ hr.same p fun h ↦ hp (h.imp_right False.elim)⟩)
  · exact .done _ (.inr ⟨hw, _, fun _ h ↦ h, fun _ _ ↦ rfl, hnow, hr⟩)
  -- The call of `__errno_location`.
  have hwf := envA_wf (t := x.data) hpre hx.rest.mapped (fun i hi ↦ by
    rw [hx.same]
    rcases hword with h | h | h <;> exact h.1 i hi) (Host.addrOf (k + 66)).toBitVec
  have hx' : x = ⟨x.data, Host.addrOf (k + 65)⟩ := by
    rw [← (show x.pc = _ from hx.pc)]
  rw [hx']
  refine walk_then (st := ⟨x.data, Host.addrOf (k + 65)⟩) hp eW hwf.toWFRo ⟨rfl, trivial⟩ rfl (hx.rest.match0 _) ⟨fun c hc ↦ ?_, trivial⟩
  obtain ⟨hmc, -, hcpc, hcra⟩ := hc
  obtain ⟨⟨crsp, crbp, crbx, c12, c14, c15⟩, hin⟩ := errno_end
  have hcr : rspOf c.data = rspOf m - 112#64 := (hmc.regs .rsp _ crsp).trans (zero_off _)
  have wr : ∀ p, Written (envA m x.data (Host.addrOf (k + 66)).toBitVec) eW.S0 p → (rspOf m - 112#64).toNat ≤ p.toNat ∧ p.toNat < (rspOf m - 112#64).toNat + 8 := fun p ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ by
    have hw' := List.all_eq_true.mp hin w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    rw [hw'.1] at hb
    cases hb
    omega
  have sc : ∀ p, ¬ ((rspOf m - 112#64).toNat ≤ p.toNat ∧ p.toNat < (rspOf m - 112#64).toNat + 8) → c.data.dmem.get? p = u.data.dmem.get? p := fun p hp ↦
    (hmc.sameOutside hwf p fun h ↦ hp (wr p h)).trans (hx.same p)
  have kc : Kept u.data.dmem c.data.dmem := fun p h ↦ hmc.kept hwf p (by show (x.data.dmem.get? p).isSome; rw [hx.same]; exact h)
  have frame8 : ∀ p : BitVec 64, (rspOf m - 112#64).toNat ≤ p.toNat ∧ p.toNat < (rspOf m - 112#64).toNat + 8 → onceFrameAt m p := fun p hp ↦ by
    show InRange (rspOf m - 112#64) 112 p
    rw [inRange_iff (by omega)]
    omega
  obtain ⟨crt, cal⟩ := hnow.callee (c := c.data) hcr kc fun p hp ↦ sc p fun h ↦ hp (frame8 p h)
  have hc' : c = ⟨c.data, Kraken.label! "__errno_location"⟩ := by
    rw [← (show c.pc = _ from hcpc.trans ((congrArg Int64.ofBitVec hx.rest.r15).trans (Int64.ofBitVec_toBitVec _)))]
  have cdf : c.data.df = false := hmc.df.trans hx.rest.df
  have call := herr σ' c.data ⟨crt, cdf, cal⟩
  rw [← hc'] at call
  refine Eventually.bind call fun y hy ↦ ?_
  obtain ⟨ypc, yrsp, ⟨ysame, ysaved⟩, yax, yown, ydf⟩ := hy
  have low : ∀ p, scratch c.data S p → (rspOf m).toNat - 112 - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 112 := fun p hp ↦ by
    rw [scratch_iff (by rw [hcr]; omega), hcr] at hp
    omega
  -- From the wait's return to `__errno_location`'s, memory changes below the seventh word of the frame only.
  have same : ∀ p : BitVec 64, ¬ ((rspOf m).toNat - 112 - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 104) → y.data.dmem.get? p = u.data.dmem.get? p := fun p hp ↦
    (ysame p fun h ↦ by have := low p h; omega).trans (sc p (by omega))
  have hk : Kept u.data.dmem y.data.dmem := fun p h ↦ ysaved.2 p (kc p h)
  have inS : ∀ p : BitVec 64, (rspOf m).toNat - 112 - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 104 → scratch m (S + onceFrame) p := fun p hp ↦ (scratch_iff hR').mpr (by omega)
  have inR : ∀ p : BitVec 64, (rspOf m).toNat - 112 - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 104 → scratchRet m (S + onceFrame) p := fun p hp ↦ (scratchRet_iff hR' htop).mpr (by omega)
  have at8 : ∀ j, 8 ≤ j → j < 120 → y.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) = u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) := fun j h1 h2 ↦
    same _ (by rw [toNat_add_of_lt (by omega)]; omega)
  have wsame : ∀ i < 4, y.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = u.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := fun i hi ↦
    same _ fun h ↦ (hpre.2.2.2.2.1 _ (inRange_add hi)).2 (inR _ h)
  have R' : Resting m y.data :=
    { rsp := by rw [yrsp, hcr]; bv_omega
      rbp := (ysaved.1 .rbp rfl).trans ((hmc.regs .rbp _ crbp).trans (by show rspOf m - 112#64 + BitVec.ofInt 64 104 = _; bv_omega))
      rbx := (ysaved.1 .rbx rfl).trans ((hmc.regs .rbx _ crbx).trans (zero_off _))
      r12 := (ysaved.1 .r12 rfl).trans (hmc.regs .r12 _ c12)
      r14 := (ysaved.1 .r14 rfl).trans ((hmc.regs .r14 _ c14).trans hx.rest.r14)
      r15 := (ysaved.1 .r15 rfl).trans ((hmc.regs .r15 _ c15).trans hx.rest.r15)
      df := ydf
      pushed := fun i hi ↦ by
        have h := R.pushed i hi
        exact ⟨(at8 _ (by omega) (by omega)).trans h.1, (at8 _ (by omega) (by omega)).trans h.2.1, (at8 _ (by omega) (by omega)).trans h.2.2.1,
          (at8 _ (by omega) (by omega)).trans h.2.2.2.1, (at8 _ (by omega) (by omega)).trans h.2.2.2.2.1, (at8 _ (by omega) (by omega)).trans h.2.2.2.2.2⟩
      byte := by rw [← at40, at8 40 (by decide) (by decide), at40]; exact R.byte
      ret := fun i hi ↦ by rw [slot i hi, at8 _ (by omega) (by omega), ← slot i hi]; exact R.ret i hi
      mapped := fun i hi ↦ hk _ (R.mapped i hi) }
  have hnow' : EntryOk rt S σ' f (inMem m y.data.dmem) := hnow.of_stack hk fun p hp ↦ same p fun h ↦ hp (inS p h)
  have hy' : y = ⟨y.data, Host.addrOf (k + 66)⟩ := by
    rw [← (show y.pc = _ from ypc.trans hcra)]
  have last := errno_back hp hpre ha (t := y.data) R' yax yown.1 yown.2.1
    (fun i hi ↦ ⟨fun h ↦ hnow.1.2.2.2.1 _ h (yown.2.2 i hi), fun h ↦ (hnow.2.2.2.2.1 _ h).1 (yown.2.2 i hi)⟩) (hword.imp (fun h ↦ h.of_agree wsame) fun h ↦ h.imp (fun h ↦ h.of_agree wsame) fun h ↦ h.of_agree wsame)
  rw [← hy'] at last
  refine last.mono fun v hv ↦ ?_
  have back : ∀ {w}, WordAt y.data.dmem (reg m .rdi) 4 w → WordAt u.data.dmem (reg m .rdi) 4 w := fun h ↦ h.of_agree fun i hi ↦ (wsame i hi).symm
  rcases hv with ⟨hw, hr⟩ | ⟨hw, hr⟩
  · exact .inl ⟨back hw, hr.pc, hr.rsp, hr.saved, hr.df.trans (ydf.trans hdf.symm), fun p h ↦ hr.kept p (hk p h), hr.word,
      fun p hp ↦ (hr.same p fun h ↦ hp (h.imp_right False.elim)).trans (same p fun h ↦ hp (.inr (inS p h)))⟩
  · exact .inr ⟨hw.imp back back, _, hk, fun p hp ↦ same p fun h ↦ hp (inS p h), hnow', hr⟩

end

#guard_axioms waits_run
#guard_axioms resumes_run

end ProverAsm.Runtime.OnceWalk
