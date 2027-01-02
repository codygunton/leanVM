import ProverX64V3Clmul.Runtime.Witness.Joint.Field
import ProverX64V3Clmul.Shim.P04.Entry
import ProverX64V3Clmul.Shim.P04.Memory
import ProverAsm.Witness.LayoutBuild
import ProverAsm.Witness.TwoState
import ProverAsm.Witness.CallState

/-!
# P.04's premises hold together on the joint host

- `p04_entry_joint` (`p04_entry`): Prove's entry at the first call of a process, the state `mJ` (`EntryProve.mP`): the
  caller's arguments of a program of one instruction (`ShimCall`), the runtime, and the loaded image. The runtime has 64
  bytes of stack. The case of a later call (`CallImage` with `ReadyState`) is not in it.
- `p04_powers_joint`, `p04_padding_joint`, `p04_copy_joint`, `p04_free_joint` (`p04_memory`): for each of the four calls
  in `prove_execution`, one state at the call's directive that meets all its premises, and the call's return. The states
  have the memory of a process with a pool of two threads (`TwoState.dT`), RSP `0x20100000`, and the call's data in the
  frame and at `0x20002000`. They are not shown to be states of a run.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.EntryLoaded (argR wInput stackE retE nat_ofNat nat_add)
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState
open ProverAsm.Witness.Commit (Ent w)
open ProverX64V3Clmul.Shim.P04 Wave0.Runtime

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

theorem clauses_joint : EntryProve.EntryClauses proveImageAll (wrt 64) σ0 EntryProve.tbP (EntryProve.tbP + addrOf workerIdDtpoffLabel)
    (startOf cellsAt scratchDtpoffLabel) 64 stackE 1 wInput argR σ0.own 0#64 0 mJ retE :=
  EntryProve.entry_clauses factsS (stand_contracts (Nat.le_refl 64) 64).1.1 cj

/-- The caller's part of the entry, at Prove's label. -/
theorem shimCall_joint : ShimCall .prove stackE wInput argR 0#64 0 retE ⟨mJ, Kraken.label! ProverAsm.Statement.proveLabel⟩ := by
  have h := clauses_joint
  exact ⟨rfl, h.input, h.output, h.stack, h.align, h.df, h.ret, fun p hp => ⟨(h.areas p hp).1, (h.areas p hp).2.1, (h.areas p hp).2.2.1⟩,
    fun p hp => ⟨(h.outp p hp).1, (h.outp p hp).2.1⟩, fun p hp => (h.buffer p hp).1⟩

/-- **P.04 (entry) on the joint host.** -/
theorem p04_entry_joint : ShimCall .prove stackE wInput argR 0#64 0 retE ⟨mJ, Kraken.label! ProverAsm.Statement.proveLabel⟩ ∧
    LoadedImage proveImage σ0 EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) stackE 1 argR 0#64 0 mJ ∧
    RtPre (wrt 64) 64 σ0 mJ ∧ ScratchDtpoff (startOf cellsAt scratchDtpoffLabel) ∧ GotSeen mJ 64 ∧
    WordAt mJ.dmem (EntryProve.tbP + addrOf inTaskDtpoffLabel) 1 0 ∧ WordAt mJ.dmem (EntryProve.tbP + addrOf workerIdDtpoffLabel) 8 0 := by
  have hI : LoadedImage proveImage σ0 EntryProve.tbP (startOf cellsAt scratchDtpoffLabel) stackE 1 argR 0#64 0 mJ :=
    (EntryProve.loaded factsS).mono prove_sub_all
  have h := clauses_joint
  have hown : ∀ q, CallByte stackE Entry.prove.unit argR 0#64 0 mJ q → ¬ σ0.own q := fun q hq ho => by
    rcases hq with hq | hq | hq | hq
    · exact (h.areas q hq).2.2.2 ho
    · exact (h.outp q hq).2.2 ho
    · exact (h.buffer q hq).2 ho
    · have := EntryProve.stack_at (Nat.le_refl _) hq
      exact EntryLoaded.not_own (.inr (by omega)) ho
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet mJ stackE (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hx => by
    obtain ⟨e, h1, h2⟩ := factsS.slot l (List.mem_append_right _ hl)
    have := EntryProve.stack_at (Nat.le_refl _) hx
    rw [e, nat_add (by omega)] at this
    omega
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := p04_entry .prove (wrt 64) 64 stackE σ0 EntryProve.tbP (EntryProve.tbP + addrOf workerIdDtpoffLabel)
    (startOf cellsAt scratchDtpoffLabel) wInput argR (fun _ => False) 0#64 0 retE ⟨mJ, Kraken.label! ProverAsm.Statement.proveLabel⟩
    shimCall_joint ⟨rtJ.2.1, rtJ.2.2.1, rtJ.2.2.2.2.1⟩ (fun q hq => ⟨hown q hq, fun b hb => absurd hb List.not_mem_nil⟩)
    hgot rfl rfl h.fits (by decide) (.inl hI)
  exact ⟨shimCall_joint, hI, h1, h2, h3, h4, h5⟩

/-! ## The four calls in `prove_execution` -/

section
variable [End] {m : MachineData} {es : List Ent}

/-- What the four calls ask of the runtime, the stack's alignment and the direction flag, at RSP `0x20100000`. -/
theorem call_base (hD : Data es) (hm : m.dmem = dT slotOf (startOf cellsAt) es) (hr : rspOf m = 0x20100000#64) :
    StackAt m 72 0x200F0000 0x20100000 ∧ RtPre (wrt 64) (64 + 8) sT m ∧ (rspOf m).toNat % 16 = 0 := by
  have hs : StackAt m 72 0x200F0000 0x20100000 := ⟨hr, by decide, by decide, by decide⟩
  exact ⟨hs, hs.rtPre factsS hD hm, by rw [hr]; decide⟩

/-- A word of the call's data. -/
theorem data_word (hD : Data es) {a : BitVec 64} {v : Nat} (h : (a, 8, w v) ∈ es) (hv : v < 2 ^ 64) : WordAt (dT slotOf (startOf cellsAt) es) a 8 v := by
  have := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat v) (dT_holds (G := slotOf) (C := startOf cellsAt) hD _ h)
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv] at this

omit [End] in
/-- The bytes from `0x20002000` to `0x20004000` are data memory, off the stack and the runtime's. -/
theorem area_off (hs : StackAt m 72 0x200F0000 0x20100000) {A n : Nat} (h1 : 0x20002000 ≤ A) (h2 : A + n ≤ 0x20004000) {q : BitVec 64}
    (hq : InRange (BitVec.ofNat 64 A) n q) : ¬ scratchRet m (64 + 8) q ∧ ¬ sT.own q := by
  have := rgN hq (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hs.inside h
    omega
  · have := (own_at h).1
    omega

end

/-- The state before `malloc` (186): `8` bytes in RDI, the span `1` at `160(%rsp)`. -/
def mPow [End] : MachineData where
  regs := { rsp := 0x20100000, rdi := 8 }
  dmem := dT slotOf (startOf cellsAt) [(0x201000A0#64, 8, w 1)]
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem data_pow : Data [(0x201000A0#64, 8, w 1)] := ⟨by simp [w, NativeRustc.length_wordBytes], by decide, by simp⟩

/-- **P.04 (memory), `malloc`, on the joint host.** -/
theorem p04_powers_joint : ∃ (k : Nat) (σ : RtState) (m : MachineData) (a : ProverAsm.Contract.Layout.BuildArgs),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ RtPre (wrt 64) (64 + 8) σ m ∧ (rspOf m).toNat % 16 = 0 ∧ m.df = false ∧
    WordAt m.dmem (rspOf m + 160#64) 8 a.run.span ∧ 0 < a.run.span ∧ a.run.span < 2 ^ 61 ∧ (reg m .rdi).toNat = 8 * a.run.span ∧
    MallocSpec (wrt 64) 64 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 187) ∧ rspOf st.data = rspOf m ∧ st.data.df = false) ⟨m, Host.addrOf (k + 186)⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨-, h2, h3⟩ := call_base (m := mPow) data_pow rfl rfl
  have hn : ProverAsm.Witness.LayoutBuild.argsB.run.span = 1 := rfl
  have h4 : WordAt mPow.dmem (rspOf mPow + 160#64) 8 ProverAsm.Witness.LayoutBuild.argsB.run.span := by
    rw [hn]
    exact data_word data_pow (a := 0x201000A0#64) (by simp) (by decide)
  have h := (p04_memory (wrt 64) 64).1 k sT ⟨mPow, Host.addrOf (k + 186)⟩ ProverAsm.Witness.LayoutBuild.argsB hk rfl h2 h3 rfl h4
    (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; rfl) cj.malloc
  exact ⟨k, sT, mPow, _, hk, h2, h3, rfl, h4, by rw [hn]; decide, by rw [hn]; decide, by rw [hn]; rfl, cj.malloc,
    .step _ _ (NativeRustcX64.Sym.StepRel.lift (NativeRustcX64.Sym.instr_off (hk.1.getElem?_of (i := 186) rfl rfl)) h) fun st hs => hs.2.2.2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- The state before the padding's first chunk (1186): one state word at `0x20002000`, the pair and the chunks' view in the frame. -/
def esPad : List Ent := [(0x20002000#64, 8, w 5), (0x20100540#64, 8, w 0x20002000), (0x20100548#64, 8, w 65536), (0x20100550#64, 8, w 1),
  (0x20100890#64, 8, w 0x201000F0), (0x20100898#64, 8, w 0x20100540)]

def mPad [End] : MachineData where
  regs := { rsp := 0x20100000, rbx := 1, r14 := 0x20100890, r15 := 0, rbp := UInt64.ofBitVec (addrOf "memset") }
  dmem := dT slotOf (startOf cellsAt) esPad
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem data_pad : Data esPad := ⟨by simp [esPad, w, NativeRustc.length_wordBytes], by unfold esPad; decide, by unfold esPad; simp⟩

/-- **P.04 (memory), `memset`, on the joint host**: the word at the base is `5` before and `0` after. -/
theorem p04_padding_joint : ∃ (k : Nat) (σ : RtState) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    RtPre (wrt 64) (64 + 8) σ m ∧ MemsetSpec (wrt 64) 64 ∧ WordAt m.dmem 0x20002000#64 8 5 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1226) ∧ rspOf st.data = rspOf m ∧ st.data.df = false ∧
      BytesAt st.data.dmem 0x20002000#64 (List.replicate 8 0)) ⟨m, Host.addrOf (k + 1186)⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨hs, h2, h3⟩ := call_base (m := mPad) data_pad rfl rfl
  have wd : ∀ {a : BitVec 64} {v : Nat}, (a, 8, w v) ∈ esPad → v < 2 ^ 64 → WordAt mPad.dmem a 8 v := data_word data_pad
  have e : rspOf mPad = 0x20100000#64 := rfl
  have w1 : WordAt mPad.dmem 0x20100890#64 8 (rspOf mPad + 240#64).toNat := by
    rw [e]
    exact wd (a := 0x20100890#64) (v := 0x201000F0) (by simp [esPad]) (by decide)
  have w2 : WordAt mPad.dmem 0x20100898#64 8 (rspOf mPad + 1344#64).toNat := by
    rw [e]
    exact wd (a := 0x20100898#64) (v := 0x20100540) (by simp [esPad]) (by decide)
  have h := (p04_memory (wrt 64) 64).2.1 k sT ⟨mPad, Host.addrOf (k + 1186)⟩ 0x20002000#64 1 0 hk rfl h2 h3 rfl
    (wd (a := 0x20100540#64) (by simp [esPad]) (by decide)) (wd (a := 0x20100548#64) (by simp [esPad]) (by decide))
    (wd (a := 0x20100550#64) (by simp [esPad]) (by decide)) w1 w2 rfl rfl rfl rfl (by decide)
    (dT_mapped data_pad (A := 0x20002000) (by decide)) (by unfold NoWrap; decide)
    (fun q hq => area_off hs (A := 0x20002000) (n := 8) (by decide) (by decide) hq) cj.memset
  exact ⟨k, sT, mPad, hk, h2, cj.memset, wd (by simp [esPad]) (by decide), h.bind fun _ hs => hs.2.2.2.2.2.2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

/-- The state before the copy (2631): 296 bytes from `0x20003000` to `0x20002000`. -/
def mCpy [End] : MachineData where
  regs := { rsp := 0x20100000, rdi := 0x20002000, rsi := 0x20003000, rdx := 296 }
  dmem := dT slotOf (startOf cellsAt) []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

set_option maxRecDepth 100000 in
/-- **P.04 (memory), `memcpy`, on the joint host.** -/
theorem p04_copy_joint : ∃ (k : Nat) (σ : RtState) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    RtPre (wrt 64) (64 + 8) σ m ∧ (reg m .rdx).toNat = 296 ∧ MemcpySpec (wrt 64) 64 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2632) ∧ rspOf st.data = rspOf m ∧ st.data.df = false ∧
      BytesAt st.data.dmem (reg m .rdi) (bytesOf m.dmem (reg m .rsi) 296)) ⟨m, Host.addrOf (k + 2631)⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨hs, h2, h3⟩ := call_base (m := mCpy) no_data rfl rfl
  have h := (p04_memory (wrt 64) 64).2.2.1 k sT ⟨mCpy, Host.addrOf (k + 2631)⟩ hk rfl rfl h2 h3 rfl
    (dT_mapped no_data (A := 0x20002000) (by decide)) (dT_mapped no_data (A := 0x20003000) (by decide)) (show NoWrap 0x20002000#64 296 by unfold NoWrap; decide)
    (show NoWrap 0x20003000#64 296 by unfold NoWrap; decide) (show Apart 0x20002000#64 296 0x20003000#64 296 by unfold Apart; decide)
    (fun q hq => hq.elim (fun hq => area_off hs (A := 0x20002000) (n := 296) (by decide) (by decide) hq)
      fun hq => area_off hs (A := 0x20003000) (n := 296) (by decide) (by decide) hq) cj.memcpy
  exact ⟨k, sT, mCpy, hk, h2, rfl, cj.memcpy, .step _ _ (NativeRustcX64.Sym.StepRel.lift (NativeRustcX64.Sym.instr_off (hk.1.getElem?_of (i := 2631) rfl rfl)) h) fun _ hs => hs.2.2.2.2.2.2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩⟩

/-- The state before the pages' release (2642): the live block of 64 bytes in RDI, `free` in R12. -/
def mFree [End] : MachineData where
  regs := { rsp := 0x20100000, rdi := 0x100004D0, r12 := UInt64.ofBitVec (addrOf "free") }
  dmem := dT slotOf (startOf cellsAt) []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

set_option maxRecDepth 100000 in
/-- **P.04 (memory), `free`, on the joint host.** -/
theorem p04_free_joint : ∃ (k : Nat) (σ : RtState) (m : MachineData), Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    RtPre (wrt 64) (64 + 8) σ m ∧ reg m .r12 = addrOf "free" ∧ (reg m .rdi, 64) ∈ σ.live ∧ FreeSpec (wrt 64) 64 ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2643) ∧ rspOf st.data = rspOf m ∧ st.data.df = false)
      ⟨m, Host.addrOf (k + 2642)⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Prove_CpuProveExecution
  obtain ⟨hs, h2, h3⟩ := call_base (m := mFree) no_data rfl rfl
  have h := (p04_memory (wrt 64) 64).2.2.2 k sT ⟨mFree, Host.addrOf (k + 2642)⟩ 64 hk rfl rfl h2 h3 rfl (show 0x100004D0#64 ≠ 0 by decide) block_live
    (dT_mapped no_data (A := 0x100004D0) (by decide)) (show NoWrap 0x100004D0#64 64 by unfold NoWrap; decide)
    (fun q hq hx => by
      have := rgN (A := 0x100004D0) (n := 64) hq (by decide)
      have := hs.inside hx
      omega) cj.free
  exact ⟨k, sT, mFree, hk, h2, rfl, block_live, cj.free, .step _ _ (NativeRustcX64.Sym.StepRel.lift (NativeRustcX64.Sym.instr_off (hk.1.getElem?_of (i := 2642) rfl rfl)) h) fun _ hs => hs.2.2.2.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩

#guard_axioms p04_entry_joint
#guard_axioms p04_powers_joint
#guard_axioms p04_padding_joint
#guard_axioms p04_copy_joint
#guard_axioms p04_free_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
