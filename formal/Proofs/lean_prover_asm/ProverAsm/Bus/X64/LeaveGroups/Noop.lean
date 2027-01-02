module

public import ProverAsm.Bus.X64.LeaveGroups.Start
public import ProverAsm.Bus.X64.LeaveGroups.Frame

/-!
# `leave_groups` with no groups: the return

With no groups (the word `40` zero, directive 10) the code returns at once, having written only its frame
(`noop_post`): the state is the model's (`leaveGroups` of no groups is the state), with the same buffers.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Commit.X64.Absorb (usizeAt_unique)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- A byte the state reads is not the stack's. -/
theorem Inp.foot_not_stack {p : BitVec 64} (h : Foot (reg m0 .rdi) ly b p) : ¬scratchRet m0 S p := by
  have inr : ∀ {x : BitVec 64 × Nat}, x ∈ preRegs m0 ly b → ∀ {n}, n ≤ x.2 → InRange x.1 n p →
      ¬scratchRet m0 S p := fun {x} hx {n} hn hp ↦ by
    have hnw := (I.region hx).1.1
    unfold NoWrap at hnw
    rw [inRange_iff (by omega)] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact I.not_stack hx (by omega)
  have hlay := I.lay
  rcases h with h | h | h | h
  · exact inr (state_mem m0 ly b) le_rfl h
  · obtain ⟨cap, h0, -, h16, hle, -⟩ := hlay.1.1
    have hc : cap = b.vcap := usizeAt_unique (by simpa [off] using h0) I.bufs.1
    rw [hc] at hle
    rcases Nat.eq_zero_or_pos b.vcap with hz | hz
    · exfalso
      rw [Array.length_toList] at hle
      unfold InRange at h
      omega
    · refine inr (blocks_regs (m0 := m0) (ly := ly) (x := (b.vp, 24 * b.vcap)) ?_) (by
        rw [Array.length_toList] at hle; simp only; omega) h
      simp [LayerBufs.blocks, List.mem_filter]; omega
  · obtain ⟨gp, ⟨cap, h0, -, -, hle, -⟩, -⟩ := hlay.2.2.1
    have hc : cap = b.gcap := usizeAt_unique h0 I.bufs.2.2.1
    rw [hc] at hle
    rcases Nat.eq_zero_or_pos b.gcap with hz | hz
    · exfalso
      unfold InRange at h
      omega
    · refine inr (blocks_regs (m0 := m0) (ly := ly) (x := (b.gp, 1536 * b.gcap)) ?_) (by simp only; omega) h
      simp [LayerBufs.blocks, List.mem_filter]; omega
  · exact inr (ones_mem m0 b (by unfold InRange at h; omega)) le_rfl h

/-- A byte of the frame below the return address is scratch stack. -/
theorem Inp.frame_scratch (hS : 256 ≤ S) {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 256) 256 a) :
    scratch m0 S a ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := I.stack
  unfold scratch scratchRet
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **The return with no groups**: having written only its frame, the state is the model's, with the same
buffers. -/
theorem Inp.noop_post (hS : 256 ≤ S) {m' : MachineData} (hsv : SavedRel (rtRel σ0.own) m0 m') (hdf : m'.df = false)
    (hs : SameOutside m0.dmem m'.dmem (InRange (rspOf m0 - BitVec.ofNat 64 256) 256)) (hk : Kept m0.dmem m'.dmem)
    (hh : HoleKept m0 m')
    (h0 : ly.groups.size = 0) : LeaveGroupsPost rt S σ0 ly b m0 m' := by
  have hst : ∀ i < 104, m'.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ fun h ↦ I.not_stack (state_mem m0 ly b) hi (I.frame_scratch hS h).2
  have hlg : ProverAsm.Model.Gkr.LayerState.leaveGroups ly = ly := by
    unfold ProverAsm.Model.Gkr.LayerState.leaveGroups
    split
    · rfl
    · rename_i h
      simp [Array.isEmpty, h0] at h
  have hb := I.bufs
  refine ⟨σ0, b, ⟨saved_rt _ hsv fun _ h ↦ .inl h, ?_, ProverAsm.Runtime.LibcWitness.LiveApart.kept I.rt.2.2.1 hk,
      hs.mono fun a h ↦ .inr (.inl (I.frame_scratch hS h).1), fun p h ↦ .inl h,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame I.rt.2.2.2.2.1 fun l hl i hi ↦
        hs _ fun h ↦ I.rt.2.2.2.2.2 l hl i hi (I.frame_scratch hS h).2, rfl, rfl⟩,
    hdf, hh, fun x hx _ ↦ hx, fun x hx ↦ .inl hx, I.live, fun p ⟨r, hr, hp⟩ ↦ ?_, ?_, ?_, rfl, .inl ⟨rfl, hst⟩⟩
  · exact rt.inv_frame σ0 _ _ I.rt.2.1 fun p hp ↦ hs p fun h ↦ I.rt.2.2.2.1 p (I.frame_scratch hS h).2 hp
  · simp only [List.mem_singleton] at hr
    subst hr
    have hnw := (I.region (state_mem m0 ly b)).1.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact (I.region (state_mem m0 ly b)).2.1 i hi
  · rw [hlg]
    exact LayerAt.frame I.lay hb I.size fun p hp ↦ hs p fun h ↦ I.foot_not_stack hp (I.frame_scratch hS h).2
  · exact ⟨by have := state_word (o := 0) (by omega) (by simpa [off] using hb.1) hst; simpa [off] using this,
      state_word (by omega) hb.2.1 hst, state_word (by omega) hb.2.2.1 hst, state_word (by omega) hb.2.2.2.1 hst,
      state_word (by omega) hb.2.2.2.2.1 hst, state_word (by omega) hb.2.2.2.2.2.1 hst,
      state_word (by omega) hb.2.2.2.2.2.2 hst⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
