module

public import ProverAsm.Bus.X64.LeaveGroups.Rows

/-!
# `leave_groups`: the entry

The bytes of the regions every cut has, from the precondition (`Inp`): the frame (`frame_*`), the state
(`state_*`), the GOT slots (`got_*`), `F192::ONE` (`one_*`); each data memory at the entry, not the runtime's, not
outer memory, not a GOT slot's unless its own. The entry's environment (`entry_wf`) and the entry cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Commit.X64 (Apart.symm)

set_option Elab.async false

@[expose] public section

/-- `F192::ONE`'s address. -/
abbrev oneAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! oneLabel).toBitVec

/-- The regions every cut has, at the entry: the frame, the state, the GOT slots, `F192::ONE`. -/
def baseRegs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 256, 264), (reg m0 .rdi, 104), (gotAddr "malloc", 8), (gotAddr "free", 8),
    (gotAddr "memset", 8), (oneAddr, 24)]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The frame's byte `j`. -/
theorem Inp.frame_toNat (hS : 256 ≤ S) {j : Nat} (hj : j < 264) :
    (rspOf m0 - BitVec.ofNat 64 256 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 256 + j := by
  obtain ⟨hS0, hS1⟩ := I.stack
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]

/-- A frame byte is the stack's. -/
theorem Inp.frame_scr (hS : 256 ≤ S) {j : Nat} (hj : j < 264) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 256 + BitVec.ofNat 64 j) := by
  have := I.frame_toNat hS hj
  have := I.stack
  exact I.frame_stack hS (by omega) (by omega)

/-- **A stack byte**: data memory at the entry, none of the runtime's, in no block, no GOT slot's. -/
theorem Inp.stack_facts {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions b.blocks a ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨hm, ho⟩ := I.stack_ok h
  refine ⟨hm, ho, fun ⟨x, hx, hxa⟩ ↦ ?_, fun l hl i hi he ↦ I.rt.2.2.2.2.2 l hl i hi (he ▸ h)⟩
  obtain ⟨⟨hnw, hap⟩, -⟩ := I.region (blocks_regs (m0 := m0) (ly := ly) hx)
  obtain ⟨hS0, hS1⟩ := I.stack
  unfold NoWrap at hnw
  unfold Apart at hap
  unfold scratchRet at h
  rw [rsp_sub hS0] at hap
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  rw [inRange_iff hnw] at hxa
  omega

/-- **A byte of a region of the precondition's**: data memory at the entry when the region is the state, the
`ones` or the constant; none of the runtime's; not the stack's. -/
theorem Inp.reg_facts {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) {i : Nat} (hi : i < x.2) :
    ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i) ∧
      ∀ l ∈ runtimeSyms, ∀ j < 8, x.1 + BitVec.ofNat 64 i ≠ gotAddr l + BitVec.ofNat 64 j := by
  obtain ⟨⟨hnw, -⟩, hown, hga⟩ := I.region hx
  refine ⟨hown i hi, I.not_stack hx hi, fun l hl j hj he ↦ hga l hl j hj ?_⟩
  rw [← he]
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

omit I in
theorem state_mem (m0 : MachineData) (ly : Layer) (b : LayerBufs) : (reg m0 .rdi, 104) ∈ preRegs m0 ly b := by simp [preRegs]

omit I in
theorem one_mem (m0 : MachineData) (ly : Layer) (b : LayerBufs) : (oneAddr, 24) ∈ preRegs m0 ly b := by
  simp only [preRegs, ProverAsm.Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil]
  exact List.mem_cons_self

omit [Host] I in
theorem ones_region {ly : Layer} {b : LayerBufs} (h : 0 < ly.ones.length) : (b.op, 16 * ly.ones.length) ∈ b.onesRegion ly :=
  List.mem_filter.mpr ⟨List.mem_singleton_self _, decide_eq_true (by simp only; omega)⟩

omit I in
theorem ones_mem (m0 : MachineData) {ly : Layer} (b : LayerBufs) (h : 0 < ly.ones.length) : (b.op, 16 * ly.ones.length) ∈ preRegs m0 ly b :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (ones_region h)))

/-- `F192::ONE` at its label. -/
theorem Inp.one_bytes : BytesAt m0.dmem oneAddr (wordsLE [1, 0, 0]) ∧ Mapped m0.dmem oneAddr 24 :=
  have h := I.tab _ (List.mem_singleton_self _)
  ⟨h.1.1, h.2.1⟩

/-- A GOT slot of the runtime's: data memory, none of the runtime's, not the stack's, in no block. -/
theorem Inp.got_facts {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) ∧ ¬InRegions b.blocks (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hw, -, hno⟩ := I.rt.2.2.2.2.1.1 l hl
  refine ⟨hw.1 i hi, hno i hi, I.rt.2.2.2.2.2 l hl i hi, fun ⟨x, hx, hxa⟩ ↦ ?_⟩
  exact (I.region (blocks_regs (m0 := m0) (ly := ly) hx)).2.2 l hl i hi hxa

end

end

end ProverAsm.Bus.X64.LeaveGroups
