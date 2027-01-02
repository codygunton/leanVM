module

public import ProverAsm.Bus.X64.LeaveGroups.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.X64.GotSlots
public import ProverAsm.Bus.X64.Products.Closure.KitLanes
public import ProverAsm.Commit.X64.Mem

/-!
# `leave_groups`: what its cuts share

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the frame; its heap part `Hp` the runtime's memory at the entry and what was not data memory
then (the rows' block it allocates). A byte the function only reads (`Mine`: the state, the `ones`, the GOT slots,
`F192::ONE`) is data memory at the entry, not outer memory and not the stack's: no cut's dirty range reaches it
(`mine_kept`). The groups' bytes are outer memory (freed at the end); a cut's facts carry them (`GrpKept`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Commit.X64 (Apart.symm)

set_option Elab.async false

@[expose] public section

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. (The state's blocks,
which it frees, are not: the groups it reads are a cut's region. The frees' cuts take them as outer memory too,
`At2.out_mono`.) -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 256) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not outer memory, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (b : LayerBufs) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬InRegions b.blocks a

/-- At cut `c` of `leave_groups`. The C library may have unmapped its own pages (`rtRel`). -/
abbrev AtL [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 256 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- The regions the precondition places apart: the runs only if there is one, as the address of an empty buffer is not
stated. -/
def preRegs [Kraken.Labels] (m0 : MachineData) (ly : Layer) (b : LayerBufs) : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions leaveGroupsRodata ++ (reg m0 .rdi, 104) ::
    ([(b.op, 16 * ly.ones.length)].filter (0 < ·.2) ++ b.blocks)

/-- The regions, when there is a run. -/
theorem preRegs_ones [Kraken.Labels] {m0 : MachineData} {ly : Layer} {b : LayerBufs} (h : 0 < ly.ones.length) :
    preRegs m0 ly b = ProverAsm.Statement.tableRegions leaveGroupsRodata ++ (reg m0 .rdi, 104) ::
      (b.op, 16 * ly.ones.length) :: b.blocks := by
  have e : [(b.op, 16 * ly.ones.length)].filter (0 < ·.2) = [(b.op, 16 * ly.ones.length)] :=
    List.filter_cons_of_pos (decide_eq_true (Nat.mul_pos (by decide) h))
  rw [preRegs, e]
  rfl

/-- The groups' bytes as at the entry. -/
def GrpKept (m0 : MachineData) (b : LayerBufs) (d : MachineData) : Prop :=
  ∀ i < 1536 * b.gcap, d.dmem.get? (b.gp + BitVec.ofNat 64 i) = m0.dmem.get? (b.gp + BitVec.ofNat 64 i)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}

/-! ## The entry state -/

/-- The precondition's parts. -/
structure Inp (rt : Runtime) (S : Nat) (σ0 : RtState) (ly : Layer) (b : LayerBufs) (m0 : MachineData) : Prop where
  rt : RtPre rt S σ0 m0
  rule : CallRule m0
  lay : LayerAt m0.dmem (reg m0 .rdi) b.vp b.vcap ly
  bufs : b.At m0.dmem (reg m0 .rdi)
  mapped : Mapped m0.dmem (reg m0 .rdi) 104
  live : ∀ x ∈ b.blocks, x ∈ σ0.live
  size : 1536 * ly.groups.size < 2 ^ 63
  tab : ProverAsm.Statement.TablesAt m0 S leaveGroupsRodata
  regs : Regions σ0 m0 S (preRegs m0 ly b)
  sorted : ProverAsm.Model.Gkr.Sorted ly.ones
  cov : ∀ i (h : i < ly.groups.size), ly.groups[i] = none →
    ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * i) (16 * i + 16) = true

theorem inp (h : LeaveGroupsPre rt S σ0 ly b m0) : Inp rt S σ0 ly b m0 :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

variable (I : Inp rt S σ0 ly b m0)
include I

theorem Inp.df : m0.df = false := I.rule.2

/-- The calling rule at a call from the frame. -/
theorem Inp.call_rule {d : MachineData} (hS : 256 ≤ S) (h : rspOf d = rspOf m0 - BitVec.ofNat 64 256) (hd : d.df = false) : CallRule d := by
  refine ⟨?_, hd⟩
  have h1 := I.rt.1.1
  have h2 := I.rule.1
  rw [h, rsp_sub (by omega)]
  omega

/-- The stack's bounds at the entry. -/
theorem Inp.stack : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨I.rt.1.1, I.rt.1.2.1⟩

/-- A region of the precondition: off the stack, none of the runtime's, apart from the GOT slots. -/
theorem Inp.region {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) :
    OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ0.own (off x.1 i)) ∧ GotApart x.1 x.2 :=
  I.regs.1 x hx

/-- The precondition's regions are pairwise apart. -/
theorem Inp.pairwise : (preRegs m0 ly b).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := I.regs.2

/-- A byte of a region of the precondition is not on the stack. -/
theorem Inp.not_stack {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) {i : Nat} (hi : i < x.2) :
    ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := I.stack
  obtain ⟨⟨hnw, hap⟩, -⟩ := I.region hx
  unfold scratchRet
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)]
  rw [rsp_sub hS0] at hap
  omega

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem Inp.stack_ok {a : BitVec 64} (h : scratchRet m0 S a) : (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  rtPre_stack_ok I.rt h

/-- The frame's 264 bytes, from 256 below the entry's RSP, are the stack's. -/
theorem Inp.frame_stack (hS : 256 ≤ S) {a : BitVec 64} (h1 : (rspOf m0).toNat - 256 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + 8) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := I.stack
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit I in
/-- A byte of the state's blocks is a region of the precondition's. -/
theorem blocks_regs {x : BitVec 64 × Nat} (hx : x ∈ b.blocks) : x ∈ preRegs m0 ly b := by
  simp only [preRegs, List.mem_append, List.mem_cons]
  exact .inr (.inr (.inr hx))

/-- A byte the precondition places apart from the blocks is not in them. -/
theorem Inp.not_blocks {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) (hnb : x ∉ b.blocks) {i : Nat}
    (hi : i < x.2) : ¬InRegions b.blocks (x.1 + BitVec.ofNat 64 i) := by
  rintro ⟨y, hy, hyi⟩
  have hap : Apart x.1 x.2 y.1 y.2 := by
    have hpw := I.pairwise
    have hy' := blocks_regs (m0 := m0) (ly := ly) hy
    have hne : x ≠ y := fun h ↦ hnb (h ▸ hy)
    obtain ⟨i1, h1, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨i2, h2, rfl⟩ := List.getElem_of_mem hy'
    rcases Nat.lt_trichotomy i1 i2 with h | h | h
    · exact List.pairwise_iff_getElem.mp hpw i1 i2 h1 h2 h
    · exact absurd (by subst h; rfl) hne
    · exact (List.pairwise_iff_getElem.mp hpw i2 i1 h2 h1 h).symm
  obtain ⟨⟨hnw, -⟩, -⟩ := I.region hx
  obtain ⟨⟨hnwy, -⟩, -⟩ := I.region (blocks_regs (m0 := m0) (ly := ly) hy)
  unfold NoWrap at hnw hnwy
  unfold Apart at hap
  rw [inRange_iff hnwy, toNat_add_ofNat _ _ (by omega)] at hyi
  omega

end

end

end ProverAsm.Bus.X64.LeaveGroups
