module

public import ProverAsm.Bus.X64.LeaveGroups.Entry
public import ProverAsm.Bus.X64.LayoutTables.Tables.HFacts

/-!
# `leave_groups`: what its cuts carry

Ghosts after `malloc` (`Konst`): 23 the groups' buffer, 24 and 25 the `ones`' buffer and length, 28 the rows'
bytes `1536 n`, 29 their count `64 n`, 35 the groups' end; the rows' block at ghost 26 a block the runtime handed
out, live (`BlkInv`). In the groups' loop, group `gi` (`Loop`): 27 `gi`, 31 its address, 32, 33, 34 the words of
the local area. The rows written so far (`RowAt`), the groups' bytes as at the entry (`GrpKept`).

The kit: the frame's base (`base17`), the bytes a leaf writes are `Safe` (`safe_frame`, `safe_mine`, `safe_new`),
a byte the function only reads is as at the entry (`mine_kept`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe)

set_option Elab.async false

@[expose] public section

/-- The groups. -/
abbrev nG (ly : Layer) : Nat := ly.groups.size

/-- Row `i` of the model's rows in `d`, the block at `p`. -/
def RowAt (ly : Layer) (d : DataMem) (p : BitVec 64) (i : Nat) : Prop :=
  BytesAt d (p + BitVec.ofNat 64 (24 * i)) (rowOf ly i).toBytes

/-- The ghosts every cut after `malloc` holds. -/
def Konst (ly : Layer) (b : LayerBufs) (g : Nat → BitVec 64) : Prop :=
  0 < nG ly ∧ g 23 = b.gp ∧ g 24 = b.op ∧ g 25 = BitVec.ofNat 64 ly.ones.length ∧
    g 28 = BitVec.ofNat 64 (1536 * nG ly) ∧ g 29 = BitVec.ofNat 64 (64 * nG ly)

/-- The rows' block at ghost 26, `1536 n` bytes, handed out and live; the runtime at some `σ`. -/
def BlkInv [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live = (g 26, 1536 * nG ly) :: σ0.live ∧ NewBlk σ0 m0 σ d (g 26) (1536 * nG ly) ∧
    g 26 ≠ 0 ∧ (g 26).toNat % 16 = 0

/-- Group `gi`'s ghosts. -/
def Loop (b : LayerBufs) (gi : Nat) (g : Nat → BitVec 64) : Prop :=
  g 27 = BitVec.ofNat 64 gi ∧ g 31 = b.gp + BitVec.ofNat 64 (1536 * gi) ∧
    g 32 = g 26 + BitVec.ofNat 64 (1360 + 1536 * gi) ∧ g 33 = BitVec.ofNat 64 (64 * gi) ∧
    g 34 = g 26 + BitVec.ofNat 64 (1536 * gi)

/-- What every cut after `memset` carries: the direction flag, the ghosts, the block, the groups' bytes. -/
def Base [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ g 35 = b.gp + BitVec.ofNat 64 (1536 * nG ly) ∧ BlkInv rt σ0 m0 ly g d ∧
    GrpKept m0 b d

/-- The rows below `r` written. -/
def RowsBelow (ly : Layer) (d : DataMem) (p : BitVec 64) (r : Nat) : Prop := ∀ i < r, RowAt ly d p i

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {ly : Layer} {b : LayerBufs} {m0 d : MachineData}
variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : AtL k S σ0 b m0 c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 256 := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

variable (I : Inp rt S σ0 ly b m0)
include I

/-- A stack byte is safe. -/
theorem Inp.safe_stack (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64} (ha : scratchRet m0 S a) : Safe σ a := by
  obtain ⟨hm, hn, -, hg⟩ := I.stack_facts ha
  refine ⟨fun ho ↦ (hrt.2 a ho).elim hn fun hu ↦ ?_, hg⟩
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- A byte of the precondition's regions is safe. -/
theorem Inp.safe_reg (hrt : RtOk rt σ0 m0 σ d) {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) (hm : Mapped m0.dmem x.1 x.2)
    {i : Nat} (hi : i < x.2) : Safe σ (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hn, -, hg⟩ := I.reg_facts hx hi
  refine ⟨fun ho ↦ (hrt.2 _ ho).elim hn fun hu ↦ ?_, hg⟩
  have := hm i hi
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

end

/-- A byte of a block the runtime handed out is safe. -/
theorem NewBlk.safe [Kraken.Labels] {σ0 σ : RtState} {m0 d : MachineData} {p : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d p n) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8,
    (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (gotAddr l + BitVec.ofNat 64 i))
    {i : Nat} (hi : i < n) : Safe σ (p + BitVec.ofNat 64 i) := by
  refine ⟨(h.2.2 i hi).2, fun l hl t ht he ↦ ?_⟩
  obtain ⟨hm, hn⟩ := hg l hl t ht
  rw [← he] at hm hn
  rcases (h.2.2 i hi).1 with h' | h'
  · exact hn h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

end

end ProverAsm.Bus.X64.LeaveGroups
