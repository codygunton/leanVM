module

public import ProverAsm.Bus.X64.LeaveGroups.Regs
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-!
# `leave_groups`: from the entry

The entry's walk (`wEntry`): with no groups, the return (`noop_post`); else `malloc(1536 n)` through its GOT slot,
returning to `pm` (`entry_step`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The rows' bytes, `1536 n`, as the code forms them. -/
def bytesS (n : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 n (.lit 9)) (.bin .mul .W64 (.bin .shl .W64 n (.lit 9)) (.lit 2))

/-- The edge to `pm`: `n`, the groups' buffer, the `ones`' buffer and length, the rows' bytes. -/
def σPm : List (Nat × Sym) :=
  [(22, .load 1 40 8), (23, .load 1 32 8), (24, .load 1 80 8), (25, .load 1 88 8), (28, bytesS (.load 1 40 8))]

/-- Where a run of `leave_groups` ends: its return with the contract's postcondition, or a stop entry. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ly : Layer) (b : LayerBufs) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LeaveGroupsPost R rt S σ0 ly b m0 st.data) ∨ AtStop st

/-- After `malloc`: the ghosts, the groups' bytes as at the entry; RAX (ghost 26) null with the live blocks as
they were, or a new live block of `1536 n` bytes. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ g 22 = BitVec.ofNat 64 (nG ly) ∧ GrpKept m0 b d ∧
    ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 26 = 0 ∧ σ1.live = σ0.live) ∨
      (g 26 ≠ 0 ∧ σ1.live = (g 26, 1536 * nG ly) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 26) (1536 * nG ly) ∧
        MallocAligned (1536 * nG ly) (g 26)))

end

public section

theorem bytesS_eval [Kraken.Labels] {env : Env} {n : Sym} {v : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (h : 1536 * v < 2 ^ 64) : (bytesS n).eval env = BitVec.ofNat 64 (1536 * v) := by
  have shl : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 9) = x <<< 9 := fun x ↦ by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  have mul : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by
    simp [BinOp.apply, low, ext]
  have add : ∀ x y : BitVec 64, BinOp.apply .add .W64 x y = x + y := fun x y ↦ by
    simp [BinOp.apply, low, ext]
  simp only [bytesS, Sym.eval, hv, shl, mul, add]
  have e : BitVec.ofNat 64 v <<< 9 = BitVec.ofNat 64 (512 * v) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
    congr 1
    omega
  rw [e, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

end

end ProverAsm.Bus.X64.LeaveGroups
