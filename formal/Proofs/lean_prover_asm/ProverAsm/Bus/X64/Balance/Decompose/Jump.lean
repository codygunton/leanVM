module

public import ProverAsm.Bus.X64.Balance.Reenter
public import ProverAsm.Bus.X64.Balance.Decompose.OEnds
import ProverAsm.Contract.Prove.ImageTransform
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# `accumulate_form`'s jump table at a cut that is an entry

`Body.jumpOk`: the table is as at the function's entry at each cut, off the stack and apart from the held blocks.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Decompose (JumpOk jumpOk_of_pre)
open LeanVM.Protocol.Compile

public section

/-- **The jump table at a cut**, over this cut as an entry. -/
theorem Body.jumpOk [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)} {m : MachineData} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} (hE : AtEntry c) (h : Body c σ' lines (psBlocks c pv ++ R) 0 m) :
    JumpOk c.S (countRt R σ') (sentArgs c.a pv sp bytes) (here c.m0 m) := by
  have j0 := jumpOk_of_pre hE.call.pre
  have hm : (addrOf accumulateFormJT, 4 * accumulateFormArms.length) ∈ readOnly := List.mem_append_right _ (by simp [jumpTableRegion])
  have st : ∀ q, InRange (addrOf accumulateFormJT) (4 * accumulateFormArms.length) q → Steady c q := fun q hq ↦ hE.steady_read hm j0.at0.1 hq
  have hpre : preRs (here c.m0 m) (sentArgs c.a pv sp bytes) = [(off (rspOf c.m0) 8, 64), (reg c.m0 .rdi, 120), (balancePs c.m0, 288)] ++ psBlocks c pv := by
    unfold preRs
    rw [h.stackArg hE (by omega) le_rfl]
    rfl
  refine ⟨ProverAsm.Contract.Prove.EntryImage.RelJtAt.of_same j0.at0 fun q hq ↦ (h.steady (st q hq)).1, j0.stk, fun i hi hx ↦ ?_, j0.got, fun x hx ↦ ?_⟩
  · have hq := st _ (inRange_lt' hi)
    exact hx.elim (h.steady hq).2 fun ⟨b, hb, hin⟩ ↦ h.steady_own hq (List.mem_append_right _ hb) hin
  · rw [hpre] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact j0.apart x (List.mem_append_left c.a.ps.heap.blocks hx)
    · have hl := h.call.la.2.2 x (h.call.own.live x (List.mem_append_left _ hx))
      exact Fragment.apart_of_disjoint (by decide) hl.2.2.2.2.1 j0.stk.1 hl.2.1 fun q hq ↦ h.steady_own (st q hq) (List.mem_append_left _ hx)

end

#guard_axioms Body.jumpOk

end ProverAsm.Bus.X64.Balance.CutState
