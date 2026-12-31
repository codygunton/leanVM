module

public import ProverX64V3Clmul.Shim.ExecuteWithCalls
import all ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# The lanes' `Vec` at `execute_with`'s first call of `execute_once` (x86-64)

**`AtFirstOnce.noBuf`**: it has no buffer. So the first call can free no block of the caller through it.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at wordOf_known copyOk leaf_copy fieldOf_move
  fieldOf_zero resultAt_exec)

public section

/-- **The `Vec` of lanes has no buffer at the first call**: its capacity is `0`, as at `execute_with`'s entry. -/
theorem AtFirstOnce.noBuf [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz σ0 : RtState} {mz m0 : MachineData} {PR : ProgramRepr} {rt : Runtime} {S k : Nat} {H0 : BitVec 64 → Prop} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st1 : MachineState} (h : AtFirstOnce k m0 st1) (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : onceBuf st1.data = [] := by
  obtain ⟨hm, -⟩ := h
  have hA := entry_at (k := k) H hS
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hr9 : reg st1.data .r9 = reg m0 .r9 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  -- the `Vec` is off the stack: as at the entry
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  obtain ⟨-, -, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hv : fieldOf st1.data.dmem (reg m0 .r9) 0 = 0 := by
    refine Eq.trans ?_ H.pre.2.2.2.2.2.2.2.2.2.1
    unfold fieldOf
    exact wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact hso1 _ fun h ↦ (hov _ (by omega)).2 (inLim_stack H hS hreg h)
  unfold onceBuf
  rw [hr9, hv]
  rfl

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.noBuf
