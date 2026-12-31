module

public import ProverX64V3Clmul.Shim.CpuProveCalls
public import ProverX64V3Clmul.Shim.ExecuteWith
public meta import ProverX64V3Clmul.Shim.CpuProve
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWith
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Shim.CpuProve
import all ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# The lanes' `Vec` is new at the first call of `execute_once` (x86-64)

`cpu::prove` makes the `Vec` for the lanes with `Vec::new`: capacity 0, pointer 8, length 0. `execute_with` does not write it before its first call of `execute_once`.

- `CpuProve.AtWith.newVec`: the three words at `cpu::prove`'s call of `execute_with`;
- **`ExecuteWith.AtFirstOnce.newVec`**: the same words at the first call of `execute_once`, at the address that the call gets.

A second call of `execute_once` in the same call of `execute_with` may have a `Vec` with a buffer: nothing is said of it.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)

/-- **The `Vec` at R9 is the one that `Vec::new` makes**: capacity 0, pointer 8, length 0. -/
@[expose] public def NewVec [Kraken.Labels] (m : MachineData) : Prop := fieldOf m.dmem (reg m .r9) 0 = 0 ∧ fieldOf m.dmem (reg m .r9) 1 = 8 ∧ fieldOf m.dmem (reg m .r9) 2 = 0

public section

variable [Host] {k : Nat} {m0 : MachineData} {st : MachineState}

open CpuProve in
/-- **At `cpu::prove`'s call of `execute_with` the `Vec` is new.** -/
theorem CpuProve.AtWith.newVec (h : AtWith k m0 st) : NewVec st.data := by
  obtain ⟨hm, -⟩ := h
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hr9 : reg st.data .r9 = base m0 + BitVec.ofNat 64 8 := by
    show st.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 0 8) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [base0 hreg]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 0) (v := .lit 0) (by decide) (by heavy_decide)
    rw [hr9]
    unfold fieldOf
    rw [addr_add, hv]
    rfl
  · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 1) (v := .lit 8) (by decide) (by heavy_decide)
    rw [hr9]
    unfold fieldOf
    rw [addr_add, hv]
    rfl
  · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 2) (v := .lit 0) (by decide) (by heavy_decide)
    rw [hr9]
    unfold fieldOf
    rw [addr_add, hv]
    rfl

open ExecuteWith in
/-- **`execute_with` hands the `Vec` on as it is**, to its first call of `execute_once`. -/
theorem ExecuteWith.AtFirstOnce.newVec {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr} {rt : Runtime} {S : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : AtFirstOnce k m0 st) (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hv : NewVec m0) : NewVec st.data := by
  obtain ⟨hm, -⟩ := h
  have hA := entry_at (k := k) H hS
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hr9 : reg st.data .r9 = reg m0 .r9 := by
    show st.data.regs.get64 .r9 = _
    rw [hm.regs .r9 (.ptr 2 0) (by heavy_decide)]
    show (entry.envAt k (g0 m0) m0).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region2 hreg)]
    exact BitVec.add_zero _
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
  obtain ⟨-, -, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  have hk : ∀ j < 3, fieldOf st.data.dmem (reg m0 .r9) j = fieldOf m0.dmem (reg m0 .r9) j := fun j hj ↦ by
    unfold fieldOf
    exact wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact hso _ fun h ↦ (hov _ (by omega)).2 (inLim_stack H hS hreg h)
  unfold NewVec
  rw [hr9, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide)]
  exact hv

end

end ProverX64V3Clmul.Shim

#guard_axioms ProverX64V3Clmul.Shim.CpuProve.AtWith.newVec
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.newVec
