module

public import ProverX64V3Clmul.Shim.Spec

/-!
# A run that ends the process at a failed allocation (x86-64)

`AllocAbort`: an allocation failure's entry (`AtAllocFailure`) from which no thread comes back (`AbortStop`): `raw_vec::handle_error` with RDI `0` is a panic
(a capacity overflow), so it is not one. `SpecOrAbort`: a contract whose run may stop there.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **The process ends at a failed allocation**, not at a capacity overflow's panic. -/
def AllocAbort [Kraken.Labels] (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st

/-- **A contract whose run may end the process at a failed allocation**: from `entry`, in any state `m` satisfying `P`, the machine inevitably returns as in `Spec`
or reaches `AllocAbort`. -/
def SpecOrAbort [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocAbort st) ⟨m, entry⟩

end

public section

/-- `handle_alloc_error`. -/
theorem AllocAbort.of_alloc [Kraken.Labels] {st : MachineState}
    (h : st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error") : AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries], h⟩, .inl ⟨_, by simp [abortEntries], h⟩⟩

/-- `raw_vec::handle_error` with a layout's alignment in RDI. -/
theorem AllocAbort.of_raw [Kraken.Labels] {st : MachineState} (h : st.pc = Kraken.label! rawVecHandleErrorLabel) (h0 : reg st.data .rdi ≠ 0) :
    AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries, rawVecHandleErrorLabel], h⟩, .inr ⟨h, h0⟩⟩

theorem SpecOrAbort.orAlloc [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    Shim.SpecOrAlloc entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right (·.1)

theorem SpecOrAbort.orStop [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    SpecOrStop entry P Q := h.orAlloc.orStop

end

end ProverX64V3Clmul.Runtime
