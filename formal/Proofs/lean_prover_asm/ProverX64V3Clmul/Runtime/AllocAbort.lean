module

public import ProverX64V3Clmul.Shim.Spec
public import ProverAsm.Runtime.X64.AllocStop

/-!
# The allocation failure entries that are also `AbortStop` (x86-64)

`AllocAbort`: `AtAllocFailure` and the trusted `AbortStop` together. `AbortStop` has `raw_vec::handle_error` only with RDI not `0`; `AtAllocFailure` has it with any
RDI. `SpecOrAbort`: a contract whose run returns or reaches `AllocAbort`.

These are predicates on labels, under any `Kraken.Labels`: a state at `handle_error` with RDI `0` satisfies `AllocAbort` if an entry of `abortEntries` has the
same address. Nothing here says that the process ends, or that a run reaches the label.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **An allocation failure's entry that is an `AbortStop`.** -/
def AllocAbort [Host] (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st ∧ Host.refuses

/-- **A contract whose run returns or reaches `AllocAbort`**: from `entry`, in any state `m` satisfying `P`, the machine inevitably returns as in `Spec`
or reaches `AllocAbort`. -/
def SpecOrAbort [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocAbort st) ⟨m, entry⟩

end

public section

/-- `handle_alloc_error`. -/
theorem AllocAbort.of_alloc [Host] {st : MachineState}
    (h : st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error") (hr : Host.refuses) : AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries], h⟩, .inl ⟨_, by simp [abortEntries], h⟩, hr⟩

/-- `raw_vec::handle_error` with RDI not `0`. -/
theorem AllocAbort.of_raw [Host] {st : MachineState} (h : st.pc = Kraken.label! rawVecHandleErrorLabel) (h0 : reg st.data .rdi ≠ 0) (hr : Host.refuses) :
    AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries, rawVecHandleErrorLabel], h⟩, .inr ⟨h, h0⟩, hr⟩

/-- A failed allocation's stop, with the refusal, is an `AllocAbort`. -/
theorem AllocAbort.of_stop [Host] {st : MachineState} (h : ProverAsm.Runtime.AllocStop st) : AllocAbort st :=
  h.1.elim (fun h0 ↦ .of_alloc h0 h.2) fun h0 ↦ .of_raw h0.1 h0.2 h.2

/-- A failed allocation's entry is a stop entry. -/
theorem AllocAbort.atStop [Host] {st : MachineState} (h : AllocAbort st) : AtStop st := by
  obtain ⟨⟨l, hl, h⟩, -⟩ := h
  refine ⟨l, ?_, h⟩
  simp only [allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [stopEntries]

theorem SpecOrAbort.orAlloc [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    Shim.SpecOrAlloc entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right (·.1)

theorem SpecOrAbort.orStop [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    SpecOrStop entry P Q := h.orAlloc.orStop

end

end ProverX64V3Clmul.Runtime
