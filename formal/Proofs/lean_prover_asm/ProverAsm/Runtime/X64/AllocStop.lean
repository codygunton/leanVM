module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The stops of a failed allocation

`AllocStop`: the machine is at `handle_alloc_error`, or at `raw_vec::handle_error` with a layout's alignment in RDI.
With `0` in RDI, `handle_error` reports a capacity overflow, which is not an allocation failure.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `alloc::handle_alloc_error`'s label. -/
def handleAllocErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

/-- **The machine is at the stop of a failed allocation.** -/
def AllocStop [Kraken.Labels] (st : MachineState) : Prop :=
  st.pc = Kraken.label! handleAllocErrorLabel ∨ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0)

/-- **A stop that is a failed allocation when `c` holds.** `c` is a bound on the sizes. Without it the machine may be at
another stop entry, as a capacity overflow. -/
def AllocStopIf [Kraken.Labels] (c : Prop) (st : MachineState) : Prop := AtStop st ∧ (c → AllocStop st)

/-- **A contract whose run stops only at a failed allocation when `c` holds**: `SpecOrStop` with `AllocStopIf`. -/
def SpecOrAllocIf [Host] (c : Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocStopIf c st) ⟨m, entry⟩

/-- **The bound on the number `T` of threads** under which no size that a dispatch computes from it overflows: at most
`128 * T` bytes, below `2 ^ 63`. The writer of the fact is the set-up of `TOPOLOGY`. -/
def FewThreads (T : Nat) : Prop := T < 2 ^ 56

end

public section

theorem AllocStop.atStop [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AtStop st := by
  rcases h with h | ⟨h, -⟩
  · exact ⟨_, by simp [handleAllocErrorLabel, stopEntries], h⟩
  · exact ⟨_, by simp [rawVecHandleErrorLabel, stopEntries], h⟩

theorem AllocStop.to_if [Kraken.Labels] {c : Prop} {st : MachineState} (h : AllocStop st) : AllocStopIf c st :=
  ⟨h.atStop, fun _ ↦ h⟩

theorem AllocStopIf.weaken [Kraken.Labels] {c c' : Prop} {st : MachineState} (h : AllocStopIf c st) (hc : c' → c) :
    AllocStopIf c' st := ⟨h.1, fun h' ↦ h.2 (hc h')⟩

/-- A stop on a path that `c` excludes. -/
theorem AllocStopIf.dead [Kraken.Labels] {c : Prop} {st : MachineState} (h : AtStop st) (hc : c → False) :
    AllocStopIf c st := ⟨h, fun h' ↦ (hc h').elim⟩

theorem SpecOrAllocIf.orStop [Host] {c : Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrAllocIf c entry P Q) : SpecOrStop entry P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.1

end

end ProverAsm.Runtime
