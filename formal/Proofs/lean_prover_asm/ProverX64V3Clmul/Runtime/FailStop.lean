module

public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# The stops of a call whose model may fail (x86-64)

`FailStop F`: the process ends at a failed allocation (`AllocAbort`), or `F` holds, the model's failure, and the process ends at an
allocation failure's entry, a capacity overflow too (`AtAllocFailure`). A call whose model
succeeds stops only at a failed allocation (`FailStop.abort`), so the error paths need no narrower contract of what formats their messages.
`SpecOrFail`: a contract with these stops, `F` a statement on the entry state.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **A failed allocation ends the process, or, where `F` holds, an allocation failure's entry.** -/
def FailStop [Kraken.Labels] (F : Prop) (st : MachineState) : Prop := AllocAbort st ∨ F ∧ AtAllocFailure st

/-- **A contract whose run may stop at a failed allocation, or where `F` holds at an allocation failure's entry.** -/
def SpecOrFail [Host] (entry : Int64) (P : MachineData → Prop) (F : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ FailStop (F m) st) ⟨m, entry⟩

end

public section

variable {F G : Prop}

/-- A failed allocation is one of these stops. -/
instance [Kraken.Labels] {st : MachineState} : Coe (AllocAbort st) (FailStop F st) := ⟨.inl⟩

theorem FailStop.of_alloc [Kraken.Labels] {st : MachineState} (hF : F) (h : AtAllocFailure st) : FailStop F st :=
  .inr ⟨hF, h⟩

theorem FailStop.imp [Kraken.Labels] {st : MachineState} (h : FailStop F st) (hF : F → G) : FailStop G st :=
  Or.imp_right (And.imp_left hF) h

/-- **Where the model does not fail, only a failed allocation stops.** -/
theorem FailStop.abort [Kraken.Labels] {st : MachineState} (h : FailStop F st) (hF : ¬ F) : AllocAbort st :=
  h.elim id fun h ↦ absurd h.1 hF

theorem FailStop.atAlloc [Kraken.Labels] {st : MachineState} (h : FailStop F st) : AtAllocFailure st :=
  h.elim (·.1) (·.2)

theorem FailStop.atStop [Kraken.Labels] {st : MachineState} (h : FailStop F st) : AtStop st :=
  Shim.atStop_of_atAllocFailure h.atAlloc

theorem SpecOrFail.abort [Host] {entry : Int64} {P F : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrFail entry P F Q) :
    SpecOrAbort entry (fun m ↦ P m ∧ ¬ F m) Q := fun m hm ↦ (h m hm.1).mono fun _ h ↦ h.imp_right (·.abort hm.2)

end

end ProverX64V3Clmul.Runtime
