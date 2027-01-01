module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.Prove

/-!
# The stop of a failed `Vec` allocation

`FailStop`: the machine is at `raw_vec::handle_error` with a layout's alignment in RDI, so not at a capacity overflow
(RDI
`0`). It is an `AllocStop`, and the end statement's allocation failure (`AtAllocFailure`) with the capacity overflow
excluded (`FailStop.failure`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **The machine is at the stop of a failed `Vec` allocation.** -/
@[expose] public def FailStop [Host] (st : MachineState) : Prop :=
  st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0 ∧ Host.refuses

/-- **A contract whose run stops only at a failed `Vec` allocation**: `SpecOrStop` with `FailStop`. -/
@[expose] public def SpecOrFail [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ FailStop st) ⟨m, entry⟩

public section

variable [Host] {st : MachineState}

theorem FailStop.alloc (h : FailStop st) : AllocStop st := ⟨.inr ⟨h.1, h.2.1⟩, h.2.2⟩

/-- **The cause of a null answer**: what the allocator's contract says beside it. With `Host.refuses` as `why`, this is the first step from a call to its stop. -/
theorem Allocated.cause {rt : Runtime} {S n : Nat} {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64} {al : BitVec 64 → Prop} {why : Prop}
    (h : Allocated rt S σ σ' m m' p n al why) (h0 : p = 0) : why := (h.2.1.resolve_right fun h ↦ h.1 h0).2.2

/-- The same for an error of `posix_memalign`. -/
theorem PosixMemalignPost.cause {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData} {why : Prop}
    (h : PosixMemalignPost rt S σ m m' why) (h0 : (reg m' .rax).setWidth 32 ≠ 0) : why :=
  let ⟨_, h, _⟩ := h
  (h.resolve_left fun h ↦ h0 h.1).2.2.2

theorem FailStop.atStop (h : FailStop st) : AtStop st := h.alloc.atStop

theorem SpecOrFail.orStop {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrFail entry P Q) : SpecOrStop entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right FailStop.atStop

/-- A dispatch's claims may end at it: it is a stop entry, and it ends the process. -/
theorem failStop_ok : StopsOk FailStop := ⟨fun _ h ↦ h.atStop, .inl fun _ h ↦ .inr ⟨h.1, h.2.1⟩⟩

/-- **It is the end statement's allocation failure**, not a capacity overflow. -/
theorem FailStop.failure (h : FailStop st) : ProverAsm.Statement.AtAllocFailure st ∧
    (st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → reg st.data .rdi ≠ 0) :=
  ⟨⟨_, by simp [ProverAsm.Statement.allocFailureEntries, rawVecHandleErrorLabel], h.1⟩, fun _ ↦ h.2.1⟩

end

end ProverAsm.Runtime
