module

public import ProverX64V3Clmul.Shim.Spec

/-!
# Contracts whose run may stop, x86v3clmul

`SpecOr Stp`: `SpecOrStop` with the stop a parameter, so that one proof gives both the contract whose
run may stop anywhere (`SpecOrStop`, `AtStop`) and, its sizes bounded, the one whose run stops only on
an allocation failure (`SpecOrAlloc`, `AtAllocFailure`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **A contract whose run may stop at `Stp`**: from `entry`, in any state `m` satisfying `P`, the
machine inevitably returns as in `Spec` or reaches `Stp`. -/
def SpecOr [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

end

end ProverX64V3Clmul.Hash
