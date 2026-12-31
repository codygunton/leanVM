import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.Log10
import ProverAsm.Heavy

/-!
# C12.17Other: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.17Other.lean`, word for word, under its file's imports and
opens. It is `ProverFVDraft.Runtime.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.17 · Normal log10 call adapter. Its consumer needs a return, not an XMM0 value. -/
def log10GotReturn [Host] (S k : Nat) (m : MachineData) : Prop :=
  Log10Spec S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "log10")) .after_current_instruction⟩)))) →
    SlotBound m "log10" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "log10" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (StackOk a S) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (NoEffectPost S a st.data))
        ⟨m, Host.addrOf k⟩)

theorem log10GotReturn_eq [Host] : Deployment.C12.Target.log10GotReturn = ProverFVDraft.Runtime.log10GotReturn := rfl

theorem log10GotReturn_holds [Host] (S k : Nat) (m : MachineData) : Deployment.C12.Target.log10GotReturn S k m :=
  ProverFVDraft.Runtime.log10GotReturn_holds S k m

#guard_axioms log10GotReturn_eq
#guard_axioms log10GotReturn_holds

end Deployment.C12.Target
