import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.Log10
import ProverAsm.Heavy

/-!
# C12.17, the call of `log10`: the statement and the theorem that proves it

`Deployment.C12.Target.<name>` is the statement `ProverFVDraft.Runtime.<name>`, written out. It is that statement by definition
(`<name>_eq`), so its theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.17 · Normal log10 call adapter. Its consumer needs a return, not an XMM0 value.

As `Log10Spec` asks, the state at the callee's entry has to meet the calling rule (`CallRule`: RSP is 8 modulo 16 and the direction flag is clear), with the C library's fixed bytes in place and an argument that is not zero and has a clear sign bit.
The pinned code calls `log10` with an absolute value that it has compared with zero. -/
def log10GotReturn [Host] (rt : Runtime) (S k : Nat) (m : MachineData) : Prop :=
  Log10Spec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "log10")) .after_current_instruction, none⟩)))) →
    SlotBound m "log10" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "log10" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      StackOk a S ∧ CallRule a ∧ 0 < a.zmms.zmm0.toNat % 2 ^ 64 ∧ a.zmms.zmm0.toNat % 2 ^ 64 < 2 ^ 63 ∧ rt.DataOk (scratchRet a S) a.dmem → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (NoEffectPost S a st.data))
        ⟨m, Host.addrOf k⟩)

theorem log10GotReturn_eq [Host] : Deployment.C12.Target.log10GotReturn = ProverFVDraft.Runtime.log10GotReturn := rfl

theorem log10GotReturn_holds [Host] (rt : Runtime) (S k : Nat) (m : MachineData) : Deployment.C12.Target.log10GotReturn rt S k m :=
  ProverFVDraft.Runtime.log10GotReturn_holds rt S k m

#guard_axioms log10GotReturn_eq
#guard_axioms log10GotReturn_holds

end Deployment.C12.Target
