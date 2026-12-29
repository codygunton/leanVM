module

public import Bridge.ProverAsm.Statement.Runtime

namespace Deployment.C12

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-!
C12.17 (other externals) · Source: Runtime/{Libc,Setup}.lean, TCB-runtime.md and pinned
asm 181598 (log10), 401649–401665 (destructor weak-symbol guard and tail jump), and the
named RandomInit sites. C12.06 supplies image/TLS and targets; C12.05 supplies stack;
C12.18 owes entropy stop provenance.
-/

/-- C12.17 · Linked destructor arm. The conditional external is CxaThreadAtexitSpec.
Open: the weak-symbol guard walk and actual destructor, live TLS object and DSO arguments
at first-use callers. -/
def destructorTailReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CxaThreadAtexitSpec rt S → CxaThreadAtexitLinked →
  Host.prog[k]? = some (.instr (.regular .W64 .W64
    (.jmp (.mem ⟨some .rip, none,
      .sub (.label (gotLabel "__cxa_thread_atexit_impl")) .after_current_instruction⟩)))) →
  SlotBound m "__cxa_thread_atexit_impl" → RtPre rt S σ m → m.df = false →
  Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧
    rspOf st.data = rspOf m + 8#64 ∧ st.data.df = false ∧
    ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live ∧ HoleKept m st.data)
    ⟨m, Host.addrOf k⟩

end

end Deployment.C12
