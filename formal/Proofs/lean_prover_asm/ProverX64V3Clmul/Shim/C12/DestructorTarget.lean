import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.Destructor
import ProverAsm.Heavy

/-!
# C12.17, the registration of a destructor: the statement and the theorem that proves it

`Deployment.C12.Target.<name>` is the statement `ProverFVDraft.Runtime.<name>`, written out. It is that statement by definition
(`<name>_eq`), so its theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.17 · Linked destructor arm. The conditional external is CxaThreadAtexitSpec.
Open: the weak-symbol guard walk and actual destructor, live TLS object and DSO arguments
at first-use callers.

RDX, the handle, is the address of the image's word for it, as `register` passes it: with `0` there glibc can follow a null pointer. The entry meets the calling rule
(`CallRule`: RSP is 8 modulo 16 and the direction flag is clear).

The call returns `0`, or the run ends at this call, where the C library has no memory for the destructor's record (`DtorNoMemory`). -/
def destructorTailReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CxaThreadAtexitSpec rt S → CxaThreadAtexitLinked →
  Host.prog[k]? = some (.instr (.regular .W64 .W64
    (.jmp (.mem ⟨some .rip, none,
      .sub (.label (gotLabel "__cxa_thread_atexit_impl")) .after_current_instruction, none⟩)))) →
  SlotBound m "__cxa_thread_atexit_impl" → RtPre rt S σ m → CallRule m → reg m .rdx = addrOf dsoHandleWordLabel →
  Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧
    rspOf st.data = rspOf m + 8#64 ∧ st.data.df = false ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
    ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live ∧ HoleKept m st.data) ∨ DtorNoMemory m st)
    ⟨m, Host.addrOf k⟩

theorem destructorTailReturn_eq [Host] : Deployment.C12.Target.destructorTailReturn = ProverFVDraft.Runtime.destructorTailReturn := rfl

theorem destructorTailReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.destructorTailReturn rt S k σ m :=
  ProverFVDraft.Runtime.destructorTailReturn_holds rt S k σ m

#guard_axioms destructorTailReturn_eq
#guard_axioms destructorTailReturn_holds

end Deployment.C12.Target
