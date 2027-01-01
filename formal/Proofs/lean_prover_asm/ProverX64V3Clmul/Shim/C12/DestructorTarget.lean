import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.Destructor
import ProverAsm.Heavy

/-!
# C12.17Other: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.17Other.lean`, word for word, under its file's imports and
opens. It is `ProverFVDraft.Runtime.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

/-- C12.17 · Linked destructor arm. The conditional external is CxaThreadAtexitSpec.
Open: the weak-symbol guard walk and actual destructor, live TLS object and DSO arguments
at first-use callers.

The text was corrected on 31 December 2026. The new premise is that RDX, the handle, is the address of the image's word for it, as `register` passes it. The old text
took any handle, but with `0` there glibc can follow a null pointer.

It was corrected again on 1 January 2027, with the library's contracts: the entry also meets the calling rule (`CallRule`: RSP is 8 modulo 16 and
the direction flag is clear), not only a clear direction flag.

Corrected a third time on 1 January 2027, with the library's contract: the run may also end at this call, where the C library has no memory for the destructor's record (`DtorNoMemory`). The old
text said that the call always returns. The return value, `0`, is new. -/
def destructorTailReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CxaThreadAtexitSpec rt S → CxaThreadAtexitLinked →
  Host.prog[k]? = some (.instr (.regular .W64 .W64
    (.jmp (.mem ⟨some .rip, none,
      .sub (.label (gotLabel "__cxa_thread_atexit_impl")) .after_current_instruction⟩)))) →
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
