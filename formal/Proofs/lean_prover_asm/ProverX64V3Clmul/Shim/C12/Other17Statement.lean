module

public import Bridge.ProverAsm.Statement.Runtime

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-!
C12.17 (other externals) · Source: Runtime/{Libc,Setup}.lean, TCB-runtime.md and pinned
asm 181598 (log10), 401649–401665 (destructor weak-symbol guard and tail jump), and the
named RandomInit sites. C12.06 supplies image/TLS and targets; C12.05 supplies stack;
C12.18 owes entropy stop provenance.
-/

/-- C12.17 · Normal log10 call adapter. Its consumer needs a return, not an XMM0 value.

As `Log10Spec` asks, the state at the callee's entry has to meet the calling rule (`CallRule`), with the C library's fixed bytes in place and an argument that is not zero and has a clear sign bit.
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

/-- C12.17 · Linked destructor arm. The conditional external is CxaThreadAtexitSpec.
Open: the weak-symbol guard walk and actual destructor, live TLS object and DSO arguments
at first-use callers. The run may end at this call where the C library has no memory for the destructor's record (`DtorNoMemory`). -/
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

end

end ProverFVDraft.Runtime
