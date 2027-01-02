module

public import Bridge.ProverAsm.Statement.Runtime

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-!
C12.02 · Source: Runtime/Alloc.lean and Runtime/X64/RustAlloc{,Zeroed}.lean. The
loaded target and ABI slots come from P.03; the selected caller owes the callee-entry
size/DF, runtime ownership and result-slot predicates. The posts preserve other live blocks
and the hole, distinguish failure, and include calloc's mathematical product before any
word truncation. A failure names its cause (`Host.refuses`), as in the callee's contract. Open: site census, caller discharge and native allocator cases.
-/

def mallocGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  MallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "malloc")) .after_current_instruction, none⟩)))) →
    SlotBound m "malloc" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "malloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ 0 < (reg a .rdi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ ((∃ σ', Allocated rt S σ σ' a st.data (reg st.data .rax) (reg a .rdi).toNat
            (MallocAligned (reg a .rdi).toNat) Host.refuses) ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def callocGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "calloc")) .after_current_instruction, none⟩)))) →
    SlotBound m "calloc" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "calloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ 0 < (reg a .rdi).toNat * (reg a .rsi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (CallocPost rt S σ a st.data Host.refuses ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def posix_memalignGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  PosixMemalignSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "posix_memalign")) .after_current_instruction, none⟩)))) →
    SlotBound m "posix_memalign" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "posix_memalign" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (PosixMemalignPre rt S σ a ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (PosixMemalignPost rt S σ a st.data Host.refuses ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

end

end ProverFVDraft.Runtime
