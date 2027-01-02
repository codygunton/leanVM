module

public import Bridge.ProverAsm.Statement.Runtime

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-!
C12.01 · Conditional GOT-call adapters for the memory leaf calls. Source: Runtime/Libc.lean
and the pinned GOT-indirect instructions. P.03 supplies slots; each pinned caller supplies
its own stack and callee-entry range predicates. The return post does not add DF for bcmp.
Open: pin and discharge each actual caller instance; native nonempty copy, overlapping
move and equal/unequal compare cases. The adapters also state the stack/target transition
without assuming any callee range predicate for that transition.
-/

def memcpyGotReturn [Host] (rt : Runtime) (S k : Nat) (m : MachineData) : Prop :=
  MemcpySpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "memcpy")) .after_current_instruction, none⟩)))) →
    SlotBound m "memcpy" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memcpy" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (MemcpyPre a ∧ StackOk a S ∧ DataRule rt (CopyMem S a) a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (UpToScratch S MemcpyPost a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def memsetGotReturn [Host] (rt : Runtime) (S k : Nat) (m : MachineData) : Prop :=
  MemsetSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "memset")) .after_current_instruction, none⟩)))) →
    SlotBound m "memset" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memset" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (MemsetPre a ∧ StackOk a S ∧ DataRule rt (CopyMem S a) a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (UpToScratch S MemsetPost a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def memmoveGotReturn [Host] (rt : Runtime) (S k : Nat) (m : MachineData) : Prop :=
  MemmoveSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "memmove")) .after_current_instruction, none⟩)))) →
    SlotBound m "memmove" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "memmove" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (MemmovePre S a ∧ DataRule rt (CopyMem S a) a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (UpToScratch S MemmovePost a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def bcmpGotReturn [Host] (S k : Nat) (m : MachineData) : Prop :=
  BcmpSpec S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "bcmp")) .after_current_instruction, none⟩)))) →
    SlotBound m "bcmp" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "bcmp" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (BcmpPre S a ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (BcmpPost S a st.data))
        ⟨m, Host.addrOf k⟩)

end

end ProverFVDraft.Runtime
