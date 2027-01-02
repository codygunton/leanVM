import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.GotMem
import ProverAsm.Heavy

/-!
# C12.01: the statements and the theorems that prove them

`Deployment.C12.Target.<name>` is the statement `ProverFVDraft.Runtime.<name>`, written out. It is that statement by definition
(`<name>_eq`), so its theorem proves it (`<name>_holds`).

The state at the callee's entry has to meet the calling rule (`CallRule`: RSP is 8 modulo 16 and the direction flag is clear). For the
three functions that write it is `DataRule`, which also asks for the fixed bytes of the C library's data that they read.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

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

theorem memcpyGotReturn_eq [Host] : Deployment.C12.Target.memcpyGotReturn = ProverFVDraft.Runtime.memcpyGotReturn := rfl

theorem memcpyGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) : Deployment.C12.Target.memcpyGotReturn rt S k m :=
  ProverFVDraft.Runtime.memcpyGotReturn_holds S k m

theorem memsetGotReturn_eq [Host] : Deployment.C12.Target.memsetGotReturn = ProverFVDraft.Runtime.memsetGotReturn := rfl

theorem memsetGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) : Deployment.C12.Target.memsetGotReturn rt S k m :=
  ProverFVDraft.Runtime.memsetGotReturn_holds S k m

theorem memmoveGotReturn_eq [Host] : Deployment.C12.Target.memmoveGotReturn = ProverFVDraft.Runtime.memmoveGotReturn := rfl

theorem memmoveGotReturn_holds [Host] {rt : Runtime} (S k : Nat) (m : MachineData) : Deployment.C12.Target.memmoveGotReturn rt S k m :=
  ProverFVDraft.Runtime.memmoveGotReturn_holds S k m

theorem bcmpGotReturn_eq [Host] : Deployment.C12.Target.bcmpGotReturn = ProverFVDraft.Runtime.bcmpGotReturn := rfl

theorem bcmpGotReturn_holds [Host] (S k : Nat) (m : MachineData) : Deployment.C12.Target.bcmpGotReturn S k m :=
  ProverFVDraft.Runtime.bcmpGotReturn_holds S k m

#guard_axioms memcpyGotReturn_eq
#guard_axioms memcpyGotReturn_holds
#guard_axioms memsetGotReturn_eq
#guard_axioms memsetGotReturn_holds
#guard_axioms memmoveGotReturn_eq
#guard_axioms memmoveGotReturn_holds
#guard_axioms bcmpGotReturn_eq
#guard_axioms bcmpGotReturn_holds

end Deployment.C12.Target
