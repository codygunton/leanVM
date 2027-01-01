import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.GotAlloc
import ProverAsm.Heavy

/-!
# C12.02: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.02.lean`, word for word, under its file's imports and
opens. It is `ProverFVDraft.Runtime.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).

The text was corrected on 31 December 2026, with the library's contracts: the state at the callee's entry meets the calling rule (`CallRule`), not only
a clear direction flag.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

def mallocGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  MallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "malloc")) .after_current_instruction⟩)))) →
    SlotBound m "malloc" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "malloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ 0 < (reg a .rdi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ ((∃ σ', Allocated rt S σ σ' a st.data (reg st.data .rax) (reg a .rdi).toNat
            (MallocAligned (reg a .rdi).toNat)) ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def callocGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  CallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "calloc")) .after_current_instruction⟩)))) →
    SlotBound m "calloc" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "calloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ 0 < (reg a .rdi).toNat * (reg a .rsi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (CallocPost rt S σ a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def posix_memalignGotReturn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Prop :=
  PosixMemalignSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "posix_memalign")) .after_current_instruction⟩)))) →
    SlotBound m "posix_memalign" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "posix_memalign" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (PosixMemalignPre rt S σ a ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (PosixMemalignPost rt S σ a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

theorem mallocGotReturn_eq [Host] : Deployment.C12.Target.mallocGotReturn = ProverFVDraft.Runtime.mallocGotReturn := rfl

theorem mallocGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.mallocGotReturn rt S k σ m :=
  ProverFVDraft.Runtime.mallocGotReturn_holds rt S k σ m

theorem callocGotReturn_eq [Host] : Deployment.C12.Target.callocGotReturn = ProverFVDraft.Runtime.callocGotReturn := rfl

theorem callocGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.callocGotReturn rt S k σ m :=
  ProverFVDraft.Runtime.callocGotReturn_holds rt S k σ m

theorem posix_memalignGotReturn_eq [Host] : Deployment.C12.Target.posix_memalignGotReturn = ProverFVDraft.Runtime.posix_memalignGotReturn := rfl

theorem posix_memalignGotReturn_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.posix_memalignGotReturn rt S k σ m :=
  ProverFVDraft.Runtime.posix_memalignGotReturn_holds rt S k σ m

#guard_axioms mallocGotReturn_eq
#guard_axioms mallocGotReturn_holds
#guard_axioms callocGotReturn_eq
#guard_axioms callocGotReturn_holds
#guard_axioms posix_memalignGotReturn_eq
#guard_axioms posix_memalignGotReturn_holds

end Deployment.C12.Target
