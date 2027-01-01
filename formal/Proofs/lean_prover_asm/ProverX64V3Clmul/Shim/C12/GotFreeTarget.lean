import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Shim.C12.GotFree
import ProverAsm.Heavy

/-!
# C12.03: the fixed text against the landed one

`Deployment.C12.Target.<name>` is the fixed text of `drafts/targets/C12.03.lean`, word for word, under its file's imports and
opens. It is `ProverFVDraft.Runtime.<name>` by definition (`<name>_eq`), so the landed theorem proves it (`<name>_holds`).

The text was corrected on 31 December 2026, with the library's contracts: the state at the callee's entry meets the calling rule (`CallRule`), not only
a clear direction flag.
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

def freeGotReturn [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Prop :=
  FreeSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "free")) .after_current_instruction⟩)))) →
    SlotBound m "free" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "free" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (FreePre rt S σ n a ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (FreePost rt S σ n a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def reallocGotReturn [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ReallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "realloc")) .after_current_instruction⟩)))) →
    SlotBound m "realloc" → StackOk m 8 →
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "realloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ (reg a .rdi, n) ∈ σ.live ∧ Mapped a.dmem (reg a .rdi) n ∧
        NoWrap (reg a .rdi) n ∧ (∀ i < n, ¬ scratchRet a S (reg a .rdi + BitVec.ofNat 64 i)) ∧
        0 < (reg a .rsi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (let p := reg a .rdi; let q := reg st.data .rax; let bytes := (reg a .rsi).toNat
          st.data.df = false ∧ HoleKept a st.data ∧ ∃ σ',
            (q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) a st.data ∧ σ'.live = σ.live) ∨
            (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n) (InRange p n) a st.data ∧
              Handed S σ σ' (InRange p n) a st.data q bytes ∧ MallocAligned bytes q ∧
              BytesAt st.data.dmem q (bytesOf a.dmem p (min n bytes)) ∧
              σ'.live = (q, bytes) :: σ.live.erase (p, n))))
        ⟨m, Host.addrOf k⟩)

theorem freeGotReturn_eq [Host] : Deployment.C12.Target.freeGotReturn = ProverFVDraft.Runtime.freeGotReturn := rfl

theorem freeGotReturn_holds [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.freeGotReturn rt S k n σ m :=
  ProverFVDraft.Runtime.freeGotReturn_holds rt S k n σ m

theorem reallocGotReturn_eq [Host] : Deployment.C12.Target.reallocGotReturn = ProverFVDraft.Runtime.reallocGotReturn := rfl

theorem reallocGotReturn_holds [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Deployment.C12.Target.reallocGotReturn rt S k n σ m :=
  ProverFVDraft.Runtime.reallocGotReturn_holds rt S k n σ m

#guard_axioms freeGotReturn_eq
#guard_axioms freeGotReturn_holds
#guard_axioms reallocGotReturn_eq
#guard_axioms reallocGotReturn_holds

end Deployment.C12.Target
