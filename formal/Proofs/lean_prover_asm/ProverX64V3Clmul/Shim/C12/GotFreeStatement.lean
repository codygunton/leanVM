module

public import Bridge.ProverAsm.Statement.Runtime

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-!
C12.03 · Source: Runtime/Alloc.lean, Runtime/Basic.lean and the pinned GOT calls.
The admitted release is the old block only (and runtime-owned memory through RtPostRel);
this does not enlarge the end-theorem Saved clause. Runtime/stack facts and old allocation
identity must come from the caller. Open: site census, caller discharge and native null,
failed realloc, movement, shrink and applicable unmap cases.
-/

def freeGotReturn [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Prop :=
  FreeSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "free")) .after_current_instruction, none⟩)))) →
    SlotBound m "free" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "free" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (FreePre rt S σ n a ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (FreePost rt S σ n a st.data ∧ st.data.df = false))
        ⟨m, Host.addrOf k⟩)

def reallocGotReturn [Host] (rt : Runtime) (S k n : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ReallocSpec rt S →
    Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel "realloc")) .after_current_instruction, none⟩)))) →
    SlotBound m "realloc" → StackOk m 8 →
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! "realloc" ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    (∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) →
      (RtPre rt S σ a ∧ (reg a .rdi, n) ∈ σ.live ∧ Mapped a.dmem (reg a .rdi) n ∧
        NoWrap (reg a .rdi) n ∧ (∀ i < n, ¬ scratchRet a S (reg a .rdi + BitVec.ofNat 64 i)) ∧
        0 < (reg a .rsi).toNat ∧ CallRule a) → Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (let p := reg a .rdi; let q := reg st.data .rax; let bytes := (reg a .rsi).toNat
          st.data.df = false ∧ HoleKept a st.data ∧ ∃ σ',
            (q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) a st.data ∧ σ'.live = σ.live ∧ Host.refuses) ∨
            (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n) (InRange p n) a st.data ∧
              Handed S σ σ' (InRange p n) a st.data q bytes ∧ MallocAligned bytes q ∧
              BytesAt st.data.dmem q (bytesOf a.dmem p (min n bytes)) ∧
              σ'.live = (q, bytes) :: σ.live.erase (p, n))))
        ⟨m, Host.addrOf k⟩)

end

end ProverFVDraft.Runtime
