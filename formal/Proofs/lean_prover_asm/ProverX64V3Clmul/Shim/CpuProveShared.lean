module

public import ProverX64V3Clmul.Shim.ExecuteWith
public import ProverAsm.Contract.Prove.TableShared
import ProverAsm.Heavy

/-!
# `cpu::prove` for the pinned prover, from `execute_once` and `prove_execution`

`cpu_prove_ready`: `cpu_prove_shared` (`Contract/Prove/ExecuteShared.lean`) in the names of the pinned prover
(`readyVocab`), with `execute_with`'s contract from `execute_once`'s (`execute_with_spec`). The premises on the prover's
own code are those two contracts, and what `execute_with`'s run is in terms of `execute_once`'s results (`OnceRuns`).

`tb`, `cell`, `off`: the dispatcher's thread-local storage, its `WORKER_ID` and `SCRATCH`'s offset. `σs`, `ms`: the
start from which a pool that was set up stays set up.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

public section

/-- **A call of `cpu::prove` from the ready state.** At its return the state is ready again (`readyVocab_at`: `IN_TASK`
clear, and a pool that was set up is set up, with the same threads), memory changed only in the result, the shared
memory and what `CallPost` allows, and the result is `cpu::prove`'s. The run may also end in `Stp`, where
`execute_once`'s contract may end. -/
theorem cpu_prove_ready [Host] {Trace Block : Type} {k k' : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') {tb cell : BitVec 64} {off : Nat}
    {σs : RtState} {ms : MachineData} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState}
    {H0 : BitVec 64 → Prop} {m0 : MachineData} {S Sc So : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {ρ : Nat} (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt (readyVocab tb cell off σs ms) S σ0 H0
      [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hrun : ∀ program, OnceRuns C R x program)
    {Stp : MachineState → Prop} (hStp : ∀ st, AtAllocFailure st → Stp st)
    (hone : ExecuteOnceSharedIn Stp (readyVocab tb cell off σs ms) PR R XR rt So x
      (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ProveExecutionShared (readyVocab tb cell off σs ms).whole (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR C XR rt
      Sc x)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ' H', CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧
        (readyVocab tb cell off σs ms).Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0
          (view σ' H' (outKept σ0 m0 H0)) st.data.dmem) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_shared hp hpre hsh hin hu hl hZ hO hStp (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw hrun hone hSo)
    hpe hmc hfree hS

end

#guard_axioms cpu_prove_ready

end ProverAsm.Contract.Prove.EntryImage
