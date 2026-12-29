module

public import ProverAsm.Contract.Prove.Execution
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# Part of `ExecutionFreed` (x86-64)

Declarations of `ProverAsm.Contract.Prove.ExecutionFreed`:
`Source`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **A byte that the runtime may come to own or hand out in a call** from `m`, the runtime at `σ`: its own, not data
memory, or in a block that the call frees (`Fd`). -/
def Source (σ : RtState) (m : MachineData) (Fd : HeapBlock → Prop) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b, Fd b ∧ InRange b.1 b.2 p

end

end ProverAsm.Contract.Prove
