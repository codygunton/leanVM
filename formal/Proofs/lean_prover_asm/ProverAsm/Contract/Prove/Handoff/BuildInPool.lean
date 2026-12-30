module

public import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
import all ProverAsm.Contract.Prove.Handoff.Retained
import ProverAsm.Heavy

/-!
# The pool at the build's end, in the chain of its cuts (x86-64)

`BuildInPool` has the pool at the chain's own state at 2656. Here is what each start has there.

- `PoolUpAt2656`: a pool that is ready, with its placement and `IN_TASK` clear; **`RetainedCut.pool`**: what the process keeps at 2656 has it, for each start.

**Not said**: `BuildInPool` is from 118 on; the path of the whole call (`prove_passes`) has `RetainedCut`, so the ready pool, but not the `DispatchRt` from 118.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **A pool at the build's end**: it is ready, with its placement, and `IN_TASK` is clear. -/
def PoolUpAt2656 [Kraken.Labels] (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) : Prop :=
  ∃ σ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧ ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0

end

public section

variable [Host]

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop}

/-- **What the process keeps at 2656 has a ready pool.** -/
theorem RetainedCut.pool {cut : MachineData} {e : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m cut e) : PoolUpAt2656 tb tlsOff e.data := by
  obtain ⟨σb, T, pool, wp, sc, _, _, -, -, -, -, P, -⟩ := h.endCut
  obtain ⟨-, -, -, -, h1, h2, -, h3, -, h4, -, h5, -⟩ := P
  exact ⟨σb, T, pool, wp, sc, h1, h2, h3, h4, h5⟩

end

end

#guard_axioms RetainedCut.pool

end ProverAsm.Contract.Prove.Handoff
