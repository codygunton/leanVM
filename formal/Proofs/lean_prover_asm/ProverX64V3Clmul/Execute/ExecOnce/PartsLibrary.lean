module

public import ProverAsm.Contract.Prove.RuntimeParts
public import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks

/-!
# Prove's library from the parts of the runtime's contracts

`proveLibrary_of_parts`: `proveLibrary_of_stacks` with `RuntimeParts` for `RuntimeContracts`. Each theorem on Prove's run that takes `ProveLibrary` can take it from here.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverAsm.Contract.Prove.EntryImage (ProveLibrary)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced RuntimeParts)

public section

/-- **`ProveLibrary` with stacks that fit**, from the placed code and `RuntimeParts`. -/
theorem proveLibrary_of_parts [Host] {rt : Runtime} {T Sl Sc Sp Sw lib off : Nat} {tb : BitVec 64} {A : Attrs} {K : PthreadKeys} (hl : ListPlaced)
    (P : RuntimeParts rt Sl Sc Sp Sw lib tb off A K) (hdk : DfKept) (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hW : rt.budget + 51888 ≤ Sw) :
    ∃ Sc, ProveLibrary rt T Sw (rt.budget + 5896 + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off ∧ rt.budget + 6128 ≤ Sc ∧
      Sc + SegRun.workerFrame ≤ Sw ∧ Sc + SegRun.workerFrame + drainFrame + 232 ≤ rt.budget + 5896 + WalkMem.walkFrame :=
  proveLibrary_of_stacks (P.contracts hl) hdk hT hW

end

#guard_axioms proveLibrary_of_parts

end ProverX64V3Clmul.Execute.ExecOnce
