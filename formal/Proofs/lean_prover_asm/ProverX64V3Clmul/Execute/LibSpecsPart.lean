module

public import ProverAsm.Runtime.X64.Budget
public import ProverX64V3Clmul.Execute.LibSpecsDef
public import ProverX64V3Clmul.Runtime.Ghost.CfgOk

/-!
# Part of `LibSpecs` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.LibSpecs`: `LibSpecs.up`, and `LibSpecs.seqOk`, the program's own run with a
budget at which a function's proof takes it.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- With more stack. -/
theorem LibSpecs.up (h : LibSpecs rt S0) (hS : S0 ≤ S) : LibSpecs rt S :=
  ⟨h.malloc.up hS, h.calloc.up hS, h.realloc.up hS, h.free.up hS, h.memcpy.up hS, h.memmove.up hS, h.memset.up hS⟩

/-- **The program's own run**, its calls with `S0` bytes of stack, is one that the functions' proofs take. -/
theorem LibSpecs.seqOk (h : LibSpecs rt S0) : (seqCfg (rt.withBudget S0)).Ok :=
  seq_ok (fun _ hS ↦ h.malloc.up hS) (fun _ hS ↦ h.calloc.up hS) (fun _ hS ↦ h.realloc.up hS)
    (fun _ hS ↦ h.free.up hS) (fun _ hS ↦ h.memcpy.up hS) (fun _ hS ↦ h.memmove.up hS) fun _ hS ↦ h.memset.up hS

end

end ProverX64V3Clmul.Execute
