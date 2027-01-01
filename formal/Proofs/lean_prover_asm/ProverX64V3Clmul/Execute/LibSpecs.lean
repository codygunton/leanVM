module

public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.Budget
public import ProverX64V3Clmul.Execute.Holed
public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The C library's contracts that the executor's compiled functions take (x86-64)

`LibSpecs rt S0`: `malloc`, `calloc`, `realloc`, `free`, `memcpy`, `memmove`, `memset`, with `S0` bytes of stack each.
It says nothing of `rt.budget`: no contract here reads it, so a function's proof that needs a budget takes the
runtime `rt.withBudget S0` (`LibSpecs.seqOk`), and its contract is the one at `rt`.
-/

namespace ProverX64V3Clmul.Execute

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **What the executor's functions take of the C library**, with `S0` bytes of stack each. -/
structure LibSpecs [Host] (rt : Runtime) (S0 : Nat) : Prop where
  malloc : MallocSpec rt S0
  calloc : CallocSpec rt S0
  realloc : ReallocSpec rt S0
  free : FreeSpec rt S0
  memcpy : MemcpySpec rt S0
  memmove : MemmoveSpec rt S0
  memset : MemsetSpec rt S0

end

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- With more stack. -/
theorem LibSpecs.up (h : LibSpecs rt S0) (hS : S0 ≤ S) : LibSpecs rt S :=
  ⟨h.malloc.up hS, h.calloc.up hS, h.realloc.up hS, h.free.up hS, h.memcpy.up hS, h.memmove.up hS, h.memset.up hS⟩

/-- At the runtime that also owns bytes `H` of the hole. -/
theorem LibSpecs.holed (h : LibSpecs rt S0) {H : BitVec 64 → Prop} (hI : ∀ p, H p → InHole p) :
    LibSpecs (rt.holed H) S0 :=
  ⟨h.malloc.holed hI, h.calloc.holed hI, h.realloc.holed hI, h.free.holed hI, h.memcpy.holed, h.memmove.holed, h.memset.holed⟩

/-- **The program's own run**, its calls with `S0` bytes of stack, is one that the functions' proofs take. -/
theorem LibSpecs.seqOk (h : LibSpecs rt S0) : (seqCfg (rt.withBudget S0)).Ok :=
  seq_ok (fun _ hS ↦ h.malloc.up hS) (fun _ hS ↦ h.calloc.up hS) (fun _ hS ↦ h.realloc.up hS)
    (fun _ hS ↦ h.free.up hS) (fun _ hS ↦ h.memcpy.up hS) (fun _ hS ↦ h.memmove.up hS) fun _ hS ↦ h.memset.up hS

end

#guard_axioms LibSpecs.seqOk

end ProverX64V3Clmul.Execute
