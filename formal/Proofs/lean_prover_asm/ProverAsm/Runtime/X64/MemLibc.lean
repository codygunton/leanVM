module

public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The contracts of a function that uses memory only

`MemLibc rt S`: what a function needs of the runtime that allocates, copies and frees, and runs `Once::call`, but dispatches nothing to the thread pool. `MemLibc.of_contracts`: the end statements' `RuntimeContracts` have it.

It is a part of its own, as it can be had where the whole is not: at the host at which the cause of a failure is found (`Runtime/X64/Cause`), nothing is known of the pool's setups.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The C library's functions on memory, and `Once::call`**, with `S` bytes of stack. -/
structure MemLibc [Host] (rt : Runtime) (S : Nat) : Prop where
  memcpy : MemcpySpec rt S
  memmove : MemmoveSpec rt S
  memset : MemsetSpec rt S
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  realloc : ReallocSpec rt S
  memalign : PosixMemalignSpec rt S
  free : FreeSpec rt S
  once : ∀ S', OnceCallSpec rt S'

end

public section

/-- The end statements' contracts have these. -/
theorem MemLibc.of_contracts [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} (h : RuntimeContracts rt S Sw tb cell off) : MemLibc rt S :=
  have ⟨⟨_, _, h1, h2, h3, _, h4, h5, h6, h7, h8, _⟩, _, h9⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.MemLibc.of_contracts
