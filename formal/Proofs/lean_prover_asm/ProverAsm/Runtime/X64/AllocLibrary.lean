module

public import Bridge.ProverAsm.Statement.Runtime

/-!
# The contracts that code which only allocates asks for

`AllocLibrary rt S`: the C library's functions on memory and `Once::call`, a part of `RuntimeContracts` (`RuntimeContracts.alloc`). The proofs of `start` and of what it calls take this part. So they also hold where no contract of
`TOPOLOGY`'s or `POOL`'s setup does.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **The functions on memory and `Once::call`**, with `S` bytes of stack for the first. -/
public structure AllocLibrary [Host] (rt : Runtime) (S : Nat) : Prop where
  memcpy : MemcpySpec S
  memmove : MemmoveSpec S
  memset : MemsetSpec S
  malloc : MallocSpec rt S
  calloc : CallocSpec rt S
  realloc : ReallocSpec rt S
  memalign : PosixMemalignSpec rt S
  free : FreeSpec rt S
  once : ∀ S', OnceCallSpec rt S'

/-- They are among the runtime's contracts. -/
public theorem RuntimeContracts.alloc [Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} (h : RuntimeContracts rt S Sw tb cell off) : AllocLibrary rt S :=
  let ⟨⟨_, _, a1, a2, a3, _, a4, a5, a6, a7, a8, _⟩, _, a9⟩ := h
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

end ProverAsm.Runtime
