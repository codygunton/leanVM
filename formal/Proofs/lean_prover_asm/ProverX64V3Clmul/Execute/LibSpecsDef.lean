module

public import ProverX64V3Clmul.Execute.Holed
public import ProverAsm.Runtime.ClaimAlloc
public import Bridge.ProverAsm.Statement.Prove
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame

/-!
# Part of `LibSpecs` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.LibSpecs`:
`holed`, `LibSpecs`.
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
  memcpy : MemcpySpec S0
  memmove : MemmoveSpec S0
  memset : MemsetSpec S0

end

public section

variable [Host] {rt : Runtime} {S0 S : Nat}

/-- At the runtime that also owns bytes `H` of the hole. -/
theorem LibSpecs.holed (h : LibSpecs rt S0) {H : BitVec 64 → Prop} (hI : ∀ p, H p → InHole p) :
    LibSpecs (rt.holed H) S0 :=
  ⟨h.malloc.holed hI, h.calloc.holed hI, h.realloc.holed hI, h.free.holed hI, h.memcpy, h.memmove, h.memset⟩

end

end ProverX64V3Clmul.Execute
