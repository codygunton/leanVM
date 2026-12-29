module

public import ProverAsm.Runtime.SharedAlloc
public import ProverAsm.Runtime.SharedRealloc
public import ProverAsm.Runtime.X64.AllocLone
import ProverAsm.Heavy

/-!
# `AllocLib` at the runtime that owns the shared memory

As in `SharedAlloc.lean`: the library's contracts at `rt` give the same ones at `plainRt rt Sh`, for every shared memory `Sh`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {rt : Runtime}

/-- **The library that a dispatch or a table takes**, for every shared memory. -/
theorem AllocLib.plain {tb : BitVec 64} (L : AllocLib rt tb) (Sh : Shared) : AllocLib (plainRt rt Sh) tb where
  mem := L.mem
  plt := L.plt
  tls := L.tls.plain Sh
  malloc := L.malloc.plain Sh
  calloc := L.calloc.plain Sh
  free := L.free.shared Sh _ _
  realloc := L.realloc.plain Sh

end

#guard_axioms AllocLib.plain

end ProverAsm.Runtime
