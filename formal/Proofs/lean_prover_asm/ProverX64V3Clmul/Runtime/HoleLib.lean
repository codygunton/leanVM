module

public import ProverAsm.Runtime.X64.LoneClaim
public import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Runtime.X64.BcmpDf
import ProverAsm.Heavy

/-!
# The contracts that a claim run alone uses

- `loneLib_of_contracts`: `LoneLib` from the runtime's contracts at its budget, where every step of the host keeps the direction flag.
- `loneLib_hole`: `LoneLib` for the runtime that owns the hole.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {tb cell : BitVec 64} {off : Nat}

theorem loneLib_of_contracts (hk : DfKept) (h : Contracts rt rt.budget tb cell off) : LoneLib rt tb := by
  have hm : MemSpecs rt.budget := .of_contracts h (.of_kept hk h.2.2.2.2.2.1)
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10, h11, -, h13, h14, -, h16, -⟩ := h
  exact ⟨hm, h14, h13, h16, h10, h7, h8, h11, h9⟩

theorem loneLib_hole {d0 : DataMem} (h : LoneLib rt tb) : LoneLib (holeRt rt d0) tb :=
  ⟨h.mem, h.plt, tls_get_addr_hole h.tls, cxa_thread_atexit_hole h.cxa, posix_memalign_hole h.memalign, malloc_hole h.malloc, calloc_hole h.calloc,
    free_hole h.free, realloc_hole h.realloc⟩

end

#guard_axioms loneLib_of_contracts
#guard_axioms loneLib_hole

end ProverX64V3Clmul.Runtime
