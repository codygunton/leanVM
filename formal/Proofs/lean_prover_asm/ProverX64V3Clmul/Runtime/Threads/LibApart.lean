module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The C library's entries that the thread model tells apart

`LibApart`: `memcpy` and `memmove` (one class: glibc resolves both to one function, so they may share an address),
`bcmp`, `memset`, `__tls_get_addr` and `syscall` are at distinct addresses, and the allocators (`malloc`, `calloc`,
`realloc`, `posix_memalign`) are apart from the four memory functions. The label table gives each name an address
but not distinct ones, so the thread model's proofs take it as a premise; P.02's certificate proves it from the checked
layout (its `LibAddrs`).
-/

namespace ProverAsm.Threads

@[expose] public section

/-- **The C library's entries that the thread model tells apart are apart**: `memcpy`, `bcmp`, `memset`,
`__tls_get_addr` and `syscall` pairwise, and `memmove`, which may share `memcpy`'s address, from the other four; the
allocators from `memcpy`, `memmove`, `memset` and `bcmp`. -/
def LibApart [Kraken.Labels] : Prop :=
  [Kraken.label! "memcpy", Kraken.label! "bcmp", Kraken.label! "memset", Kraken.label! "__tls_get_addr@PLT",
    Kraken.label! "syscall"].Nodup ∧
  Kraken.label! "memmove" ∉ [Kraken.label! "bcmp", Kraken.label! "memset", Kraken.label! "__tls_get_addr@PLT",
    Kraken.label! "syscall"] ∧
  ∀ a ∈ [Kraken.label! "malloc", Kraken.label! "calloc", Kraken.label! "realloc", Kraken.label! "posix_memalign"],
    a ∉ [Kraken.label! "memcpy", Kraken.label! "memmove", Kraken.label! "memset", Kraken.label! "bcmp"]

end

end ProverAsm.Threads
