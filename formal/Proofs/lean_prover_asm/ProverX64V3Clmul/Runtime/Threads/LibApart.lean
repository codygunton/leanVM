module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The C library's entries that the thread model tells apart

`LibApart`: `memcpy` and `memmove` (one class: glibc resolves both to one function, so they may share an address),
`bcmp`, `memset`, `__tls_get_addr` and `syscall` are at distinct addresses, and the allocators (`malloc`, `calloc`,
`realloc`, `posix_memalign`) are apart from the four memory functions. The label table gives each name an address
but not distinct ones, so the thread model's proofs take it as a premise; P.02's certificate proves it from the checked
layout (its `LibAddrs`). `StartApart`: the entries that a worker's start calls (`free`, `__cxa_thread_atexit_impl`,
the pthread calls) and the allocators are pairwise apart and apart from the memory functions, `__tls_get_addr` and
`syscall`, the same kind of premise.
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

/-- The entries that a pool worker's start calls, and the allocator's: `__cxa_thread_atexit_impl`, the five pthread
calls, `free`, `malloc`, `calloc`, `realloc` and `posix_memalign`. -/
def startHeapAddrs [Kraken.Labels] : List Int64 :=
  [Kraken.label! "__cxa_thread_atexit_impl", Kraken.label! "pthread_self", Kraken.label! "pthread_setname_np",
    Kraken.label! "pthread_setspecific", Kraken.label! "pthread_key_delete", Kraken.label! "pthread_key_create",
    Kraken.label! "free", Kraken.label! "malloc", Kraken.label! "calloc", Kraken.label! "realloc",
    Kraken.label! "posix_memalign"]

/-- **The entries that a pool worker's start calls, and the allocator's, are apart**: pairwise, and from the memory
functions, `__tls_get_addr` and `syscall`. -/
def StartApart [Kraken.Labels] : Prop :=
  startHeapAddrs.Nodup ∧ ∀ a ∈ startHeapAddrs,
    a ∉ [Kraken.label! "memcpy", Kraken.label! "memmove", Kraken.label! "memset", Kraken.label! "bcmp",
      Kraken.label! "__tls_get_addr@PLT", Kraken.label! "syscall"]

end

end ProverAsm.Threads
