module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The C library's entries that the thread model tells apart

`LibApart`: `memcpy` and `memmove` (one class: glibc resolves both to one function, so they may share an address),
`bcmp`, `memset`, `__tls_get_addr` and `syscall` are at distinct addresses. The label table gives each name an
address but not distinct ones, so the thread model's proofs take it as a premise; P.02's certificate proves it from
the checked layout (its `LibAddrs`).

`AllocEntries`: the entries of the allocator that the program is linked with, by name; the current pin's are
`glibcAlloc`. The allocator's contracts (`AllocCalls`) take them as a parameter, as its names change with the pin.

`StartApart A`: the entries that a worker's start calls (`__cxa_thread_atexit_impl`, the pthread calls,
`__errno_location`) and the allocator's (`A`) are pairwise apart and apart from the memory functions,
`__tls_get_addr` and `syscall`, the same kind of premise.
-/

namespace ProverAsm.Threads

@[expose] public section

/-- **The C library's entries that the thread model tells apart are apart**: `memcpy`, `bcmp`, `memset`,
`__tls_get_addr` and `syscall` pairwise, and `memmove`, which may share `memcpy`'s address, from the other four. -/
def LibApart [Kraken.Labels] : Prop :=
  [Kraken.label! "memcpy", Kraken.label! "bcmp", Kraken.label! "memset", Kraken.label! "__tls_get_addr@PLT",
    Kraken.label! "syscall"].Nodup ∧
  Kraken.label! "memmove" ∉ [Kraken.label! "bcmp", Kraken.label! "memset", Kraken.label! "__tls_get_addr@PLT",
    Kraken.label! "syscall"]

open NativeRustcX64 in
/-- **The allocator's entries**, by name: those of the allocator that the program is linked with, at which it
allocates (`malloc`, `calloc`, `realloc`, `posix_memalign`) and frees (`free`). Each is trusted to meet its C
contract (`AllocCalls`), whatever its name. -/
structure AllocEntries where
  malloc : Label
  calloc : Label
  realloc : Label
  posixMemalign : Label
  free : Label

/-- **The current pin's allocator**: glibc's `malloc`, `calloc`, `realloc`, `posix_memalign` and `free`. -/
def glibcAlloc : AllocEntries := ⟨"malloc", "calloc", "realloc", "posix_memalign", "free"⟩

/-- The entries that a pool worker's start calls, and the allocator's `A`: `__cxa_thread_atexit_impl`, the five
pthread calls, `__errno_location`, then `A`'s `free`, `malloc`, `calloc`, `realloc` and `posix_memalign`. -/
def startHeapAddrs [Kraken.Labels] (A : AllocEntries) : List Int64 :=
  [Kraken.label! "__cxa_thread_atexit_impl", Kraken.label! "pthread_self", Kraken.label! "pthread_setname_np",
    Kraken.label! "pthread_setspecific", Kraken.label! "pthread_key_delete", Kraken.label! "pthread_key_create",
    Kraken.label! "__errno_location", Kraken.label! A.free, Kraken.label! A.malloc, Kraken.label! A.calloc,
    Kraken.label! A.realloc, Kraken.label! A.posixMemalign]

/-- **The entries that a pool worker's start calls, and the allocator's, are apart**: pairwise, and from the memory
functions, `__tls_get_addr` and `syscall`. -/
def StartApart [Kraken.Labels] (A : AllocEntries) : Prop :=
  (startHeapAddrs A).Nodup ∧ ∀ a ∈ startHeapAddrs A,
    a ∉ [Kraken.label! "memcpy", Kraken.label! "memmove", Kraken.label! "memset", Kraken.label! "bcmp",
      Kraken.label! "__tls_get_addr@PLT", Kraken.label! "syscall"]

end

end ProverAsm.Threads
