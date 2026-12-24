module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Tls
public import Bridge.ProverAsm.Statement.Runtime.Once

/-!
# The runtime's contracts, together

`Contracts rt S tb cell off` is the hypothesis that the prover's end theorem takes about the code
its proofs do not cover, for the runtime `rt` (the C library), a stack budget of `S` bytes for each
callee, and the dispatcher thread's base of thread-local storage `tb`, whose `WORKER_ID` word is
at `cell`; `off` is the `@DTPOFF` of the NTT's `SCRATCH` in every thread's block. The base is the
value RAX holds after a thread-local access (`TlsAccessSpec`): a thread-local is at `tb` plus its
`@DTPOFF` operand (`tlsOff`). The contracts do not state where the block lies around `tb`:

- the C library's memory functions: `memcpy`, `memmove`, `memset`, `bcmp`;
- the allocator: `malloc`, `calloc`, `realloc`, `posix_memalign`, `free`;
- a futex wake by `syscall`, the program's thread-local accesses (`TlsAccesses`), `log10`, the
  registration of a thread-local's destructor, `__cxa_thread_atexit_impl`, and std's
  `hashmap_random_keys` (the kernel's randomness, nothing assumed of its values; its source
  assumed not to fail);
- the thread pool: its setup (`TOPOLOGY`, `POOL`) and its dispatch (`drain`);
- std's `Once::call`, for a closure meeting its own contract (`OnceCallSpec`).

`RuntimeContracts rt S Sw tb cell off` is what the end statements take: `Contracts` at the budget
`S`, `drain`'s contract at every budget from `S` to `Sw`, the stack a worker thread gives a job,
and `Once::call`'s at every budget. A dispatch's jobs run on the workers' own stacks, so `drain`'s
contract holds only up to `Sw`; `Once::call` runs the closure on its caller's stack, whose
`S + onceFrame` bytes its precondition asks for, so its contract holds at every budget. The other
contracts hold at every budget above `S` from their instance at `S`: their preconditions ask more and
their postconditions allow more as the budget grows.

The panic and abort entries need no contract: the end theorem's runs may end at one
(`SpecOrStop`), and such a run fails. So no thread is panicking in a run that returns (`NoPanic`,
part of `PoolAt`), and `panic_count::is_zero_slow_path`, which a mutex guard calls only when a
thread is, is never reached. `tracing` needs none in the pinned prover: its assembly has no
dispatcher code, every span it creates is `Span::none()`, and the drop of such a span calls nothing.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **The runtime's contracts.** -/
def Contracts [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  MemcpySpec S ∧ MemmoveSpec S ∧ MemsetSpec S ∧ BcmpSpec S ∧
    MallocSpec rt S ∧ CallocSpec rt S ∧ ReallocSpec rt S ∧ PosixMemalignSpec rt S ∧
    FreeSpec rt S ∧
    FutexWakeSpec S ∧ TlsAccesses rt S (fun d ↦ tb + tlsOff d) ∧ Log10Spec S ∧
    CxaThreadAtexitSpec rt S ∧
    TopologyInitSpec rt S tb ∧ PoolInitSpec rt S off ∧ DrainSpec rt S cell off ∧ OnceCallSpec rt S ∧
    HashmapRandomKeysSpec rt S

/-- **The runtime's contracts at the end statements**: `Contracts` at the budget `S`, `drain`'s at
every budget from `S` to the workers' `Sw`, and `Once::call`'s at every budget. -/
def RuntimeContracts [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) :
    Prop :=
  Contracts rt S tb cell off ∧ (∀ S', S ≤ S' → S' ≤ Sw → DrainSpec rt S' cell off) ∧
    ∀ S', OnceCallSpec rt S'

end

end ProverAsm.Runtime
