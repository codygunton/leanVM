module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Runtime.X64.Topology.Out
public import ProverAsm.Runtime.X64.CallRule

/-!
# What `TOPOLOGY`'s setup takes of the C library and the kernel

`parallel::topology::perf_cores` and its callees are code of the pinned prover, proved in this directory. What no proof
about that code can give is stated here, one definition per external function. None is an axiom: each is a hypothesis of the setup's proof, and none is
proved here of a real library. `getrandom`, `syscall` number `318` and `__errno_location` are in `Hrk/Contract.lean`.

**The calls** (`TopoLibc`, `IoLibc`): each has its postcondition if it returns, in each execution (`OnRuns`), and writes only its buffer. It is not said that a call returns, nor how often a
result may ask for the same call again (`EINTR`): both are ends of the setup (`TopologyInitEnd.request`). `sysconf`'s result, the thread count where `sched_getaffinity` fails, is any word. Nothing
is said of the files' content.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-! ## The calls -/

/-- The return of a call that std does not repeat, with the write set `G`. -/
def OncePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  (∃ σ', RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false

/-- A string of the caller's at `a` that ends in a zero byte. -/
def CStrAt (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) : Prop :=
  ∃ n, CallerBytes σ S m a (n + 1) ∧ m.dmem.get? (a + BitVec.ofNat 64 n) = some 0

/-- **`sched_getaffinity(pid, size, mask)`** (EDI, RSI, RDX): writes at most the `size` bytes of the mask. EAX is any
value. -/
def SchedGetaffinitySpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "sched_getaffinity"
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdx) (reg m .rsi).toNat ∧
      GotApart (reg m .rdx) (reg m .rsi).toNat)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rdx) (reg m .rsi).toNat) m m')

/-- **`sysconf(_SC_NPROCESSORS_ONLN)`** (EDI `84`): any result. -/
def SysconfSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "sysconf" (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 84)
    (fun m m' ↦ OncePost rt S σ (fun _ ↦ False) m m')

/-- **`lseek64(fd, offset, whence)`**: any result. -/
def Lseek64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "lseek64" (CallPre rt S σ) (OncePost rt S σ fun _ ↦ False)

/-- **`close(fd)`**: any result. -/
def CloseSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "close" (CallPre rt S σ) (OncePost rt S σ fun _ ↦ False)

/-- **`fstat64(fd, buf)`** (EDI, RSI): writes at most the 144 bytes of a `struct stat64`. -/
def Fstat64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "fstat64"
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rsi) 144 ∧ GotApart (reg m .rsi) 144)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rsi) 144) m m')

/-- **`stat64(path, buf)`** (RDI, RSI): writes at most the 144 bytes of a `struct stat64`. -/
def Stat64Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, CallSpec OnRuns "stat64"
    (fun m ↦ CallPre rt S σ m ∧ CStrAt σ S m (reg m .rdi) ∧ CallerBytes σ S m (reg m .rsi) 144 ∧
      GotApart (reg m .rsi) 144)
    (fun m m' ↦ OncePost rt S σ (InRange (reg m .rsi) 144) m m')

/-- The path at `p` and the buffer at `b` of a `statx`: a string and 256 bytes, or both null (std's test whether the
kernel has the call). -/
def StatxArgs [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (p b : BitVec 64) : Prop :=
  (CStrAt σ S m p ∧ CallerBytes σ S m b 256 ∧ GotApart b 256) ∨ (p = 0 ∧ b = 0)

/-- **`statx(fd, path, flags, mask, buf)`** (EDI, RSI, EDX, ECX, R8): writes at most the 256 bytes of a `struct statx`,
and nothing for a null buffer. It is a weak symbol: the contract speaks only of a C library that has the function, whose
address is then not `0` and is in the GOT slot (`Linked`, as for `getrandom`). `errno`, 4 bytes at `e`, stays data memory: std
calls the function twice with one answer of `__errno_location`. -/
def StatxSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, CallSpec OnRuns "statx"
    (fun m ↦ Linked m "statx" ∧ CallPre rt S σ m ∧ StatxArgs σ S m (reg m .rsi) (reg m .r8))
    (fun m m' ↦ OncePost rt S σ (fun p ↦ reg m .r8 ≠ 0 ∧ InRange (reg m .r8) 256 p) m m' ∧ (Mapped m.dmem e 4 → Mapped m'.dmem e 4))

/-- **`syscall(SYS_statx, fd, path, flags, mask, buf)`** (RDI `332`, RSI, RDX, RCX, R8, R9): the same, for a C library
without `statx`. -/
def StatxSyscallSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, CallSpec OnRuns "syscall"
    (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 332 ∧ StatxArgs σ S m (reg m .rdx) (reg m .r9))
    (fun m m' ↦ OncePost rt S σ (fun p ↦ reg m .r9 ≠ 0 ∧ InRange (reg m .r9) 256 p) m m' ∧ (Mapped m.dmem e 4 → Mapped m'.dmem e 4))

/-- **`read(fd, buf, len)`** (EDI, RSI, RDX), for a nonempty buffer and any descriptor: a file, a pipe or none. It is the contract
`ReadSpec` of `hashmap_random_keys` at every length. -/
def ReadAnySpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, CallSpec OnRuns "read"
    (fun m ↦ CallPre rt S σ m ∧ 0 < (reg m .rdx).toNat ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPostWith rt (fun _ _ _ _ ↦ True) S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧
      CountOk (reg m .rdx).toNat m')

/-- **`open64(path, flags, mode)`** (RDI, ESI, EDX): the path a string of the caller's that ends in a zero byte. The call
writes nothing of the caller's. EAX is `-1` or a descriptor, any other value. It is `Open64Spec` for every path. -/
def OpenAnySpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, CallSpec OnRuns "open64"
    (fun m ↦ CallPre rt S σ m ∧ ∃ n, CallerBytes σ S m (reg m .rdi) (n + 1) ∧
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 n) = some 0)
    (fun m m' ↦ IoPostWith rt (fun _ _ _ _ ↦ True) S σ (fun _ ↦ False)
      (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m')

/-- What opening and reading a file takes of the C library, `errno` at `e`. -/
structure IoLibc [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop where
  errno : ErrnoLocationSpec rt S e
  read : ReadAnySpec rt S e
  open64 : OpenAnySpec rt S e

/-- What the setup takes of the C library and the kernel, besides `HrkLibc`. -/
structure TopoLibc [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop where
  affinity : SchedGetaffinitySpec rt S
  sysconf : SysconfSpec rt S
  lseek64 : Lseek64Spec rt S
  close : CloseSpec rt S
  fstat64 : Fstat64Spec rt S
  stat64 : Stat64Spec rt S
  statx : StatxSpec rt S e
  statxSys : StatxSyscallSpec rt S e

end

end ProverAsm.Runtime.Topo
