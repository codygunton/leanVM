module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The C library's and the loader's contracts

The prover calls these C functions through their global offset table (GOT) slots (`callq
*memcpy@GOTPCREL(%rip)`, `GotAt` in `Elf/X64/Spec/Got.lean`) or their procedure linkage table
entries. Each contract is a `Spec` at the function's label, with a stack budget of `S` bytes below
RSP that the function may overwrite (`UpToScratch`). `memcpy`, `memmove`, `memset`, the futex wake
and `__tls_get_addr` take and leave the direction flag clear (`m.df = false`), as the System V ABI
requires at a call and a return:

- `memcpy`, `memset`: the signature verifiers' contracts (`MemcpyPre`, `MemcpyPost`, `MemsetPre`,
  `MemsetPost` of `Elf/X64/Spec/Mem.lean`), with the scratch stack.
- `memmove`: as `memcpy`, with the source and the destination allowed to overlap.
- `bcmp`: the low 32 bits of RAX are `0` exactly when the two byte strings are equal.
- `syscall` with `SYS_futex` (`202`) and a wake operation: no effect on memory. The thread pool's
  dispatch wakes a parked worker so.
- `__tls_get_addr`: RAX is the thread's block of thread-local storage plus the offset in the
  `tls_index` at RDI. The first call on a thread may allocate the block, in the runtime's memory.
- `log10` (the C math library): no effect on memory; the result in XMM0 is not stated.
- `__cxa_thread_atexit_impl`: records a thread-local's destructor, in the runtime's memory, to run
  at the thread's exit. `std`'s `thread_local::destructors::linux_like::register`, which the first
  use of a thread-local with a destructor calls (the NTT's scratch, `ScratchAt`), tail-calls it
  through its GOT slot when the slot is not null, as in the pinned link.

Two contracts are at `std` functions of the pinned assembly rather than the C library's, as
`TOPOLOGY`'s setup is (`Runtime/Pool.lean`): the code under them reads the host, which the proofs do
not model.

- `std::env::var`'s out-of-line part, `var::inner`: a name of `absentVars` is absent from the
  process environment, so it returns `Err(VarError::NotPresent)`. This is an assumption on the
  environment the prover runs in: `DBG_PROF` unset, so `execute_once` takes no profile.
- `std::sys::random::linux::hashmap_random_keys`: some keys (not stated), with effects only in the
  runtime's memory (`getrandom`, or `/dev/urandom` behind a `OnceLock<File>`), or a stop when the
  host has no randomness. `RandomState::new` calls it for a thread's first hash map.

None of them says anything about the vector registers beyond what its postcondition states, so a
call keeps none, and the others say nothing about the direction flag.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `memcpy`'s contract with the scratch stack. -/
def MemcpySpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ m.df = false)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- `memset`'s contract with the scratch stack. -/
def MemsetSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "memset") (fun m ↦ MemsetPre m ∧ StackOk m S ∧ m.df = false)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

/-- `memmove(dest, src, n)`'s precondition (RDI, RSI, RDX): the stack, the two byte strings data
memory that does not wrap around, and the destination apart from the return address. The two may
overlap. -/
def MemmovePre (S : Nat) (m : MachineData) : Prop :=
  let d := reg m .rdi; let s := reg m .rsi; let n := (reg m .rdx).toNat
  StackOk m S ∧ Mapped m.dmem d n ∧ Mapped m.dmem s n ∧ NoWrap d n ∧ NoWrap s n ∧
    Apart d n (rspOf m) 8

/-- `memmove`'s postcondition: RAX is the destination, which holds the `n` bytes that were at the
source; every other byte is as it was; the callee-saved registers are kept. -/
def MemmovePost (m m' : MachineData) : Prop :=
  let d := reg m .rdi; let s := reg m .rsi; let n := (reg m .rdx).toNat
  reg m' .rax = d ∧ BytesAt m'.dmem d (bytesOf m.dmem s n) ∧
    SameOutside m.dmem m'.dmem (InRange d n) ∧ Saved m m'

/-- `memmove`'s contract with the scratch stack. -/
def MemmoveSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "memmove") (fun m ↦ MemmovePre S m ∧ m.df = false)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false)

/-- `bcmp(a, b, n)`'s precondition (RDI, RSI, RDX): the stack, and the two byte strings data memory
that does not wrap around. -/
def BcmpPre (S : Nat) (m : MachineData) : Prop :=
  let a := reg m .rdi; let b := reg m .rsi; let n := (reg m .rdx).toNat
  StackOk m S ∧ Mapped m.dmem a n ∧ Mapped m.dmem b n ∧ NoWrap a n ∧ NoWrap b n

/-- `bcmp`'s postcondition: EAX (the `int` result) is `0` exactly when the two byte strings are
equal; memory is as it was but for the scratch stack; the callee-saved registers are kept. -/
def BcmpPost (S : Nat) (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let b := reg m .rsi; let n := (reg m .rdx).toNat
  ((reg m' .rax).setWidth 32 = 0 ↔ bytesOf m.dmem a n = bytesOf m.dmem b n) ∧
    SameOutside m.dmem m'.dmem (scratch m S) ∧ Saved m m'

/-- `bcmp`'s contract. -/
def BcmpSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "bcmp") (BcmpPre S) (BcmpPost S)

/-- A wake on a futex, `syscall(SYS_futex, addr, op, n)` (RDI, RSI, RDX, RCX) with `op` a wake,
`FUTEX_WAKE` (`1`) with or without `FUTEX_PRIVATE_FLAG` (`128`). -/
def FutexWakePre (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ (reg m .rdi).toNat = 202 ∧ ((reg m .rdx).toNat = 1 ∨ (reg m .rdx).toNat = 129)

/-- A futex wake has no effect on memory but the scratch stack, and keeps the callee-saved
registers. RAX (the count of woken threads, or an error) is not stated. -/
def NoEffectPost (S : Nat) (m m' : MachineData) : Prop :=
  SameOutside m.dmem m'.dmem (scratch m S) ∧ Saved m m'

/-- `syscall`'s contract on a futex wake. -/
def FutexWakeSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ m.df = false)
    (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

/-- `__tls_get_addr`'s contract on a thread whose block of thread-local storage is at `tb`: RDI
points to a `tls_index` (a module id and an offset, 8 bytes each) that does not wrap around; RAX is
`tb` plus the offset. The call may allocate the block on the thread's first access, in the
runtime's memory: it becomes the runtime's (`σ'.own`), never a block handed to the program, so the
live blocks are unchanged. -/
def TlsGetAddrSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__tls_get_addr")
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
      m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)) ∧ m'.df = false)

/-- `log10`'s contract: no effect on memory but the scratch stack. Its result (XMM0) is not
stated. -/
def Log10Spec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "log10") (fun m ↦ StackOk m S) (NoEffectPost S)

/-- The label of `std::env::var::inner(out, key, len)`, the out-of-line part of `std::env::var` that
`execute_once` calls for `DBG_PROF` and `DBG_PROF_DUMP`. -/
def envVarLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std3env3var5inner"

/-- The names that the end theorem assumes absent from the process environment: `DBG_PROF` (its
UTF-8 bytes), which turns on `execute_once`'s profile. -/
def absentVars : List (List UInt8) := [[68, 66, 71, 95, 80, 82, 79, 70]]

/-- `var::inner(out, key, len)`'s precondition (RDI, RSI, RDX): the stack, a key of `absentVars`
in data memory that does not wrap around, and the 24 bytes of the result at `out` data memory that
does not wrap around, apart from the runtime's memory, the stack (`scratchRet`) and the runtime's
GOT slots. -/
def GetEnvPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi; let key := reg m .rsi; let n := (reg m .rdx).toNat
  RtPre rt S σ m ∧ Mapped m.dmem key n ∧ NoWrap key n ∧ bytesOf m.dmem key n ∈ absentVars ∧
    Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    (∀ i < 24, ¬ σ.own (out + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (out + BitVec.ofNat 64 i)) ∧
    GotApart out 24 ∧ m.df = false

/-- `var::inner`'s postcondition on an absent name: the result at `out` is `Err(NotPresent)` in
the pinned layout (its first word `1`, the error's word `2 ^ 64 - 1`, the niche of `NotPresent`);
memory changes only where `RtPost` allows, the result's bytes included, which the runtime does not
own after the call; no block is handed out or taken back. -/
def GetEnvPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  (∃ σ', RtPost rt S σ σ' (InRange out 24) m m' ∧ σ'.live = σ.live ∧
    (∀ i < 24, ¬ σ'.own (out + BitVec.ofNat 64 i)) ∧
    WordAt m'.dmem out 8 1 ∧ WordAt m'.dmem (out + 8#64) 8 (2 ^ 64 - 1)) ∧ m'.df = false

/-- **`std::env::var` of an absent name**: `var::inner` returns `Err(NotPresent)` for every name of
`absentVars`. Trusted: the process environment holds no such name. -/
def GetEnvSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! envVarLabel) (GetEnvPre rt S σ) (GetEnvPost rt S σ)

/-- The label of `std::sys::random::linux::hashmap_random_keys`, which `RandomState::new` calls on
a thread's first hash map. -/
def randomKeysLabel : Label :=
  "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"

/-- **The hash map's random keys**: `hashmap_random_keys` returns some keys (RAX and RDX, not
stated), with effects only in the runtime's memory and on the scratch stack, no block handed out
or taken back; or it stops (the host has no randomness). Trusted: it covers `getrandom` and the
`OnceLock<File>` of `/dev/urandom`. -/
def RandomKeysSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! randomKeysLabel) (fun m ↦ RtPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∧ m'.df = false)

/-- `__cxa_thread_atexit_impl(dtor, obj, dso)` (RDI, RSI, RDX)'s contract: it records the
destructor in the runtime's memory (which it may grow), and changes nothing else but the scratch
stack. EAX (`0`, or an error that `register` ignores) is not stated. -/
def CxaThreadAtexitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "__cxa_thread_atexit_impl") (fun m ↦ RtPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ KeepsLive σ σ') ∧ m'.df = false)

end

end ProverAsm.Runtime
