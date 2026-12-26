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
  The offset is `0` at the program's entry, for each `tls_index` that the pinned assembly names: the end
  statements' premise `LoaderTls`. `__tls_get_addr`'s GOT slot is `RtPre`'s (`GotSlots`).
- A thread-local access, `leaq …@TLSLD(%rip), %rdi` then `callq __tls_get_addr@PLT` (`tlsPair`):
  RAX plus a thread-local's `@DTPOFF` operand (`tlsOff`) is that thread-local's address in the
  thread (`TlsAccessSpec`). The linker can replace the two instructions by one load of the thread
  pointer; the contract holds for both forms, and says nothing more of RAX. `Contracts` does not take it
  yet: it follows from `__tls_get_addr`'s contract and its `PltJmp` (`tlsAccesses_of_call`).
- `log10` (the C math library): no effect on memory; the result in XMM0 is not stated.
- `__cxa_thread_atexit_impl`: records a thread-local's destructor, in the runtime's memory, to run
  at the thread's exit. `std`'s `thread_local::destructors::linux_like::register`, which the first
  use of a thread-local with a destructor calls (the NTT's scratch, `ScratchAt`), tail-calls it
  through its GOT slot when the slot is not null, as in the pinned link.

None of them says anything about the vector registers beyond what its postcondition states, so a
call keeps none, and the others say nothing about the direction flag.
-/

namespace ProverAsm.Statement

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A local-dynamic `tls_index` at `t`** in `d` (`tlsIndexRegions`): its 16 bytes data memory, not wrapping
around, and its offset word (the second) `0`, so `__tls_get_addr` returns the thread's block itself. -/
abbrev TlsIndexAt (d : DataMem) (t : BitVec 64) : Prop :=
  Mapped d t 16 ∧ NoWrap t 16 ∧ WordAt d (t + 8#64) 8 0

end

end ProverAsm.Statement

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
live blocks are unchanged, and never in the hole (`HoleKept`). -/
def TlsGetAddrSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__tls_get_addr")
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
      m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      HoleKept m m') ∧ m'.df = false)

/-- The constant that the code adds to RAX after a thread-local access, at the operand `d`, a
literal `…@DTPOFF` label of the pinned assembly (`inTaskDtpoffLabel`, `workerIdDtpoffLabel`): the
value the host's labels give `d`. In the pinned assembly it is the thread-local's offset in its
module's block of thread-local storage. A link that replaces the access by a load of the thread
pointer (the local-exec form) makes it the thread-local's offset from the thread pointer, a negative
number. A proof uses it only through `TlsAccessSpec`'s equation. -/
def tlsOff [Kraken.Labels] (d : Label) : BitVec 64 := (Kraken.label! d).toBitVec

/-- **The two directives of a thread-local access** in the pinned assembly, as Kraken's parser reads
them, for the literal `…@TLSLD` label `ld` (`inTaskTlsIndexLabel`, `workerIdTlsIndexLabel`):
`leaq ld(%rip), %rdi` (the `tls_index` of the thread-local's module) then
`callq __tls_get_addr@PLT`. -/
def tlsPair (ld : Label) : List Directive :=
  [.instr (.regular .W64 .W64 (.lea (.low .rdi .W64)
      { base := some .rip, idx := none, disp := .sub (.label ld) .after_current_instruction })),
    .instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))]

/-- **A thread-local access's contract**, through the `…@TLSLD` operand `ld`, on a thread whose
thread-locals are at `tls` (`tls d` is the address, in this thread, of the thread-local whose
`@DTPOFF` operand is `d`; the contract does not state it): from `pc`, the first directive of the
access, with `ld`'s `tls_index` in place (`TlsIndexAt`: read-only data, which the caller's
precondition keeps off the runtime's memory and apart from what the program writes) and off the
access's stack, the machine
inevitably reaches `pc'`, the address after the access, with RSP as it was. The access may use the
`S` bytes below the return address a call pushes, and it may change the runtime's memory, as
`__tls_get_addr` may (`TlsGetAddrSpec`). It keeps the callee-saved registers and the live blocks,
leaves the hole alone (`HoleKept`) and leaves the direction flag clear. RAX is then one value for
every thread-local: RAX plus the operand
`d` (`tlsOff d`) is `tls d`, for every label `d`. The program's own thread-locals are in one module
(all its Rust code is linked into the executable; the C library is a module of its own, bound by the dynamic loader),
so one access serves every one of them: the code keeps RAX and adds
another thread-local's operand to it later (the pinned `worker_main` reads `WORKER_ID`, `IN_TASK`,
`CURRENT` and `ID` through one access). For a label that is no `@DTPOFF` operand the equation only
names `tls d`.

The contract states neither the sign nor the size of `tlsOff d`, nor anything of RAX beyond the
equation. The `tls_index` is the assembly-level host's: there the access reads it, and on a linked ELF
that relaxes the access to the local-exec form, `mov %fs:0, %rax`, the contract holds without reading
it. The other registers and the flags are not stated. -/
def TlsAccessSpec [Host] (rt : Runtime) (S : Nat) (tls : Label → BitVec 64) (ld : Label)
    (pc pc' : Int64) : Prop :=
  ∀ σ m, RtPre rt (S + 8) σ m → m.df = false →
    ProverAsm.Statement.TlsIndexAt m.dmem (Kraken.label! ld).toBitVec →
    (∀ i < 16, ¬ scratchRet m (S + 8) ((Kraken.label! ld).toBitVec + BitVec.ofNat 64 i)) →
    Eventually (step1 Host.exe)
    (fun st ↦ st.pc = pc' ∧ rspOf st.data = rspOf m ∧ st.data.df = false ∧
      (∃ σ', RtPost rt (S + 8) σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live) ∧
      HoleKept m st.data ∧ ∀ d, reg st.data .rax + tlsOff d = tls d) ⟨m, pc⟩

/-- **Every thread-local access of the program meets its contract**: each directive `k` that begins
the two directives of an access (`tlsPair ld`) begins one that meets `TlsAccessSpec` through `ld`, to
the address after the two. -/
def TlsAccesses [Host] (rt : Runtime) (S : Nat) (tls : Label → BitVec 64) : Prop :=
  ∀ k ld, (Host.prog.drop k).take 2 = tlsPair ld →
    TlsAccessSpec rt S tls ld (Host.addrOf k) (Host.addrOf (k + 2))

/-- `log10`'s contract: no effect on memory but the scratch stack. Its result (XMM0) is not
stated. -/
def Log10Spec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "log10") (fun m ↦ StackOk m S) (NoEffectPost S)

/-- `__cxa_thread_atexit_impl(dtor, obj, dso)` (RDI, RSI, RDX)'s contract: it records the
destructor in the runtime's memory (which it may grow), and changes nothing else but the scratch
stack. The record is the runtime's (`σ'.own`), never a block handed to the program, so the live
blocks are unchanged, and the hole is left alone (`HoleKept`), as for `__tls_get_addr`. EAX (`0`,
or an error that `register` ignores) is not stated. -/
def CxaThreadAtexitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "__cxa_thread_atexit_impl") (fun m ↦ RtPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false)

/-! ## The statics of `hashmap_random_keys` -/

/-- The labels of `getrandom::DEVICE`, `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE`. -/
def hrkDevice : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE"
def hrkAvail : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0"
def hrkInsecure : Label :=
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0"

/-- **`hashmap_random_keys`'s statics hold valid values**, for this call and for any next one:
- `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` each a `bool` (`0` or `1`; std starts them at `1`);
- `DEVICE` (a `OnceLock<File>`, 8 bytes: the `Once` word, then a descriptor, an `i32`) either not opened,
  its word `3` (the image's value), or opened by an earlier call, its word `0`. Never the word `1`
  (another thread opening it, outside the sequential view) nor the poisoned `2`. The descriptor's value is
  not constrained, and what it names (a file, a pipe, nothing) is the kernel's state, OUTSIDE the modeled
  memory: no clause here or in `RtPost` says it is `/dev/urandom` or even open. The contract's progress
  assumption (A2) covers every read on it, whatever it names.
`OS_FUNCTIONS` needs no value: the read-failure path compares it with `hrkOsTable`, writes `hrkOsTable` if
it differs, and reads it only after that; it is in `hrkWrites`, as that path can go on to a normal return
(an `EINTR` retried). -/
def RandomStatics [Kraken.Labels] (d : DataMem) : Prop :=
  (∃ b ≤ 1, WordAt d (Kraken.label! hrkAvail).toBitVec 1 b) ∧
    (∃ b ≤ 1, WordAt d (Kraken.label! hrkInsecure).toBitVec 1 b) ∧
    (WordAt d (Kraken.label! hrkDevice).toBitVec 4 3 ∨ WordAt d (Kraken.label! hrkDevice).toBitVec 4 0)

end

end ProverAsm.Runtime
