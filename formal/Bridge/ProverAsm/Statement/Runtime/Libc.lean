module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The C library's and the loader's contracts

The prover calls these C functions through their global offset table (GOT) slots (`callq
*memcpy@GOTPCREL(%rip)`, `GotAt` in `Elf/X64/Spec/Got.lean`) or their procedure linkage table
entries. Each contract is a `Spec` at the function's label, with a stack budget of `S` bytes below
RSP that the function may overwrite (`UpToScratch`). All but `bcmp` and `log10` are entered by the calling rule (`CallRule`)
and say that they leave the direction flag clear:

- `memcpy`, `memset`: the signature verifiers' contracts (`MemcpyPre`, `MemcpyPost`, `MemsetPre`,
  `MemsetPost` of `Elf/X64/Spec/Mem.lean`), with the scratch stack.
- `memmove`: as `memcpy`, with the source and the destination allowed to overlap.
- `bcmp`: the low 32 bits of RAX are `0` exactly when the two byte strings are equal.
- `syscall` with `SYS_futex` (`202`) and a wake operation on an aligned word of data memory: no effect on memory. The thread pool's
  dispatch wakes a parked worker so.
- `__tls_get_addr`: RAX is the thread's block of thread-local storage plus the offset in the
  `tls_index` at RDI. The first call on a thread may allocate the block, in the runtime's memory.
- `log10` (the C math library), for an argument that is not zero and whose sign bit is clear: no effect on memory; the result in XMM0 is not stated.
- `__cxa_thread_atexit_impl`: records a thread-local's destructor, in the runtime's memory, to run
  at the thread's exit. `std`'s `thread_local::destructors::linux_like::register`, which the first
  use of a thread-local with a destructor calls (the NTT's scratch, `ScratchAt`), tail-calls it
  through its GOT slot when the slot is not null, as in the pinned link.

None of them says anything about the vector registers beyond what its postcondition states, so a
call keeps none.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- What a call of `memcpy`, `memmove` or `memset` at `m` may write, with `S` bytes of stack: the destination (RDI, RDX bytes), and the call's stack; and the return address. -/
def CopyMem (S : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratchRet m S p

/-- `memcpy`'s contract with the scratch stack. -/
def MemcpySpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  Spec (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- `memset`'s contract with the scratch stack. -/
def MemsetSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  Spec (Kraken.label! "memset") (fun m ↦ MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m)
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
def MemmoveSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  Spec (Kraken.label! "memmove") (fun m ↦ MemmovePre S m ∧ DataRule rt (CopyMem S m) m)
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
  Spec (Kraken.label! "bcmp") (fun m ↦ BcmpPre S m ∧ CallRule m) (BcmpPost S)

/-- A wake on a futex, `syscall(SYS_futex, addr, op, n)` (RDI, RSI, RDX, RCX) with `op` a private wake,
`FUTEX_WAKE` (`1`) with `FUTEX_PRIVATE_FLAG` (`128`), as every wake of the pinned code. The word at `addr` is data memory at a multiple of `4`: at another address the kernel refuses the call, and
then `syscall` writes `errno`. The 8 bytes above the return address are data memory: `syscall` loads its seventh argument from there, whether the call has one or not. -/
def FutexWakePre (S : Nat) (m : MachineData) : Prop :=
  StackOk m S ∧ (reg m .rdi).toNat = 202 ∧ (reg m .rdx).toNat = 129 ∧
    Mapped m.dmem (reg m .rsi) 4 ∧ (reg m .rsi).toNat % 4 = 0 ∧ Mapped m.dmem (rspOf m + 8#64) 8

/-- A futex wake has no effect on memory but the scratch stack, and keeps the callee-saved
registers. RAX (the count of woken threads) is not stated. -/
def NoEffectPost (S : Nat) (m m' : MachineData) : Prop :=
  SameOutside m.dmem m'.dmem (scratch m S) ∧ Saved m m'

/-- `syscall`'s contract on a futex wake. -/
def FutexWakeSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m)
    (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

/-- `__tls_get_addr`'s contract on a thread whose block of thread-local storage is at `tb`: RDI
points to a `tls_index` (a module id and an offset, 8 bytes each) that does not wrap around; RAX is
`tb` plus the offset. The call may allocate the block on the thread's first access, in the
runtime's memory: it becomes the runtime's (`σ'.own`), never a block handed to the program, so the
live blocks are unchanged, and never in the hole (`HoleKept`). -/
def TlsGetAddrSpec [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__tls_get_addr")
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
      CallRule m)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      HoleKept m m') ∧ m'.df = false)

/-- `log10`'s contract: no effect on memory but the scratch stack. Its result (XMM0) is not
stated. The argument, the low 64 bits of XMM0, is not zero and has a clear sign bit: for zero or a negative number `log10` can report an error, and so write
`errno`. It reads constants of `libm`, so the library's fixed bytes are in place, off the call's stack (`Runtime.DataOk`). -/
def Log10Spec [Host] (rt : Runtime) (S : Nat) : Prop :=
  Spec (Kraken.label! "log10")
    (fun m ↦ StackOk m S ∧ CallRule m ∧ 0 < m.zmms.zmm0.toNat % 2 ^ 64 ∧ m.zmms.zmm0.toNat % 2 ^ 64 < 2 ^ 63 ∧ rt.DataOk (scratchRet m S) m.dmem) (NoEffectPost S)

/-- The word of the image's writable data that holds `__dso_handle`. `std`'s `register` passes its address to `__cxa_thread_atexit_impl`. -/
def dsoHandleWordLabel : Label := "_rust_extern_with_linkage_68c81ae915296b05___dso_handle"

/-- **A call of `__cxa_thread_atexit_impl` ends the process, as the C library has no memory for the destructor's record**: the machine is at `abort` (`LibAbort`), inside the call entered at `m` (RSP is below the
call's), on a possible run on which that call asked `calloc` for one record of 32 bytes and got `0`. Read in glibc 2.41 (Debian 13) and 2.44: on that answer the function calls `__libc_fatal`, which writes a message to `stderr` and
calls `abort`. It is assumed that the system answers the write: if it does not, the call never returns and does not come to `abort`. It is also assumed that the loader's lock, which the call takes, is not damaged: the
lock's own checks can end the process too. Std's own abort is not meant: it does not run inside this call. -/
def DtorNoMemory [Host] (m : MachineData) (st : MachineState) : Prop :=
  LibAbort st ∧ (rspOf st.data).toNat < (rspOf m).toNat ∧
    ∃ c r, Reaches ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩ c ∧ c.pc = Kraken.label! "calloc" ∧ reg c.data .rdi = 1 ∧ reg c.data .rsi = 32 ∧
      Reaches c r ∧ r.pc = retOf c.data ∧ rspOf r.data = rspOf c.data + 8#64 ∧ reg r.data .rax = 0 ∧ Reaches r st

/-- `__cxa_thread_atexit_impl(dtor, obj, dso)` (RDI, RSI, RDX)'s contract: it records the
destructor in the runtime's memory (which it may grow), and changes nothing else but the scratch
stack, or the process ends at this call for want of memory (`DtorNoMemory`). RDX is an address in the program's image, as at the only call (`dsoHandleWordLabel`): with `0` there glibc can
follow a null pointer. The record is the runtime's (`σ'.own`), never a block handed to the program, so the live
blocks are unchanged, and the hole is left alone (`HoleKept`), as for `__tls_get_addr`. EAX is `0`.

It is assumed that the C library's lock on the list of loaded objects is released in the end by the thread that holds it. -/
def CxaThreadAtexitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ m, RtPre rt S σ m → CallRule m → reg m .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m st.data ∧ σ'.live = σ.live ∧ HoleKept m st.data) ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧ st.data.df = false) ∨
      DtorNoMemory m st) ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩

end

end ProverAsm.Runtime
