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
  It is a fact of the assembly-level host only (`TlsGetAddrSpec`), with the loader's `tls_index`es
  and `__tls_get_addr`'s GOT slot at the entry (`LoaderTls`).
- A thread-local access, `leaq …@TLSLD(%rip), %rdi` then `callq __tls_get_addr@PLT` (`tlsPair`):
  RAX plus a thread-local's `@DTPOFF` operand (`tlsOff`) is that thread-local's address in the
  thread (`TlsAccessSpec`). The linker can replace the two instructions by one load of the thread
  pointer; the contract holds for both forms, and says nothing more of RAX.
- `log10` (the C math library): no effect on memory; the result in XMM0 is not stated.
- `__cxa_thread_atexit_impl`: records a thread-local's destructor, in the runtime's memory, to run
  at the thread's exit. `std`'s `thread_local::destructors::linux_like::register`, which the first
  use of a thread-local with a destructor calls (the NTT's scratch, `ScratchAt`), tail-calls it
  through its GOT slot when the slot is not null, as in the pinned link.
- `std::sys::random::linux::hashmap_random_keys`: returns two words in RAX and RDX, nothing said of
  their values. It reads the kernel's randomness (`getrandom`, or `/dev/urandom` through a
  `OnceLock<File>`), outside Kraken's model, and writes only its frame (the scratch stack) and the
  three statics of `std::sys::random::linux::getrandom` (`getrandomStatics`); the runtime gives
  nothing, keeps its live blocks and leaves the hole alone. It assumes that `getrandom` or
  `/dev/urandom` succeeds: std panics otherwise (`unwrap_failed`, `slice_index_fail`).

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
live blocks are unchanged, and never in the hole (`HoleKept`). It is a fact of the assembly-level
host only, where the code calls `__tls_get_addr`: `Contracts` does not take it. That host's proof of
`TlsAccesses` does, with `PltJmp "__tls_get_addr"`. A linked ELF that relaxes every access calls it
nowhere. -/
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
`d` (`tlsOff d`) is `tls d`, for every label `d`. The program has one module of thread-local storage
(it is a static executable), so one access serves every thread-local: the code keeps RAX and adds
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

/-- **The loader's and the link's thread-local facts on the assembly-level host, at the program's
entry `m`**, a premise of that host's end theorem: (1) each access's `tls_index` (the GOT pair the
linker makes for its `…@TLSLD` operand) is in place (`TlsIndexAt`: its 16 bytes data memory, not
wrapping around, and its second word, the offset, `0`; the first word, the module id, is not
stated); (2) the final link binds eagerly (`-z now`), so `__tls_get_addr`'s GOT slot holds its
address before the program runs. They are facts of one state. That the bytes stay so at later
states is not stated here; it is an obligation of the end theorem's proof. -/
def LoaderTls [Host] (m : MachineData) : Prop :=
  (∀ k ld, (Host.prog.drop k).take 2 = tlsPair ld →
    ProverAsm.Statement.TlsIndexAt m.dmem (Kraken.label! ld).toBitVec) ∧
  WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat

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

/-- `std::sys::random::linux::hashmap_random_keys`'s label in the pinned prover. -/
def hashmapRandomKeysLabel : Label :=
  "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"

/-- The statics `hashmap_random_keys` writes, in the pinned prover's `.data`: `getrandom::DEVICE`
(a `OnceLock<File>`, 8 bytes), `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` (an `AtomicBool`
each). -/
def getrandomStatics [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE").toBitVec, 8),
    ((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0").toBitVec, 1),
    ((Kraken.label! "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0").toBitVec, 1)]

/-- `getrandom`'s statics mapped, not wrapping, off the stack `S` and none of the runtime's memory. -/
def HrkStatics [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ r ∈ getrandomStatics, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- The C library's functions `hashmap_random_keys` calls through a GOT slot. -/
def hrkLibcSyms : List Label := ["getrandom", "__errno_location", "read"]

/-- The labels of `getrandom::DEVICE`, `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` (`getrandomStatics`). -/
def hrkDevice : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE"
def hrkAvail : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0"
def hrkInsecure : Label :=
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0"

/-- The vtable that `OnceLock<File>::initialize` for `getrandom::DEVICE` hands to `Once::call`, and its
closure (`call_mut`, at `32`). -/
def hrkDeviceVtable : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.10"
def hrkDeviceClosure : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtBc_2fs4FileE10initializeNCNvNtNtNtBc_3sys6random5linux9getrandom0NtNtNtCskADBYZwJmSU_4core2io5error5ErrorE0E0Bc_"

/-- **`hashmap_random_keys`'s statics hold valid values**, for this call and for any next one:
- `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE` each a `bool` (`0` or `1`; std starts them at `1`);
- `DEVICE` (a `OnceLock<File>`, 8 bytes: the `Once` word, then the file's descriptor, an `i32`) either not
  opened, its word `3` (the image's value), or opened by an earlier call of the sequential run, its word
  `0`; then its descriptor is any `i32`: one that is not an open `/dev/urandom` makes `read` fail, and std
  stops at `unwrap_failed` (`hrkSite41`). Never the word `1` (another thread opening it, outside the
  sequential view: `Once::call` waits) nor the poisoned `2`. -/
def RandomStatics [Kraken.Labels] (m : MachineData) : Prop :=
  (∃ b ≤ 1, WordAt m.dmem (Kraken.label! hrkAvail).toBitVec 1 b) ∧
    (∃ b ≤ 1, WordAt m.dmem (Kraken.label! hrkInsecure).toBitVec 1 b) ∧
    (WordAt m.dmem (Kraken.label! hrkDevice).toBitVec 4 3 ∨ WordAt m.dmem (Kraken.label! hrkDevice).toBitVec 4 0)

/-- The bytes `hashmap_random_keys` and its callees read or write besides the stack and the runtime's
memory: the three statics (`getrandomStatics`, `DEVICE`'s full 8 bytes among them), the `call_mut` word of
`hrkDeviceVtable`, and the GOT slots of `hrkLibcSyms`. -/
def hrkRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  getrandomStatics ++ [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8)] ++
    hrkLibcSyms.map fun l ↦ (gotAddr l, 8)

/-- **`hashmap_random_keys`'s entry state**, with the runtime at `σ` and `S` bytes of stack: the statics
valid (`RandomStatics`); the `call_mut` word of `hrkDeviceVtable` holding `hrkDeviceClosure`; the GOT slot
of each of `hrkLibcSyms` holding the function the loader binds; and the regions `hrkRegions` pairwise
apart, none wrapping, none on the stack or the runtime's memory. Facts of the initial image, the loader
and the earlier calls, not of the kernel. -/
def RandomInit [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RandomStatics m ∧
    WordAt m.dmem ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64) 8
      (Kraken.label! hrkDeviceClosure).toBitVec.toNat ∧
    (∀ l ∈ hrkLibcSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) ∧
    hrkRegions.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    ∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- The two stop sites of `hashmap_random_keys` (`envSites`): `panic_fmt` after `getrandom` fails with an
error std neither retries nor falls back on, and `unwrap_failed` when `/dev/urandom` cannot be opened or
read. -/
def hrkSite46 : ProverAsm.Statement.EnvSite :=
  ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", ".LLinuxHashmapRandomKeys_46", 0⟩
def hrkSite41 : ProverAsm.Statement.EnvSite :=
  ⟨"_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed", ".LLinuxHashmapRandomKeys_41", 2⟩

/-- **At one of `hashmap_random_keys`' own stops**, and no other. -/
def AtHrkStop [Kraken.Labels] (st : MachineState) : Prop :=
  ProverAsm.Statement.AtEnvSite st hrkSite46 ∨ ProverAsm.Statement.AtEnvSite st hrkSite41

/-- `hashmap_random_keys`'s return: memory changed only in the runtime's memory, the scratch stack and
the statics (`RtPost` with `G` the statics), the statics still valid for the next call
(`RandomStatics`), the runtime given nothing, its live blocks unchanged, the hole left alone
(`HoleKept`), the direction flag clear. RAX and RDX are any two words. -/
def HrkPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ getrandomStatics, InRange r.1 r.2 p) m m' ∧
    NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m') ∧ m'.df = false

/-- **`hashmap_random_keys`'s contract** (ASSUMED, a conjunct of `RuntimeOk`): with the runtime's
precondition, the statics mapped, off the call's stack and none of the runtime's memory (`HrkStatics`),
and in a valid entry state (`RandomInit`), it returns as `HrkPost` says, or stops at one of its own two
sites (`AtHrkStop`). It does NOT assume that the randomness source succeeds. What it assumes of the C
library and the kernel, by name:
- (A1) each call of `getrandom`, `read`, `open` and `__errno_location` returns (no call blocks for good);
- (A2) progress: no run of `getrandom` (or of `read` on `/dev/urandom`) returns forever an error std
  retries (`EINTR`, `EAGAIN` after its fallbacks) or a zero count: each eventually returns a positive count
  or an error std does not retry;
- (A3) `getrandom` and `read` return `-1` or at most the count asked and write only the buffer;
  `__errno_location` returns the thread's `errno` word; their other writes (`errno`, the C library's own
  state, the descriptor `open` makes) are the runtime's memory (`σ'.own`, `RtPost`). A C library that
  breaks (A3) (a count above the buffer's: std's `slice_index_fail`) is outside the contract.
None of (A1)-(A3) is derived from a semantics of the C library or the kernel: they are this contract's
trust. `DEVICE`'s initializer runs `Once::call` with its closure; the closure's `open` is under (A1)-(A3). -/
def HashmapRandomKeysSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStopIn AtHrkStop (Kraken.label! hashmapRandomKeysLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ HrkStatics S σ m ∧ RandomInit S σ m)
    (HrkPost rt S σ)

end

end ProverAsm.Runtime
