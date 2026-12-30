module

public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.X64.OnceState
public import ProverAsm.Runtime.X64.Hrk.Kit

/-!
# What `hashmap_random_keys` takes of the C library and the kernel

`std::sys::random::linux::hashmap_random_keys` is code of the pinned prover, proved in this directory. What no
proof about that code can give is stated here, one definition per external function: `getrandom`, the
`getrandom` system call through `syscall`, `read`, `open64` and `__errno_location`. None is an axiom, a conjunct
of `Contracts` or a premise of an end theorem: each is a hypothesis of `hashmap_random_keys_spec`.
**Open**: no theorem here gives them for the installed C library.

- **(A1) return.** Each contract is a `Spec`: the call returns.
- **(A2) progress.** `Retries` bounds the results that std answers by the same call again: at most `n` more from
  a state of the runtime, some `n` for each state, and such a result uses one up. std retries `EINTR` from any of
  the calls, and a count of `0` from `getrandom`. It does not retry `EAGAIN` (it goes to `/dev/urandom`, or
  panics), and it retries `EINVAL` from `getrandom` once, which the code's own flag bounds.
  **It is false for a library that gives `EINTR` twice in a row with nothing else changed**: `Left` depends only on the
  runtime's state and its own memory, and each such result must lower it. `EINTR` writes only `errno`, so the second one
  leaves both as they were. **A library of that kind is excluded** by the premise, though it is a correct one. So the
  premise asks more than that the calls are not interrupted for ever.
- **(A3) the buffer.** A count is `-1` or at most the count asked (`CountOk`), and memory changes only in the buffer,
  in the runtime's memory and on the call's stack (`IoPost`).
- **(A4) `errno`.** It is 4 bytes of the runtime's memory at one address (`ErrnoLocationSpec`).

Each contract speaks only of the calls that this code makes: `getrandom` of 1 to 16 bytes with the flags
`GRND_NONBLOCK` or `GRND_INSECURE`, `read` of 1 to 16 bytes, `open64` of `/dev/urandom` read only.

Nothing is said of the bytes read, of their randomness, of the descriptor, or of which error is returned.

**`Seen`** has a relation for each function, which each of its calls meets from entry to return. The contracts give it at
each return. A stop of the code gives a pair of states in it that shows a failure (`Refused`, `NoDevice`). That the pair
is an actual call of the run is not said. `fun _ _ ↦ True` says nothing more than the other clauses.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **(A2)** `Left σ d n`: from the runtime's state `σ` in memory `d`, at most `n` more results that std answers by
the same call again. False for a library that gives `EINTR` twice in a row with nothing else changed. The kernel's state is not part of the machine; like the C library's, it is counted here as
the runtime's: writes outside the runtime's memory change no bound. -/
structure Retries (rt : Runtime) where
  Left : RtState → DataMem → Nat → Prop
  total : ∀ σ d, rt.Inv σ d → ∃ n, Left σ d n
  frame : ∀ σ d d' n, Left σ d n → (∀ p, σ.own p → d'.get? p = d.get? p) → Left σ d' n

/-- **What a call may do**: for each function, a relation of the state at its entry and the state at its return. -/
structure Seen where
  getrandom : MachineData → MachineData → Prop
  syscall : MachineData → MachineData → Prop
  read : MachineData → MachineData → Prop
  open64 : MachineData → MachineData → Prop

/-- `errno`'s 4 bytes at `e` are the runtime's data memory. -/
def ErrnoOwned (σ : RtState) (d : DataMem) (e : BitVec 64) : Prop :=
  Mapped d e 4 ∧ NoWrap e 4 ∧ ∀ i < 4, σ.own (e + BitVec.ofNat 64 i)

/-- `EINTR` in `errno`. -/
def Interrupted (d : DataMem) (e : BitVec 64) : Prop := wordOf d e 4 = 4

/-- **The return of a system call's wrapper** with the write set `G` (its buffer): the runtime's state kept
(`RtPost`), nothing given to it (`NoGift`), its live blocks unchanged, the hole left alone, the direction flag
clear; a result that std answers by the same call again (`again`) uses one up (`Retries`). -/
def IoPost [Kraken.Labels] {rt : Runtime} (R : Retries rt) (S : Nat) (σ : RtState) (G : BitVec 64 → Prop)
    (again : MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
    (again m' → ∀ n, R.Left σ m.dmem n → ∃ n' < n, R.Left σ' m'.dmem n')) ∧ m'.df = false

/-- RAX is `-1` or a count of at most `n`. -/
def CountOk (n : Nat) (m' : MachineData) : Prop := reg m' .rax = -1#64 ∨ (reg m' .rax).toNat ≤ n

/-- `-1` with `EINTR`. -/
def FailedIntr (e : BitVec 64) (m' : MachineData) : Prop := reg m' .rax = -1#64 ∧ Interrupted m'.dmem e

/-- A buffer's length: 1 to 16 bytes, what is left of the two words. -/
def LenOk (n : BitVec 64) : Prop := 0 < n.toNat ∧ n.toNat ≤ 16

/-- The flags of `getrandom`: `GRND_NONBLOCK` (`1`) or `GRND_INSECURE` (`4`). -/
def FlagsOk (f : BitVec 64) : Prop := f = 1#64 ∨ f = 4#64

/-- The path `/dev/urandom` and its zero byte. -/
def urandomPath : List UInt8 := [47, 100, 101, 118, 47, 117, 114, 97, 110, 100, 111, 109, 0]

/-- **`__errno_location`** (A1, A4): RAX is `e`, the thread's `errno`, 4 bytes of the runtime's memory. The call
changes its scratch stack only. -/
def ErrnoLocationSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__errno_location") (CallPre rt S σ)
    (fun m m' ↦ NoEffectPost S m m' ∧ reg m' .rax = e ∧ ErrnoOwned σ m'.dmem e ∧ m'.df = false)

/-- **The C library has `l`**, a weak symbol: its GOT slot holds the function, and that word is not `0`. Where the
library has no such function the slot holds `0` (`SlotMissing`), and no state satisfies this. -/
def Linked [Kraken.Labels] (m : MachineData) (l : Label) : Prop :=
  SlotBound m l ∧ (Kraken.label! l).toBitVec ≠ 0#64

/-- **`getrandom(buf, len, flags)`** (RDI, RSI, EDX) (A1, A2, A3), where the C library has the
function (`Linked`): nothing is assumed of a library without it. -/
def GetrandomSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (did : MachineData → MachineData → Prop) :
    Prop :=
  ∀ σ, Spec (Kraken.label! "getrandom")
    (fun m ↦ Linked m "getrandom" ∧ CallPre rt S σ m ∧ LenOk (reg m .rsi) ∧ FlagsOk (reg m .rdx) ∧
      CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rdi) (reg m .rsi).toNat)
      (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rsi).toNat m' ∧ did m m')

/-- **`syscall(SYS_getrandom, buf, len, flags)`** (RDI `318`, RSI, RDX, ECX) (A1, A2, A3):
std's fallback when the C library has no `getrandom`. -/
def GetrandomSyscallSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64)
    (did : MachineData → MachineData → Prop) : Prop :=
  ∀ σ, Spec (Kraken.label! "syscall")
    (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 318 ∧ LenOk (reg m .rdx) ∧ FlagsOk (reg m .rcx) ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rsi) (reg m .rdx).toNat)
      (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rdx).toNat m' ∧ did m m')

/-- **`read(fd, buf, len)`** (EDI, RSI, RDX) (A1, A2, A3), for any descriptor: a file, a pipe
or none. A count of `0` is the end of the file, which std does not retry. -/
def ReadSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (did : MachineData → MachineData → Prop) :
    Prop :=
  ∀ σ, Spec (Kraken.label! "read")
    (fun m ↦ CallPre rt S σ m ∧ LenOk (reg m .rdx) ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧
      CountOk (reg m .rdx).toNat m' ∧ did m m')

/-- **`open64("/dev/urandom", O_RDONLY | O_CLOEXEC, 0o666)`** (RDI, ESI, EDX) (A1, A2, A3). The call writes nothing of
the caller's. EAX is `-1` or a descriptor, any other value. -/
def Open64Spec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (did : MachineData → MachineData → Prop) :
    Prop :=
  ∀ σ, Spec (Kraken.label! "open64")
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdi) 13 ∧ BytesAt m.dmem (reg m .rdi) urandomPath ∧
      reg m .rsi = 524288#64 ∧ reg m .rdx = 438#64)
    (fun m m' ↦ IoPost R S σ (fun _ ↦ False)
      (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m' ∧ did m m')

/-- What `hashmap_random_keys` takes of the C library and the kernel, with `S` bytes of stack for each call,
`errno` at `e`, and `V` what the calls did. -/
structure HrkLibc [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) (V : Seen) : Prop where
  errno : ErrnoLocationSpec rt S e
  getrandom : GetrandomSpec R S e V.getrandom
  syscall : GetrandomSyscallSpec R S e V.syscall
  read : ReadSpec R S e V.read
  open64 : Open64Spec R S e V.open64

/-! ## The causes of the stops -/

/-- **A call of `getrandom` failed** with `errno` `v`, its flags `f`: by the C library's function or by the system
call. -/
def RandFailed (V : Seen) (e : BitVec 64) (v : Nat) (f : BitVec 64) : Prop :=
  ∃ m m', (V.getrandom m m' ∧ reg m .rdx = f ∨ V.syscall m m' ∧ reg m .rcx = f) ∧ reg m' .rax = -1#64 ∧
    wordOf m'.dmem e 4 = v

/-- **A `getrandom` in `V` fails with an error for which std has no fallback**: none of `EPERM`, `EINTR`, `ENOSYS`; `EAGAIN`
with `GRND_INSECURE`; `EINVAL` with `GRND_NONBLOCK`. -/
def Refused (V : Seen) (e : BitVec 64) : Prop :=
  ∃ v f, RandFailed V e v f ∧ v ≠ 1 ∧ v ≠ 4 ∧ v ≠ 38 ∧ (v = 11 → f = 4#64) ∧ (v = 22 → f = 1#64)

/-- **A `getrandom` in `V` fails with an error that std answers by `/dev/urandom`**: `EPERM`, `ENOSYS`, or `EAGAIN` with
`GRND_NONBLOCK`. -/
def FellBack (V : Seen) (e : BitVec 64) : Prop :=
  ∃ v f, RandFailed V e v f ∧ (v = 1 ∨ v = 38 ∨ v = 11 ∧ f = 1#64)

/-- An `open64` in `V` gives `-1`, not with `EINTR`. -/
def OpenFailed (V : Seen) (e : BitVec 64) : Prop :=
  ∃ m m', V.open64 m m' ∧ (reg m' .rax).setWidth 32 = -1#32 ∧ ¬ Interrupted m'.dmem e

/-- The device gave no bytes: a `read` gave `-1`, not `EINTR`, or `0`. -/
def ReadFailed (V : Seen) (e : BitVec 64) : Prop :=
  ∃ m m', V.read m m' ∧ (reg m' .rax = -1#64 ∧ ¬ Interrupted m'.dmem e ∨ reg m' .rax = 0#64)

/-- **The fallback device may not supply the bytes**: `GETRANDOM_AVAILABLE` is clear at the entry `m` or a `getrandom` in
`V` fails so that std goes to the device, and an `open64` or a `read` in `V` fails. -/
def NoDevice [Kraken.Labels] (V : Seen) (e : BitVec 64) (m : MachineData) : Prop :=
  (WordAt m.dmem (Kraken.label! hrkAvail).toBitVec 1 0 ∨ FellBack V e) ∧ (OpenFailed V e ∨ ReadFailed V e)

/-! ## The function's statement -/

/-- The constant of `DEVICE`'s initializer's `vpshufb`: the indices of the path's bytes that its test of the path for
a zero byte gathers. -/
def pathMask : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0]

/-- The image's bytes at `.LCPI1124_0`. With them the code's test of `/dev/urandom` for a zero byte passes. -/
def PathMaskAt [Kraken.Labels] (d : DataMem) : Prop := BytesAt d (Kraken.label! ".LCPI1124_0").toBitVec pathMask

/-- `std::sys::random::linux::hashmap_random_keys`. -/
def hashmapRandomKeysLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"

/-- The entry: the runtime's precondition, the direction flag clear, `RandomInit`, and the statics that the code writes
data memory. The value of the path's constant (`PathMaskAt`) is not asked: only the second stop's cause needs it. -/
def LeafPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ RandomInit S σ m ∧ ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2

/-- **What a stretch of the code does to `OS_FUNCTIONS`** (8 bytes, the one static besides `getrandom`'s three): they are as
they were, or they hold the address of std's table `hrkOsTable`. -/
def OsStep [Kraken.Labels] (d d' : DataMem) : Prop :=
  (∀ i < 8, d'.get? ((Kraken.label! hrkOsFunctions).toBitVec + BitVec.ofNat 64 i) = d.get? ((Kraken.label! hrkOsFunctions).toBitVec + BitVec.ofNat 64 i)) ∨
    WordAt d' (Kraken.label! hrkOsFunctions).toBitVec 8 (Kraken.label! hrkOsTable).toBitVec.toNat

/-- No change of `OS_FUNCTIONS`. -/
theorem OsStep.refl [Kraken.Labels] {d : DataMem} : OsStep d d := .inl fun _ _ ↦ rfl

theorem OsStep.trans [Kraken.Labels] {d d1 d2 : DataMem} (h1 : OsStep d d1) (h2 : OsStep d1 d2) : OsStep d d2 :=
  h2.elim (fun h ↦ h1.imp (fun h' i hi ↦ (h i hi).trans (h' i hi)) fun h' ↦ h'.of_agree h) .inr

theorem OsStep.of_eq [Kraken.Labels] {d d' : DataMem} (h : d' = d) : OsStep d d' := h ▸ .refl

/-- The return: memory changed only in the runtime's memory, the scratch stack and `hrkWrites`; the runtime given
nothing, its live blocks and the hole as before; the statics valid for the next call; `OS_FUNCTIONS` as it was or std's
table (`OsStep`); the direction flag clear. Nothing is said of the two words in RAX and RDX. -/
def LeafPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (Statement.Commit.X64.InRegions hrkWrites) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧
    RandomStatics m'.dmem) ∧ m'.df = false ∧ OsStep m.dmem m'.dmem

end

end ProverAsm.Runtime.Hrk
