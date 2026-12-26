module

public import ProverAsm.Runtime.SetupDefs
public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.OnceState

/-!
# What `hashmap_random_keys` takes of the C library and the kernel

`std::sys::random::linux::hashmap_random_keys` is code of the pinned prover, proved in this directory. What no
proof about that code can give is stated here, one definition per external function: `getrandom`, the
`getrandom` system call through `syscall`, `read`, `open64` and `__errno_location`. None is an axiom, a conjunct
of `Contracts` or a premise of an end theorem: each is a hypothesis of `hashmap_random_keys_spec`.
Producer: none; a trust request, with the runtime's other contracts on the C library.

- **(A1) return.** Each contract is a `Spec`: the call returns.
- **(A2) progress.** `Retries` bounds the results that std answers by the same call again: at most `n` more from
  a state of the runtime, some `n` for each state, and such a result uses one up. std retries `EINTR` from any of
  the calls, and a count of `0` from `getrandom`. It does not retry `EAGAIN` (it goes to `/dev/urandom`, or
  panics), and it retries `EINVAL` from `getrandom` once, which the code's own flag bounds.
- **(A3) the buffer.** A count is `-1` or at most the count asked, and memory changes only in the buffer, in the
  runtime's memory and on the call's stack.

Nothing is said of the bytes read, of their randomness, of the descriptor, or of which error is returned.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **(A2)** `Left σ d n`: from the runtime's state `σ` in memory `d`, at most `n` more results that std answers by
the same call again. The kernel's state is not part of the machine; like the C library's, it is counted here as
the runtime's: writes outside the runtime's memory change no bound. -/
structure Retries (rt : Runtime) where
  Left : RtState → DataMem → Nat → Prop
  total : ∀ σ d, rt.Inv σ d → ∃ n, Left σ d n
  frame : ∀ σ d d' n, Left σ d n → (∀ p, σ.own p → d'.get? p = d.get? p) → Left σ d' n

/-- `errno`'s 4 bytes at `e` are the runtime's data memory. -/
def ErrnoOwned (σ : RtState) (d : DataMem) (e : BitVec 64) : Prop :=
  Mapped d e 4 ∧ NoWrap e 4 ∧ ∀ i < 4, σ.own (e + BitVec.ofNat 64 i)

/-- `EINTR` in `errno`. -/
def Interrupted (d : DataMem) (e : BitVec 64) : Prop := wordOf d e 4 = 4

/-- The state at a call of the C library: the runtime's precondition, RSP `8` modulo `16` and the direction flag
clear (System V). -/
def CallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- The `n` bytes from `a` are the caller's data memory: not wrapping around, none of them the runtime's or on the
call's stack. -/
def CallerBytes (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (a + BitVec.ofNat 64 i)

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

/-- **`__errno_location`** (A1): RAX is `e`, the thread's `errno`, 4 bytes of the runtime's memory. The call
changes its scratch stack only. -/
def ErrnoLocationSpec [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__errno_location") (CallPre rt S σ)
    (fun m m' ↦ NoEffectPost S m m' ∧ reg m' .rax = e ∧ ErrnoOwned σ m'.dmem e ∧ m'.df = false)

/-- **The C library has `l`**, a weak symbol: its GOT slot holds the function, and that word is not `0`. Where the
library has no such function the slot holds `0` (`SlotMissing`), and no state satisfies this. -/
def Linked [Kraken.Labels] (m : MachineData) (l : Label) : Prop :=
  SlotBound m l ∧ (Kraken.label! l).toBitVec ≠ 0#64

/-- **`getrandom(buf, len, flags)`** (RDI, RSI, EDX) (A1, A2, A3), for a nonempty buffer, where the C library has the
function (`Linked`): nothing is assumed of a library without it. -/
def GetrandomSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "getrandom")
    (fun m ↦ Linked m "getrandom" ∧ CallPre rt S σ m ∧ 0 < (reg m .rsi).toNat ∧
      CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rdi) (reg m .rsi).toNat)
      (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rsi).toNat m')

/-- **`syscall(SYS_getrandom, buf, len, flags)`** (RDI `318`, RSI, RDX, ECX) (A1, A2, A3), for a nonempty buffer:
std's fallback when the C library has no `getrandom`. -/
def GetrandomSyscallSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "syscall")
    (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 318 ∧ 0 < (reg m .rdx).toNat ∧
      CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rsi) (reg m .rdx).toNat)
      (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rdx).toNat m')

/-- **`read(fd, buf, len)`** (EDI, RSI, RDX) (A1, A2, A3), for a nonempty buffer and any descriptor: a file, a pipe
or none. A count of `0` is the end of the file, which std does not retry. -/
def ReadSpec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "read")
    (fun m ↦ CallPre rt S σ m ∧ 0 < (reg m .rdx).toNat ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPost R S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧
      CountOk (reg m .rdx).toNat m')

/-- **`open64(path, flags, mode)`** (RDI, ESI, EDX) (A1, A2, A3): the path a string of the caller's that ends in a
zero byte. The call writes nothing of the caller's. EAX is `-1` or a descriptor, any other value. -/
def Open64Spec [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "open64")
    (fun m ↦ CallPre rt S σ m ∧ ∃ n, CallerBytes σ S m (reg m .rdi) (n + 1) ∧
      m.dmem.get? (reg m .rdi + BitVec.ofNat 64 n) = some 0)
    (fun m m' ↦ IoPost R S σ (fun _ ↦ False)
      (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m')

/-- What `hashmap_random_keys` takes of the C library and the kernel, with `S` bytes of stack for each call and
`errno` at `e`. -/
structure HrkLibc [Host] {rt : Runtime} (R : Retries rt) (S : Nat) (e : BitVec 64) : Prop where
  errno : ErrnoLocationSpec rt S e
  getrandom : GetrandomSpec R S e
  syscall : GetrandomSyscallSpec R S e
  read : ReadSpec R S e
  open64 : Open64Spec R S e

/-- `std::sys::random::linux::hashmap_random_keys`'s label in the pinned prover. -/
def hashmapRandomKeysLabel : Label :=
  "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"

/-- `hashmap_random_keys`'s return: memory changed only in the runtime's memory, the scratch stack and `hrkWrites`
(`RtPost` with `G` those bytes), the statics still valid for the next call (`RandomStatics`), the runtime given nothing,
its live blocks unchanged, the hole left alone (`HoleKept`), the direction flag clear. RAX and RDX are any two words. -/
def HrkPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ hrkWrites, InRange r.1 r.2 p) m m' ∧
    NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false

/-- **What `hashmap_random_keys` does**: with the runtime's precondition, `hrkWrites` mapped, off the call's stack and none
of the runtime's memory (`HrkStatics`), and in a valid entry state (`RandomInit`), it returns as `HrkPost` says, or
reaches a stop entry (`SpecOrStop`): `panic_fmt` after an error of `getrandom` that std neither retries nor falls back on,
or `unwrap_failed` when `/dev/urandom` cannot be opened or read. -/
def HashmapRandomKeysSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! hashmapRandomKeysLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ HrkStatics S σ m ∧ RandomInit S σ m)
    (HrkPost rt S σ)

end

end ProverAsm.Runtime.Hrk
