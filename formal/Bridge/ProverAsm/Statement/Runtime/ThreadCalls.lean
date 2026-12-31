module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The C library's thread functions that a pool worker's start calls

HELD DRAFT on the branch, decision question 12; not approved. The start of a pool worker
(`std::thread`'s `thread_start`, `LazyKey::lazy_init`) calls five functions of the C library through
their GOT slots (`threadSyms`). Each contract here is the least that the start's code needs, a `Spec`
at the function's label in the style of `Runtime/Libc.lean`, with the stack budget `S`:

- `pthread_self`: no effect on memory; its result is not stated;
- `pthread_setname_np`: changes only the runtime's memory; its result is not stated (std ignores it);
- `pthread_setspecific`: on std's key of the thread-local destructors' guard, or on a live key, EAX is
  `0`;
- `pthread_key_create`: EAX is `0` and the 4 bytes at `out` hold a live key;
- `pthread_key_delete`: on a live key, EAX is `0`.

The keys the library has handed out and not taken back are `PthreadKeys.Live`, a predicate on the
runtime's state and memory that a write outside the runtime's memory keeps. A failed call of the last
three is not described: std then writes a message and aborts (`LateStartFails`, `TCB-runtime.md`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The C library's thread-specific data keys**: `Live σ d n` says that `n` is a key that
`pthread_key_create` has returned and no `pthread_key_delete` has deleted since. The table of the keys
is in the runtime's memory, so a write outside it keeps a live key live (`frame`). -/
structure PthreadKeys where
  Live : RtState → DataMem → Nat → Prop
  frame : ∀ σ d d' n, Live σ d n → (∀ p, σ.own p → d'.get? p = d.get? p) → Live σ d' n

/-- The key argument of a call: EDI, a `pthread_key_t` (`unsigned int`). -/
def keyArg (m : MachineData) : Nat := ((reg m .rdi).setWidth 32).toNat

/-- The live keys stay live, but possibly those of `D`. -/
def PthreadKeys.Keep (K : PthreadKeys) (D : Nat → Prop) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  ∀ n, K.Live σ m.dmem n → ¬ D n → K.Live σ' m'.dmem n

/-- A call into the C library that changes only the runtime's memory, the scratch stack and the bytes
`G`, keeps the live blocks and the hole, and keeps the direction flag clear. -/
def ThreadCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (G : BitVec 64 → Prop)
    (Q : RtState → MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ Q σ' m m') ∧ HoleKept m m' ∧
    m'.df = false

/-- **`pthread_self()`**: the calling thread's ID. POSIX.1-2017, `pthread_self`: "The pthread_self()
function shall always be successful and no return value is reserved to indicate an error." It has no
effect on memory but the scratch stack; RAX is not stated. -/
def PthreadSelfSpec [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "pthread_self") (fun m ↦ StackOk m S ∧ m.df = false)
    (fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false)

/-- **`pthread_setname_np(thread, name)`** (RDI, RSI): sets the name of a thread. Not POSIX; Linux
man page `pthread_setname_np(3)`: "The thread name is a meaningful C language string, whose length is
restricted to 16 characters, including the terminating null byte ('\0')." The 16 bytes at `name` are
data memory, do not wrap around, and hold a zero. It changes only the runtime's memory; EAX (`0`, or
`ERANGE`) is not stated. -/
def PthreadSetnameSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_setname_np")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
      ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0)
    (fun m m' ↦ ThreadCallPost rt S σ (fun _ ↦ False) (fun _ _ _ ↦ True) m m')

/-- **`pthread_setspecific(key, value)`** (EDI, RSI): associates `value` with `key` in the calling
thread. POSIX.1-2017, `pthread_setspecific`: "If successful, the pthread_getspecific() function shall
return [...] the pthread_setspecific() function shall return zero"; its only errors are `ENOMEM` and,
for a key not obtained from `pthread_key_create()` or deleted, `EINVAL` ("may fail"). For a live key,
or for the nonzero key in std's `DTORS` word (std's `LazyKey` alone writes that word, once, with a key
it has just created, and no code deletes it), EAX is `0`; insufficient memory is not described
(`LateStartFails`). It changes only the runtime's memory and keeps every live key. -/
def PthreadSetspecificSpec [Host] (rt : Runtime) (K : PthreadKeys) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_setspecific")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (K.Live σ m.dmem (keyArg m) ∨
      (reg m .rdi ≠ 0 ∧ WordAt m.dmem (addrOf dtorsKeyLabel) 8 (reg m .rdi).toNat)))
    (fun m m' ↦ ThreadCallPost rt S σ (fun _ ↦ False)
      (fun σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ K.Keep (fun _ ↦ False) σ σ' m m') m m')

/-- **`pthread_key_create(key, destructor)`** (RDI, RSI): creates a key. POSIX.1-2017,
`pthread_key_create`: "The pthread_key_create() function shall create a thread-specific data key
visible to all threads in the process. [...] Upon successful completion, the pthread_key_create()
function shall store the newly created key value at *key and shall return zero." The 4 bytes at
`key` are data memory off the runtime's and the scratch stack, apart from the GOT slots. EAX is `0`,
and the 4 bytes hold a live key; every live key stays live. Failure (`EAGAIN`, `ENOMEM`) is not
described (`LateStartFails`). -/
def PthreadKeyCreateSpec [Host] (rt : Runtime) (K : PthreadKeys) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_key_create")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧
      GotApart (reg m .rdi) 4 ∧ ∀ q, InRange (reg m .rdi) 4 q → ¬ σ.own q ∧ ¬ scratchRet m S q)
    (fun m m' ↦ ThreadCallPost rt S σ (InRange (reg m .rdi) 4)
      (fun σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ K.Keep (fun _ ↦ False) σ σ' m m' ∧
        ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K.Live σ' m'.dmem n) m m')

/-- **`pthread_key_delete(key)`** (EDI): deletes a key. POSIX.1-2017, `pthread_key_delete`: "The
pthread_key_delete() function shall delete a thread-specific data key previously returned by
pthread_key_create(). [...] If successful, the pthread_key_delete() function shall return zero";
`EINVAL` only for an invalid key ("may fail"). On a live key EAX is `0`, and the other live keys stay
live. -/
def PthreadKeyDeleteSpec [Host] (rt : Runtime) (K : PthreadKeys) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_key_delete")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ K.Live σ m.dmem (keyArg m))
    (fun m m' ↦ ThreadCallPost rt S σ (fun _ ↦ False)
      (fun σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ K.Keep (· = keyArg m) σ σ' m m') m m')

/-- **The thread functions' contracts**, together. -/
def ThreadCalls [Host] (rt : Runtime) (K : PthreadKeys) (S : Nat) : Prop :=
  PthreadSelfSpec S ∧ PthreadSetnameSpec rt S ∧ PthreadSetspecificSpec rt K S ∧
    PthreadKeyCreateSpec rt K S ∧ PthreadKeyDeleteSpec rt K S

end

end ProverAsm.Runtime
