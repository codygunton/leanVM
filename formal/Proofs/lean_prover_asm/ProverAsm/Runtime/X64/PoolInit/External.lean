module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime

/-!
# What the pool's setup takes of the C library and of a new thread (x86-64)

**Each contract here is a premise: no proof, no trust given.** None is an axiom or a conjunct of `Contracts`. Each is a named
hypothesis of the theorems on `SpawnTurn`. The file imports the statement only.

1. `SpawnLibc`: seven functions that the setup calls itself: `pthread_attr_init`, `pthread_attr_setstacksize`,
   `pthread_attr_destroy`, `pthread_detach`, `sysconf`, `dlsym`, `__pthread_get_minstack`.
2. `PthreadCreateSpec`: `pthread_create`, for a start routine that meets `ThreadMeets`.
3. `WorkerStartSpec`: the pinned start routine meets it. It is a statement about PINNED CODE, which a proof can give.
4. `StackLeft`: the numbers of the stack; `lib` is what the library keeps of a new thread's stack.

Each call asks for RSP `8` modulo `16`; the attributes and `pthread_create`'s out word are at multiples of `8`; `pthread_detach`
asks for a joinable handle, which `pthread_create` gives. A refusal is a return with an error number, never a stop. `E` is the set of states in which a worker's
start may end instead of its first wait. No step of the start brings states into `E` by itself: the start's one call of `Once::call` is a first call
whose closure returns (`OnceFirstIn`). The narrow set is `StartRefused`: `pthread_key_create` or `pthread_setspecific` refused, and std is about to say so and
abort. The start allocates nothing, so a failed allocation is no end of it.

Not said: what the program does after such a refusal, and that `pthread_key_delete` may fail for a live key.

`ThreadMade` gives the new thread its block of thread-local storage at the creation. That is so where the module's block is static: a program that has the
prover linked in, or that loads it at its start. For a library that a running program loads (`dlopen`) the loader may make a thread's block only at its first
use; that case is not covered.

## A new thread's code, from its start to its first wait

The new thread runs on the same host, in the steps of the machine: an instruction, or a library call taken as one
step of its contract. `__tls_get_addr` returns the block of the thread that calls it (`RtCallIn` at the thread's
`tb`), so the dispatcher's `TlsGetAddrSpec` says nothing of the new thread. The run is cut into segments, each ending
at an atomic access, at `Once::call` or at `free` (`ThreadSegEnd`), and the other threads run between two segments
(`Others`).

**The placement of the start** (`SPAWN-ATOMIC`), assumed: the other threads respect the `Hand`; and the run up to the first wait is
one step, at the return of `pthread_create` or later. What supports that placement is proved: the start
does its whole effect however the others run in between (the first half of `ThreadMeets`, `WorkerDid`).

In the real run the others' changes stand between the start's segments. The placement counts them as done after it.

1. PROVED TO COMMUTE: the changes of a byte that is mapped, not the runtime's and not a shared word. The start reads and
   writes only its own bytes, `ro` and the shared words (`ThreadSeg`); the others write none of its own nor of `ro`
   (`Others`). So no such byte is changed by both, and the order of the two changes does not show in it.
2. PROVED TO GIVE THE SAME CLAIM IN BOTH ORDERS, though not the same bytes: the shared words. The count of the `Thread`
   is a sum, and the others only take from it. `DTORS` holds the first key that was stored: which worker's it is depends
   on the order, and `WorkerDid` says only that a key is there.
3. NOT SAID TO COMMUTE, but ASSUMED: the runtime's state and memory, and unmapped memory. The calls of two threads to
   the allocator or to the pthread functions do not commute: in another order they can return other key numbers and
   other block addresses. What is assumed is that a history of the runtime in the placement's order EXISTS in which
   every call returns what the calling thread really observed (the SAME key numbers and block addresses) and every byte
   has the same owner. A history with other identities would not do: that would need a proved abstraction of the
   identities, or a stronger assumption that says so.
4. DOES NOT COMMUTE: a step of the others that READS how far the start got, while the start still runs. After the
   placement it would read the end of the start instead. What they change because of a step of the start is no trouble:
   it comes after the start in both orders. In the pinned program no other thread reads such a thing in this interval,
   except the shared words of case 2:
   - `parked`: only the worker sets it, and not before its first wait (`WorkerDid.wrote`), so the others read `0`
     throughout;
   - the handle in the worker's entry: the dispatcher reads it only once it has seen `parked` set;
   - the generation: the start ends before its first load of it, and never writes it;
   - the result of `pthread_create`: the C library returns it when the thread is made, without waiting for its start. If
     it says that no thread was made, there is no start to place;
   - the result of the pool's setup: the pool's address, which the setup knows before the first creation.
   The warm-up `parallel::init` DOES wait for the handles, but it is not in the pinned program. In a program that has
   it, its loop would read, in the placed run, what it reads at its last turn: turns that change nothing are lost, and
   that would need its own argument.
   These reasons come from reading the pinned code. Only what the start itself writes is proved (`WorkerDid.wrote`).
   Not said: what the creator observes of a start during its later creations, and what the claims of a dispatch in flight
   observe of it.

If one of the reasons under 4 stops being true of the code, this file's claim is about a run that need not exist, and
`SPAWN-ATOMIC` must be stated anew.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64

@[expose] public section

/-- `std::sys::thread::unix::Thread::new::thread_start`, the start routine that the setup passes. -/
def threadStartLabel : Label := "_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start"

/-! ## The pthread calls of a start -/

/-- **The C library's pthread keys**: `Live σ d n` says that `n` is a key that `pthread_key_create` has returned and
nobody has deleted since. The table of the keys is in the C library's memory, so a write outside the runtime's memory
changes nothing (`frame`). With them, the other thing that the library keeps for each thread and that a worker's code
reads: `errno tb` is the address of the `errno` word of the thread whose thread-local storage is at `tb`. -/
structure PthreadKeys where
  Live : RtState → DataMem → Nat → Prop
  errno : BitVec 64 → BitVec 64
  frame : ∀ σ d d' n, Live σ d n → (∀ p, σ.own p → d'.get? p = d.get? p) → Live σ d' n

/-- The live keys stay live, but possibly those of `D`. -/
def PthreadKeys.Keep (K : PthreadKeys) (D : Nat → Prop) (σ σ' : RtState) (m m' : MachineData) : Prop :=
  ∀ n, K.Live σ m.dmem n → ¬ D n → K.Live σ' m'.dmem n

/-- The key argument of a pthread call: EDI, an `unsigned int`. -/
def keyArg (m : MachineData) : Nat := ((reg m .rdi).setWidth 32).toNat

/-- A library call `l` taken as one step: the common part. Entered with `S` bytes of stack, at least the runtime's
`budget`, RSP `8` modulo `16` (System V) and the direction flag clear, it may also read the bytes `R` and write the
bytes `W`; it changes the runtime's memory (`RtPost`), leaves the live blocks and the hole as they are, and takes
nothing (`NoGift`). -/
def ThreadCallIn [Kraken.Labels] (rt : Runtime) (l : Label) (Rd Wr : BitVec 64 → Prop)
    (R W : MachineData → BitVec 64 → Prop) (Pre : Nat → RtState → MachineData → Prop)
    (Post : RtState → RtState → MachineData → MachineData → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ S σ, rt.budget ≤ S ∧ st.pc = Kraken.label! l ∧ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ Pre S σ m
  ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧ (∀ q, R m q → Rd q) ∧ (∀ q, W m q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (W m) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
      Post σ σ' m m') ∧ HoleKept m m' ∧ m'.df = false) m st' → post st'

/-- **The pthread calls that a pool worker's start makes**, each one step:

- `pthread_self()`: any word;
- `pthread_setname_np(h, name)`: `name` (RSI) is a string of at most 15 bytes and its zero; the result is not stated;
- `pthread_setspecific(key, v)`: `key` is live; EAX is `0`, or an error number;
- `pthread_key_delete(key)`: `key` is live; EAX is `0`, and the other live keys stay live;
- `pthread_key_create(out, dtor)`: EAX is `0`, and the 4 bytes at `out` (RDI) hold a live key that was not live before; or EAX is an
  error number, and these bytes hold anything.

All but `pthread_key_delete` keep every live key.

`STD-KEY`: a nonzero word at std's `DTORS` is a live key. `LazyKey` alone writes the word, once, with
a key it has just made, and no code deletes the key in it. `pthread_setspecific` therefore takes that word too. The
fact is used here and not carried through the run, because the contracts of the other library calls (`RtCallIn`) say
nothing of keys.

After an error number std prints a message and aborts; the start's run ends at that point (`StartRefused`). That `pthread_key_delete` of a live key fails is
not described. -/
def PthreadCallIn [Kraken.Labels] (rt : Runtime) (K : PthreadKeys) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  let keep := K.Keep fun _ ↦ False
  ThreadCallIn rt "pthread_self" Rd Wr no no (fun _ _ _ ↦ True) keep st post ∨
  ThreadCallIn rt "pthread_setname_np" Rd Wr (fun m ↦ InRange (reg m .rsi) 16) no
    (fun _ _ m ↦ Mapped m.dmem (reg m .rsi) 16 ∧ NoWrap (reg m .rsi) 16 ∧
      ∃ i < 16, m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = some 0) keep st post ∨
  ThreadCallIn rt "pthread_setspecific" Rd Wr no no
    (fun _ σ m ↦ K.Live σ m.dmem (keyArg m) ∨
      (reg m .rdi ≠ 0 ∧ WordAt m.dmem (addrOf dtorsKeyLabel) 8 (reg m .rdi).toNat))
    keep st post ∨
  ThreadCallIn rt "pthread_key_delete" Rd Wr no no (fun _ σ m ↦ K.Live σ m.dmem (keyArg m))
    (fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ K.Keep (· = keyArg m) σ σ' m m') st post ∨
  ThreadCallIn rt "pthread_key_create" Rd Wr no (fun m ↦ InRange (reg m .rdi) 4)
    (fun S σ m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
      ∀ q, InRange (reg m .rdi) 4 q → ¬ σ.own q ∧ ¬ scratchRet m S q)
    (fun σ σ' m m' ↦ keep σ σ' m m' ∧ ((reg m' .rax).setWidth 32 = 0 →
      ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K.Live σ' m'.dmem n ∧ ¬ K.Live σ m.dmem n)) st post

/-- **The calls and the read by which a waiting worker sleeps**, each one step:

- `syscall(SYS_futex, a, FUTEX_WAIT_BITSET | FUTEX_PRIVATE_FLAG, v, NULL, …)` (RDI `202`, RSI `a`, RDX `137`, RCX `v`,
  R8 `0`), a futex WAIT without a time limit. The step speaks ONLY OF FINITE PREFIXES OF A RUN IN WHICH THE CALL
  RESUMES: if it returns, the state is as stated. It may return at any time, woken or not, and RAX is not stated, so the
  code that calls it must be right for a wake-up without a cause. NOT CLAIMED, here or by a proof that uses this step:
  that a wake ever reaches the thread, or that the call ever returns. It writes only the C library's memory (`errno`)
  and the stack. The kernel's own read of the word at `a` tells the caller nothing, so what the others do while the
  thread sleeps counts as done before the call or after it;
- `__errno_location()`: RAX is the address of the calling thread's `errno`, 4 bytes of data memory;
- one instruction that may also READ those 4 bytes. `ERRNO-OWN`, an OUTSIDE FACT of the C library,
  and only about the CALLING THREAD'S OWN `errno` word: the library writes that word only in calls that this thread
  itself makes, so the read races with nothing. Nothing is said of another thread's word. -/
def WaitStepIn [Kraken.Labels] (exe : Executable) (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64)
    (Rd Wr : BitVec 64 → Prop) (st : MachineState) (post : MachineState → Prop) : Prop :=
  let no : MachineData → BitVec 64 → Prop := fun _ _ ↦ False
  let keep := K.Keep fun _ ↦ False
  ThreadCallIn rt "syscall" Rd Wr no no
    (fun _ _ m ↦ reg m .rdi = 202#64 ∧ reg m .rdx = 137#64 ∧ reg m .r8 = 0#64) keep st post ∨
  ThreadCallIn rt "__errno_location" Rd Wr no no (fun _ _ _ ↦ True)
    (fun σ σ' m m' ↦ keep σ σ' m m' ∧ reg m' .rax = K.errno tb ∧ Mapped m'.dmem (K.errno tb) 4 ∧ NoWrap (K.errno tb) 4)
    st post ∨
  step1In exe (fun q ↦ Rd q ∨ InRange (K.errno tb) 4 q) Wr st post

/-- The GOT slot of `__tls_get_addr`. No instruction of a new thread may read it: the host's own code for the call
returns the DISPATCHER's block, and starts by reading the slot. -/
def TlsSlot [Kraken.Labels] (q : BitVec 64) : Prop := InRange (gotAddr "__tls_get_addr") 8 q

/-- **A first call of `Once::call` whose closure returns**, taken as one step: `OnceCallIn` at the word `3`, the closure's run ending in its return and no
other way. So the call returns too, and `post` is asked of its returns only: `OnceCallSpec`, whose call stops only where its closure does. The states of
`OnceCallIn` at a stop entry, which any `post` of it must hold of, are not here. -/
def OnceFirstIn [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64) (Rc Wc : BitVec 64 → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    st.pc = Kraken.label! onceCallLabel ∧ (rt.pre σ ∧ OncePre rt S σ f m) ∧ WordAt m.dmem (reg m .rdi) 4 3 ∧
    (∀ q, InRange (reg m .rdi) 4 q ∨ InRange (reg m .rdx + 32#64) 8 q ∨
      scratchRet m (S + onceFrame) q ∨ Rc q → Rd q) ∧
    (∀ q, InRange (reg m .rdi) 4 q ∨ scratch m (S + onceFrame) q ∨ Wc q → Wr q) ∧
    (∀ m1, OnceCallback rt S σ m m1 →
      Eventually (step0In exe rt Rc Wc) (RetOf (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2) m1) ⟨m1, f⟩) ∧
    ∀ st', RetOf (OncePost rt S σ Q) m st' → post st'

/-- **One step of the thread** whose block of thread-local storage is at `tb`, reading `Rd` and writing `Wr`: a step of
`step0In` (an instruction, or a call of `memcpy` and the like), a first call of `Once::call` (`OnceFirstIn`), a library call of `RtCallIn` or
`PthreadCallIn`, or a step of a waiting worker (`WaitStepIn`).

Two OUTSIDE FACTS about a new thread are used here, in the two cases of `RtCallIn`. No proof in this repository gives
them:

- `TLS-OWN`: `__tls_get_addr`, called on the new thread, returns an address in that thread's OWN block, `tb` and the
  offset word of the `tls_index`. Source: the loader and the C library, which give each thread its own thread-local
  storage and set its thread pointer before the start routine runs. The dispatcher's `TlsGetAddrSpec` says it of the
  dispatcher's block only.
- `ATEXIT-OWN`: `__cxa_thread_atexit_impl`, called on the new thread, changes only the runtime's memory, memory that
  was unmapped, and the call's bytes of the new thread's stack; it keeps the callee-saved registers, every live block
  and the hole, and takes nothing of the thread's. It does not call the destructor it is given: that happens when the
  thread ends, which a pool worker does not. Source: the C library. -/
def ThreadStep [Kraken.Labels] (exe : Executable) (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64)
    (Rd Wr : BitVec 64 → Prop) (st : MachineState) (post : MachineState → Prop) : Prop :=
  step0In exe rt Rd Wr st post ∨ OnceFirstIn exe rt Rd Wr st post ∨ RtCallIn rt tb Rd Wr st post ∨
    PthreadCallIn rt K Rd Wr st post ∨ WaitStepIn exe rt K tb Rd Wr st post

/-- **The end of a segment** of a new thread at `st`, with the footprint `Rd`, `Wr`: `oR` and `oW` are the bytes that
the other threads may read and write, `Sh` those that the thread may share. The next boundary, given the bytes freed,
meets `G`, and is

- here (a cut); or
- after an atomic instruction (`AtomicAt`) on an aligned word that no other thread may write, and that none may read
  unless the instruction only reads it; or
- after a first call of `Once::call`, its closure's run included, that may also touch the bytes `X`: no other thread may write
  or read them. This is the worker's call on its own entry, so in one piece; the claims'
  calls are `SegEnd`'s, in three; or
- after a call of `free` (`FreeIn`). -/
def ThreadSegEnd [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr oR oW Sh : BitVec 64 → Prop)
    (st : MachineState) (G : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  G (fun _ ↦ False) st ∨
  (∃ a, AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q) ∧ AtomicAt exe [a] st ∧
    (((∀ q, InRange a.1 a.2 q → ¬ oR q) ∧ step1 exe st (G fun _ ↦ False)) ∨
      step1In exe (fun q ↦ Rd q ∨ InRange a.1 a.2 q) Wr st (G fun _ ↦ False))) ∨
  (∃ X : BitVec 64 → Prop, (∀ q, X q → Sh q ∧ ¬ oW q) ∧
    (∀ q, X q → ¬ oR q) ∧
    OnceFirstIn exe rt (fun q ↦ Rd q ∨ X q) (fun q ↦ Wr q ∨ X q) st (G fun _ ↦ False)) ∨
  FreeIn rt Rd Wr st G

/-! ## The run -/

/-- **What the creator hands a new thread**, and what the thread may count on, FROM THE CREATION TO THE THREAD'S FIRST
WAIT ONLY: after it the hand says nothing (the pool's contracts own the waiting worker and the drain). In that time no
other thread reads or writes `own`, none writes `ro`, and the words `atom` are touched by atomic instructions only: by
the others as `rely` says (an auxiliary state in `X`, first `x0`, holds what they still have to do), and by this thread
as `guar` says of each of its segments, which `ThreadSeg` asks to be proved. `wait` is the word whose first load ends
the start. That the other threads keep `own`, `ro` and `rely` is part of `SPAWN-ATOMIC`; the contract of
`pthread_create` fixes the hand (`workerHand`), so that no caller chooses what the others are trusted to do. -/
structure Hand (X : Type) where
  own : BitVec 64 → Prop
  ro : BitVec 64 → Prop
  atom : BitVec 64 → Prop
  x0 : X
  rely : X → DataMem → X → DataMem → Prop
  guar : DataMem → DataMem → Prop
  wait : BitVec 64 × Nat

/-- The thread between two segments: its registers and the memory, the runtime's state, the bytes that are its own by
now, the auxiliary state of the others, live pthread keys that this thread made and has neither deleted nor stored in
`DTORS` (`keys`), and the bytes that this thread itself has changed so far (`wrote`), but those that were the runtime's
or unmapped when it changed them. -/
structure OneThread (X : Type) where
  st : MachineState
  rt : RtState
  mine : BitVec 64 → Prop
  aux : X
  keys : Nat → Prop
  wrote : BitVec 64 → Prop

/-- What a thread may read, and write, in its next segment. -/
structure Reach where
  rd : BitVec 64 → Prop
  wr : BitVec 64 → Prop

/-- A byte that the thread counts on. -/
def OneThread.Uses {X : Type} (H : Hand X) (c : OneThread X) (q : BitVec 64) : Prop := c.mine q ∨ H.ro q ∨ H.atom q

/-- **The other threads run** while this one is between two segments: any change of the memory and of the runtime's
state that respects the `Hand`. The runtime stays in place; it takes no byte that this thread uses and frees no block
that holds one; and it leaves the hole alone. No other thread deletes one of this thread's keys (`c.keys`: those that it
made and has neither deleted nor stored in `DTORS`): `LazyKey` alone deletes keys, each thread only the one that it made
itself and did not store. Nothing is said here of a key once it is stored; that is `STD-KEY`. -/
def Others [Kraken.Labels] {X : Type} (rt : Runtime) (K : PthreadKeys) (H : Hand X) (c c' : OneThread X) : Prop :=
  let d := c.st.data.dmem; let d' := c'.st.data.dmem
  c'.st = ⟨{ c.st.data with dmem := d' }, c.st.pc⟩ ∧ c'.mine = c.mine ∧ RtAt rt c'.rt d' ∧
    (∀ q, c.mine q ∨ H.ro q → d'.get? q = d.get? q) ∧ H.rely c.aux d c'.aux d' ∧
    (∀ q, c.Uses H q → ¬ c.rt.own q → ¬ c'.rt.own q) ∧
    (∀ b ∈ c.rt.live, (∃ q, InRange b.1 b.2 q ∧ c.Uses H q) → b ∈ c'.rt.live) ∧
    (∀ q, InHole q → (d.get? q).isNone → (d'.get? q).isNone) ∧
    c'.keys = c.keys ∧ c'.wrote = c.wrote ∧ ∀ n, c.keys n → K.Live c.rt d n → K.Live c'.rt d' n

/-- No other thread runs. -/
def Alone {X : Type} (c c' : OneThread X) : Prop := c' = c

/-- **What a segment leaves**: from the cut `c` to its end, the registers and the memory `s'`, the runtime at `σ'`, the
bytes `fr` freed, the thread's keys `ks`.

- `rt`: the runtime is in place; `own`: it owns only what it owned, what was unmapped and what the thread freed;
  `live`: it keeps every block but a freed one; `hole`: the hole is left alone;
- `gave`: the thread freed only its own bytes; `changed`: apart from the runtime's memory and unmapped memory, only its
  own bytes and the shared words changed; `guar`: the shared words changed as the hand's `guar` says;
- `keys`: `ks` are live, each one it had or one that was not live at `c`; `stored`: a key that the segment put in
  `DTORS` is no longer among them, since any thread may use it from then on. -/
structure SegLeft [Kraken.Labels] {X : Type} (rt : Runtime) (K : PthreadKeys) (H : Hand X) (c : OneThread X)
    (fr : BitVec 64 → Prop) (s' : MachineState) (σ' : RtState) (ks : Nat → Prop) : Prop where
  rt : RtAt rt σ' s'.data.dmem
  own : ∀ q, σ'.own q → c.rt.own q ∨ (c.st.data.dmem.get? q).isNone ∨ fr q
  live : ∀ b ∈ c.rt.live, b ∈ σ'.live ∨ ∀ q, InRange b.1 b.2 q → fr q
  hole : ∀ q, InHole q → (c.st.data.dmem.get? q).isNone → (s'.data.dmem.get? q).isNone
  gave : ∀ q, fr q → c.mine q
  changed : ∀ q, (c.st.data.dmem.get? q).isSome → ¬ c.rt.own q → s'.data.dmem.get? q ≠ c.st.data.dmem.get? q →
    c.mine q ∨ H.atom q
  guar : H.guar c.st.data.dmem s'.data.dmem
  keys : ∀ n, ks n → K.Live σ' s'.data.dmem n ∧ (c.keys n ∨ ¬ K.Live c.rt c.st.data.dmem n)
  stored : ∀ n, ks n → WordAt s'.data.dmem (addrOf dtorsKeyLabel) 8 n →
    WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 n

/-- **The thread's segment from `c` within `F`**: its reads are of its own bytes or of `ro`, its writes of its own
bytes, all of them mapped and none of them the runtime's. Each step stays within `F` up to the segment's end
(`ThreadSegEnd`; the shared words are touched there only), or to a state in `E`. The segment leaves what `SegLeft` says;
`wrote` takes the bytes that it changed; and `post` holds of each state that the others may leave (`I`). -/
def ThreadSeg [Host] (E : MachineState → Prop) {X : Type} (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (F : Reach) (c : OneThread X) (post : OneThread X → Prop) : Prop :=
  let d := c.st.data.dmem
  (∀ q, F.rd q ∨ F.wr q → (d.get? q).isSome ∧ ¬ c.rt.own q) ∧ (∀ q, F.rd q → (c.mine q ∨ H.ro q) ∧ ¬ TlsSlot q) ∧
    (∀ q, F.wr q → c.mine q) ∧
    Eventually (ThreadStep Host.exe rt K tb F.rd F.wr)
      (fun s ↦ E s ∨ ThreadSegEnd Host.exe rt F.rd F.wr (fun q ↦ ¬ c.mine q ∧ ¬ H.atom q)
        (fun q ↦ ¬ c.mine q ∧ ¬ H.ro q ∧ ¬ H.atom q) (fun q ↦ c.mine q ∨ H.atom q) s fun fr s' ↦ ∃ σ' ks,
          SegLeft rt K H c fr s' σ' ks ∧
          ∀ c', I ⟨s', σ', fun q ↦ c.mine q ∧ ¬ fr q, c.aux, ks, fun q ↦ c.wrote q ∨
            ((d.get? q).isSome ∧ ¬ c.rt.own q ∧ s'.data.dmem.get? q ≠ d.get? q)⟩ c' → post c') c.st

/-- **The thread runs from `c` to its first wait**, the others running as `I` allows between two segments: it is about
to load the word `H.wait` by an atomic instruction, the direction flag is clear, and `End` holds; or it is in
`E`, the states in which a start may end (`StartRefused`, say).
-/
def ThreadRun [Host] (E : MachineState → Prop) {X : Type} (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (End : OneThread X → Prop) (c : OneThread X) : Prop :=
  Eventually (fun c post ↦ ∃ F, ThreadSeg E rt K tb H I F c post)
    (fun c ↦ AtomicAt Host.exe [H.wait] c.st ∧ c.st.data.df = false ∧ End c) c

/-! ## A new thread -/

/-- The `@DTPOFF` operands of std's `CURRENT` and `ID` (`std::thread::current`). -/
def threadIdDtpoffLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"

/-- The `@DTPOFF` operand of std's own list of thread-local destructors, `DTORS`, 32 bytes. Std uses it only where the C
library has no `__cxa_thread_atexit_impl`. It is not the static `DTORS` that holds the guard's key (`dtorsKeyLabel`). -/
def dtorsListDtpoffLabel : Label :=
  "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@DTPOFF"

/-- **The thread-locals that a pool worker's code uses**, in the block at `tb`: `CURRENT`, `ID`, `SPAWN_HOOKS`,
`WORKER_ID`, `IN_TASK`, `SCRATCH`, and std's list of destructors. The creator's contract gives each of them to the
prover (`WorkersFresh`), so the made thread must have them all. -/
def tlsCells [Kraken.Labels] (tb : BitVec 64) (off : Nat) : List (BitVec 64 × Nat) :=
  [(tb + addrOf currentDtpoffLabel, 8), (tb + addrOf threadIdDtpoffLabel, 8), (spawnHooksCell tb, 16),
    (tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1), (scratchCell tb off, scratchCellBytes),
    (tb + addrOf dtorsListDtpoffLabel, 32)]

/-- **The thread-locals as the image holds them** (`.tdata` and `.tbss`): all zero, but `SPAWN_HOOKS`' state byte `1`
and `SCRATCH`'s fresh cell; each cell data memory that does not wrap around, and the cells pairwise apart. Nothing is
said of the value of the list of destructors: no proof reads it. -/
def TlsImageAt [Kraken.Labels] (tb : BitVec 64) (off : Nat) (d : DataMem) : Prop :=
  (∀ r ∈ tlsCells tb off, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2) ∧
    (tlsCells tb off).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    WordAt d (tb + addrOf currentDtpoffLabel) 8 0 ∧ WordAt d (tb + addrOf threadIdDtpoffLabel) 8 0 ∧
    WordAt d (spawnHooksCell tb) 8 0 ∧ WordAt d (spawnHooksCell tb + 8#64) 1 1 ∧
    WordAt d (tb + addrOf workerIdDtpoffLabel) 8 0 ∧ WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    ScratchAt d (scratchCell tb off) scratchEmpty

/-- The memory made for the thread: its thread-locals (`tlsCells`), and the `n` bytes of stack below its first RSP `sp`
with the return address at `sp`. -/
def ThreadMem [Kraken.Labels] (tb : BitVec 64) (off : Nat) (sp : BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  InWords (tlsCells tb off) q ∨ InRange (sp - BitVec.ofNat 64 n) (n + 8) q

/-- The stack that a pool worker's start uses below its first RSP: `worker_meets`
shows that it is enough. A job may need more; that is for the creator's attributes (`threadStack`, in the contract of
`pthread_create`). -/
def startStack (rt : Runtime) : Nat := max (rt.budget + 424) 552

/-- **A new thread's first state** `m`, with the runtime at `σ`: enough stack for its start (`startStack`; a premise,
not a way to stop), its argument in RDI, RSP `sp` (`8` modulo `16`), the direction flag clear, `n` bytes of stack, its
thread-locals as the image holds them and off the stack; its memory mapped and none of it the runtime's; the runtime in
place. -/
def ThreadEntry [Kraken.Labels] (rt : Runtime) (n off : Nat) (tb sp arg : BitVec 64) (σ : RtState) (m : MachineData) :
    Prop :=
  startStack rt ≤ n ∧ reg m .rdi = arg ∧ rspOf m = sp ∧ sp.toNat % 16 = 8 ∧ m.df = false ∧ n ≤ sp.toNat ∧
    sp.toNat + 8 ≤ 2 ^ 64 ∧ TlsImageAt tb off m.dmem ∧
    (∀ r ∈ tlsCells tb off, Apart r.1 r.2 (sp - BitVec.ofNat 64 n) (n + 8)) ∧
    (∀ q, ThreadMem tb off sp n q → (m.dmem.get? q).isSome ∧ ¬ σ.own q) ∧ RtAt rt σ m.dmem

/-- **The start routine at `start` meets `Did` and `Eff`**, from each first state that meets `P`, with what the creator
hands it (`H`) and `n` bytes of stack:

- HOWEVER THE OTHER THREADS RUN (`Others`), it reaches its first wait or a state in `E`, within its bytes, and at the
  first wait `Did` holds of the thread: all that its start does to its own bytes, to those handed over and to the shared
  words, and which bytes it changed itself (`wrote`);
- when no other thread runs between its segments, the runtime and the memory at its first wait are as `Eff` says.

What `Eff` says beyond `Did` cannot hold when the others run: that the live blocks, the runtime's memory and all other
memory are exactly as this thread left them. To place the start at the creation is to assume that a history exists in
which what the others did to THOSE during the start comes after it, with the same key numbers, block addresses and
owners (`SPAWN-ATOMIC`, case 3 at the head of this file). -/
def ThreadMeets [Host] (E : MachineState → Prop) (rt : Runtime) (K : PthreadKeys) (n off : Nat) (start : Int64) (X : Type)
    (P : (tb sp arg : BitVec 64) → RtState → DataMem → Prop) (H : (tb sp arg : BitVec 64) → RtState → DataMem → Hand X)
    (Did : (tb sp arg : BitVec 64) → RtState → DataMem → OneThread X → Prop)
    (Eff : (tb sp arg : BitVec 64) → RtState → DataMem → RtState → DataMem → Prop) : Prop :=
  ∀ tb sp arg σ m, ThreadEntry rt n off tb sp arg σ m → P tb sp arg σ m.dmem →
    let h := H tb sp arg σ m.dmem
    let c : OneThread X :=
      ⟨⟨m, start⟩, σ, fun q ↦ ThreadMem tb off sp n q ∨ h.own q, h.x0, fun _ ↦ False, fun _ ↦ False⟩
    ThreadRun E rt K tb h (Others rt K h) (Did tb sp arg σ m.dmem) c ∧
      ThreadRun E rt K tb h Alone (fun c' ↦ Eff tb sp arg σ m.dmem c'.rt c'.st.data.dmem) c

/-- The image's tables that a worker's start reads: `DTORS`' destructor, three `tls_index`es, the two vtables, and the
GOT slots. -/
def startTables [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf dtorsKeyLabel + 8#64, 8), (addrOf currentTlsIndexLabel, 16), (addrOf spawnHooksTlsIndexLabel, 16),
    (addrOf workerIdTlsIndexLabel, 16), (addrOf startVtableLabel, 32), (addrOf handleVtableLabel, 40)] ++
  ["pthread_key_create", "pthread_key_delete", "pthread_setspecific", "pthread_self", "pthread_setname_np", "memcpy",
    "free", "__cxa_thread_atexit_impl", "syscall", "__errno_location"].map fun l ↦ (gotAddr l, 8)

/-- **What the other threads may do to the two shared words**, from `x` and `d` to `x'` and `d'`; `x` counts the
references to the worker's `Thread` `t` that they hold:

- the count of `t` changes by what `x` changes, and `x` only goes down. The creator holds the one reference, in the join
  handle that it drops; no other thread sees `t` before the worker publishes its handle. So the count stays below
  `2 ^ 62` without a further assumption: it is at most `1` and the worker's own references;
- std's `DTORS`, once not `0`, stays as it is, and stays data memory. One instruction of the program writes it, the
  `lock cmpxchg` of `LazyKey::lazy_init`, from `0` only. Each worker's start is proved to keep this (`StartGuar`). -/
def StartRely [Kraken.Labels] (t : BitVec 64) (x : Nat) (d : DataMem) (x' : Nat) (d' : DataMem) : Prop :=
  x' ≤ x ∧ (∀ r, WordAt d t 8 (x + r) → WordAt d' t 8 (x' + r)) ∧
    (Mapped d (addrOf dtorsKeyLabel) 8 → Mapped d' (addrOf dtorsKeyLabel) 8) ∧
    ∀ v, v ≠ 0 → WordAt d (addrOf dtorsKeyLabel) 8 v → WordAt d' (addrOf dtorsKeyLabel) 8 v

/-- **What each segment of a worker's start does to the word that it shares with the other workers**: `DTORS`, once not
`0`, stays as it is. (The count that the start changes is that of its own `Thread`, which no other worker uses.) -/
def StartGuar [Kraken.Labels] (d d' : DataMem) : Prop :=
  (Mapped d (addrOf dtorsKeyLabel) 8 → Mapped d' (addrOf dtorsKeyLabel) 8) ∧
    ∀ v, v ≠ 0 → WordAt d (addrOf dtorsKeyLabel) 8 v → WordAt d' (addrOf dtorsKeyLabel) 8 v

/-- The 8-byte word at `a`. -/
def wordAddr (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-! The places of the worker whose start block is at `arg` in the memory `d`: its `Thread`, its closure, the pool, its
number, the pool's array, its entry in it, and its name. -/

def tOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d arg
def cloOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d (arg + 8#64)
def poolOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d (cloOf arg d + 32#64)
def numOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d (cloOf arg d + 40#64)
def arrOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d (poolOf arg d + BitVec.ofNat 64 poolWorkers)
def entryOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := arrOf arg d + numOf arg d * BitVec.ofNat 64 workerBytes
def nameOf (arg : BitVec 64) (d : DataMem) : BitVec 64 := wordAddr d (tOf arg d + 24#64)

/-- **The hand of a pool worker**, created with the start block at `arg` in the memory `d`. The block holds the
`Thread`, the closure and its vtable; the closure holds the pool at `32` and the worker's number at `40`.

- Its own: the start block, which it frees; and its entry of the pool's array, up to the `Once` word (12 bytes). The
  entry's third word, `parked`, is not its own.
- Read-only: the closure; the `Thread`'s id and name (bytes 16 to 40) and the name's bytes; the array's address and
  length; the image's tables (`startTables`).
- Shared: the count of the `Thread` and `DTORS`, under `StartRely`; the creator still holds `x0` references: `1` at the
  creation, `0` once it has dropped its join handle, so for each start after the setup's return.
- The start ends before the first load of the pool's generation. The hand says nothing after it. -/
def workerHand [Kraken.Labels] (x0 : Nat) (arg : BitVec 64) (d : DataMem) : Hand Nat where
  own := InWords [(arg, 24), (entryOf arg d, 12)]
  ro := InWords ([(cloOf arg d, 64), (tOf arg d + 16#64, 24), (nameOf arg d, wordOf d (tOf arg d + 32#64) 8),
    (poolOf arg d + BitVec.ofNat 64 poolWorkers, 16)] ++ startTables)
  atom := InWords [(tOf arg d, 8), (addrOf dtorsKeyLabel, 8)]
  x0 := x0
  rely := StartRely (tOf arg d)
  guar := StartGuar
  wait := (poolOf arg d, 8)

/-- **What a worker's start has done at its first wait, HOWEVER THE OTHER THREADS RAN**: the thread is at `c`, created
in the memory `d1` with the hand `H`, `t` its `Thread`, `num` its number, `e` its entry.

- `handle`: its entry holds its handle, and the entry's `Once` word is `0` (complete);
- `cells`: `CURRENT` is its `Thread`, `WORKER_ID` its number, `IN_TASK` is set; `scratch`: `SCRATCH` is as it was made,
  and not the runtime's;
- `count`: it holds two references to its `Thread`, `CURRENT`'s and the handle's, beside those that the others still
  hold (`c.aux`, at most the hand's `x0`);
- `key`: std's `DTORS` holds a key; if it held one at the creation, it is that one;
- `ro`: what it was given to read is as it was;
- `mine`: it has given the start block back, and kept the rest;
- `wrote`: it changed no byte itself but its own memory, the start block, the entry's 12 bytes, the count and `DTORS`
  (nor the runtime's memory, except as the runtime's functions do). Every other change since the creation is the
  others'.
-/
structure WorkerDidAt [Kraken.Labels] (H : Hand Nat) (t num e : BitVec 64) (n off : Nat) (tb sp arg : BitVec 64)
    (d1 : DataMem) (c : OneThread Nat) : Prop where
  handle : WordAt c.st.data.dmem e 8 t.toNat ∧ WordAt c.st.data.dmem (e + 8#64) 4 0
  cells : WordAt c.st.data.dmem (tb + addrOf currentDtpoffLabel) 8 (t + 16#64).toNat ∧
    WordAt c.st.data.dmem (tb + addrOf workerIdDtpoffLabel) 8 num.toNat ∧
    WordAt c.st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 1
  scratch : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → c.st.data.dmem.get? q = d1.get? q ∧ ¬ c.rt.own q
  count : c.aux ≤ H.x0 ∧ WordAt c.st.data.dmem t 8 (c.aux + 2)
  key : (∃ v, v ≠ 0 ∧ WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 v) ∧
    ∀ v, v ≠ 0 → WordAt d1 (addrOf dtorsKeyLabel) 8 v → WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 v
  ro : ∀ q, H.ro q → c.st.data.dmem.get? q = d1.get? q
  mine : ∀ q, c.mine q ↔ ThreadMem tb off sp n q ∨ InRange e 12 q
  wrote : ∀ q, c.wrote q → ThreadMem tb off sp n q ∨ InRange arg 24 q ∨ InRange e 12 q ∨ InRange t 8 q ∨
    InRange (addrOf dtorsKeyLabel) 8 q

/-- `WorkerDidAt`, for the worker whose start block is at `arg`. The contract of `pthread_create` fixes it, as it fixes
the hand. -/
abbrev WorkerDid [Kraken.Labels] (x0 n off : Nat) (tb sp arg : BitVec 64) (_ : RtState) (d1 : DataMem)
    (c : OneThread Nat) : Prop :=
  WorkerDidAt (workerHand x0 arg d1) (tOf arg d1) (numOf arg d1) (entryOf arg d1) n off tb sp arg d1 c

/-! ## What `pthread_create` takes -/

/-- **The blocks that a pool worker's argument owns**: the start block at `arg`, the closure, and the name's bytes. The
packet, which the closure names at `56`, and the `Thread` are NOT among them: after `pthread_create` returns, the
creator still drops its reference to each, and jumps on the count. -/
def workerGift (arg : BitVec 64) (d : DataMem) : List (BitVec 64 × Nat) :=
  [(arg, 24), (cloOf arg d, 64), (nameOf arg d, wordOf d (tOf arg d + 32#64) 8)]

/-- **The new thread's private memory**, which the runtime does not touch until the thread has finished with it: the
blocks `G` that `pthread_create` took, the `u` usable bytes of its stack with the return address at `sp`, and its word
`CURRENT`, with its storage at `tb`. -/
def ThreadPrivate [Kraken.Labels] (G : List (BitVec 64 × Nat)) (u : Nat) (sp tb q : BitVec 64) : Prop :=
  InWords G q ∨ InRange (sp - BitVec.ofNat 64 u) (u + 8) q ∨ InRange (tb + addrOf currentDtpoffLabel) 8 q

/-- **The new thread gets its number, and its private memory becomes the runtime's**: one step of the runtime's state
alone, from `σ` to `σ'`. The state now names the worker `i`: its thread-local storage `tb`, its record `t`. The caller
of `pthread_create` gives the gift away as a caller of `free` gives its block; the stack and `CURRENT` were never the
caller's. A block of `G` that the start has already freed is no longer live at `σ`, and its bytes are the runtime's: the
step leaves it so. From here on the runtime's own bytes tell the record (`Runtime.inv_tls`): `CURRENT`, or before the
start the block that the thread's argument points to. -/
def TakesThread [Kraken.Labels] (i : Nat) (tb t : BitVec 64) (G : List (BitVec 64 × Nat)) (u : Nat) (sp : BitVec 64)
    (σ σ' : RtState) : Prop :=
  (∀ q, σ'.own q ↔ σ.own q ∨ ThreadPrivate G u sp tb q) ∧ (σ'.live = σ.live.filter fun b ↦ !G.contains b) ∧
    (σ'.tls i = tb ∧ σ'.thr i = t) ∧ ∀ j, j ≠ i → σ'.tls j = σ.tls j ∧ σ'.thr j = σ.thr j

/-! ## `pthread_create` -/

/-- Bytes of a `pthread_attr_t` (x86-64 glibc). -/
def attrBytes : Nat := 56

/-- **What the thread library keeps for its caller.**

- `Init d a`: the attributes at `a` are initialized; `Size d a n`: they also ask for a stack of `n` bytes. Both read the attributes' bytes only.
- `Joinable σ d h`: `h` is the handle of a thread that was created and neither joined nor detached. It reads the runtime's memory only. -/
structure Attrs where
  Init : DataMem → BitVec 64 → Prop
  Size : DataMem → BitVec 64 → Nat → Prop
  init_of_size : ∀ d a n, Size d a n → Init d a
  init_frame : ∀ d d' a, Init d a →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    Init d' a
  size_frame : ∀ d d' a n, Size d a n →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → Size d' a n
  Joinable : RtState → DataMem → BitVec 64 → Prop
  join_frame : ∀ σ d d' h, Joinable σ d h → (∀ p, σ.own p → d'.get? p = d.get? p) → Joinable σ d' h

/-- The bytes of stack a new thread has below the RSP it is started with: enough for a job, whose budget is `Sw` and
which the pinned code enters `464` bytes below `thread_start`'s entry, and for the thread's code outside jobs, whose
calls of the runtime take `S` bytes at most `3424` below that entry (figures read off the pinned code, not proved). -/
def threadStack (S Sw : Nat) : Nat := max (Sw + 464) (S + 3424)

/-- **The usable bytes of a new thread's stack**, below the RSP of its start routine, for the nominal size `n` in the
attributes. THE EXTERNAL FACT ABOUT THE STACK: the library and the kernel keep at most `lib` bytes of the `n` (the
thread descriptor, the static thread-local storage, the alignment, the start routine's caller; the guard, if it is
inside). -/
def usableStack (lib n : Nat) : Nat := n - lib

/-- **A thread as `pthread_create` makes it**, from the caller's state `m` with the runtime at `σ`, in the memory `d1`
with the runtime at `σ1`: its block of thread-local storage at `tb`, entered with RSP `sp`
and `u` usable bytes of stack.
- The module's thread-locals are as the image holds them (`TlsImageAt`).
- They were the runtime's memory or not data memory before, and are the runtime's no longer.
- So were the thread's `u` usable bytes of stack and its return address, all data memory, off the thread-locals,
  `sp` being `8` modulo `16` (System V). -/
def ThreadMade [Kraken.Labels] (u off : Nat) (σ σ1 : RtState) (m : MachineData) (d1 : DataMem)
    (tb sp : BitVec 64) : Prop :=
  TlsImageAt tb off d1 ∧
    (∀ q, InWords (tlsCells tb off) q → (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ1.own q) ∧
    (sp.toNat % 16 = 8 ∧ u ≤ sp.toNat ∧ sp.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ q, InRange (sp - BitVec.ofNat 64 u) (u + 8) q →
        (d1.get? q).isSome ∧ (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ1.own q ∧ ¬ InWords (tlsCells tb off) q)

/-- What a thread did by its first wait: from the runtime `σ1` and memory `d1` it was made in, to `σ'` and `d'`. -/
abbrev ThreadEff : Type :=
  (tb sp arg : BitVec 64) → (σ1 : RtState) → (d1 : DataMem) → (σ' : RtState) → (d' : DataMem) → Prop

/-- **A contract whose run may end in `E`** instead of returning: `SpecOrStop` with `E` for the stop entries. -/
def SpecOrEnd [Host] (E : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ E st) ⟨m, entry⟩

/-- **`i` is the number that the next thread gets**: the first one after the dispatcher's that names no thread. -/
def NextThread (i : Nat) (σ : RtState) : Prop := 0 < i ∧ σ.tls i = 0 ∧ ∀ j, 0 < j → j < i → σ.tls j ≠ 0

/-- **`pthread_create(out, attr, start, arg)`** (RDI, RSI, RDX, RCX), with `S` bytes of stack, attributes that ask for
`n` bytes, the blocks that `arg` owns live (`workerGift`), and a start routine that, entered as `P` says with the hand
of a pool worker (`workerHand`), meets `Eff` (`ThreadMeets`); `K` is the thread library's
keys. `P`, the hand and `Eff` take the number of references to the worker's `Thread` that the creator
still holds: `1` at the creation, `0` for a start after the creator dropped its join handle. The premise is asked for
both.

EITHER IT FAILS: EAX is an error number, no thread exists, `arg`'s blocks stay the caller's, the live blocks are
unchanged, and `out` holds anything.

OR EAX IS `0`, and `out` holds a joinable handle. Then, in this order:
1. it made a thread (`ThreadMade`), changing for its caller only `out`, leaving the hole alone, taking nothing of the caller's (`NoGift`), the
   live blocks unchanged (the library's thread-local storage and stacks are never the allocator's blocks): `σ1` and
   `d1`. Its storage is at `tb`, not `0`. NO STATE NAMES THE THREAD YET: `σ1` has the threads of `σ` (`RtPost`);
2. the thread ran to its first wait (`Eff`), or it has not run at all: `σ2` and the memory at the return. The caller
   must be right in both cases. A start that is still open comes later, and is not part of this contract;
3. the thread gets its number, and its private memory becomes the runtime's (`TakesThread`): `arg`'s blocks, the stack
   and `CURRENT`. No byte changes. The number `i` is the one in the closure, the record the one in the start block. The
   library reads neither, so the caller proves that `i` is the next number (`NextThread`). From here on the caller owns
   none of that memory, so no contract and no footprint lets it write there. The other thread-locals stay outside the
   runtime's memory.
The caller sees the state after step 3 only: creation and gift are one step for it. The state also names the argument of
the thread, `arg`, so the record law (`Runtime.inv_rec`) holds of it.

The usable stack is enough for the worker: `threadStack S Sw ≤ usableStack lib n`. The caller must PROVE this: `n` is
what the pinned code asks for, computed from the environment; only `lib` is external.

Or the program ends in `E` (`SpecOrEnd`): the new thread's start reached such a state (`ThreadRun` allows it). Running out of
stack is NOT such a stop and is not covered.

`Eff` IS NOT ASSUMED: the caller proves the premise `ThreadMeets`, as a caller of `Once::call` proves its closure's
contract, and `P` at the made thread, in a memory `d1` and a runtime `σ1` of which it knows what the return says of them
too: the runtime is in place (`RtAt`) and took nothing of the caller's (`NoGift`). Trusted is the placement of the
thread's start, SPAWN-ATOMIC, and with it that the other threads keep the hand. THE HAND, THE GIFT AND `WorkerDid` ARE
FIXED HERE, not parameters: the hand lists what is trusted of the others, and `WorkerDid` is what the worker is proved
to have done WHATEVER the others do within it. `Eff` is the exact effect when nobody interferes; what it says beyond
`WorkerDid` (the live blocks, the runtime's memory and all other memory just as the worker left them) is what
SPAWN-ATOMIC adds: that what the others did to those during the start may be counted as done after it. -/
def PthreadCreateSpec [Host] (E : MachineState → Prop) (rt : Runtime) (K : PthreadKeys) (A : Attrs) (S Sw lib off : Nat)
    (start : Int64) : Prop :=
  ∀ (P : Nat → BitVec 64 → BitVec 64 → BitVec 64 → RtState → DataMem → Prop) (Eff : Nat → ThreadEff),
    (∀ x0 ≤ 1, ThreadMeets E rt K (threadStack S Sw) off start Nat (P x0) (fun _ _ arg _ d ↦ workerHand x0 arg d)
        (WorkerDid x0 (threadStack S Sw) off) (Eff x0)) →
      startStack rt ≤ threadStack S Sw → ∀ σ n, SpecOrEnd E (Kraken.label! "pthread_create")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      Mapped m.dmem (reg m .rdi) 8 ∧ NoWrap (reg m .rdi) 8 ∧ GotApart (reg m .rdi) 8 ∧ (reg m .rdi).toNat % 8 = 0 ∧
      (∀ q, InRange (reg m .rdi) 8 q → ¬ σ.own q ∧ ¬ scratchRet m S q) ∧
      A.Size m.dmem (reg m .rsi) n ∧ threadStack S Sw ≤ usableStack lib n ∧ reg m .rdx = start.toBitVec ∧
      (∀ b ∈ workerGift (reg m .rcx) m.dmem, b ∈ σ.live) ∧ NextThread (numOf (reg m .rcx) m.dmem).toNat σ ∧
      ∀ σ1 d1 tb sp, tb ≠ 0 → σ1.live = σ.live → SameThreads σ σ1 → SameOutside m.dmem d1 (fun q ↦ σ.own q ∨
        (m.dmem.get? q).isNone ∨ scratch m S q ∨ InRange (reg m .rdi) 8 q) → RtAt rt σ1 d1 → NoGift σ σ1 m →
        ThreadMade (usableStack lib n) off σ σ1 m d1 tb sp → P 1 tb sp (reg m .rcx) σ1 d1)
    (fun m m' ↦ m'.df = false ∧ HoleKept m m' ∧
      (((reg m' .rax).setWidth 32 ≠ 0 ∧ ∃ σ', RtPost rt S σ σ' (InRange (reg m .rdi) 8) m m' ∧
          NoGift σ σ' m ∧ σ'.live = σ.live) ∨
        ((reg m' .rax).setWidth 32 = 0 ∧ ∃ σ1 d1 tb sp σ2 σ', tb ≠ 0 ∧
          RtPost rt S σ σ1 (InRange (reg m .rdi) 8) m { m' with dmem := d1 } ∧ NoGift σ σ1 m ∧ σ1.live = σ.live ∧ HoleKept m { m' with dmem := d1 } ∧
          ThreadMade (usableStack lib n) off σ σ1 m d1 tb sp ∧
          (Eff 1 tb sp (reg m .rcx) σ1 d1 σ2 m'.dmem ∨ (σ2 = σ1 ∧ m'.dmem = d1)) ∧
          TakesThread (numOf (reg m .rcx) m.dmem).toNat tb (tOf (reg m .rcx) m.dmem) (workerGift (reg m .rcx) m.dmem)
            (usableStack lib n) sp σ2 σ' ∧ σ'.arg (numOf (reg m .rcx) m.dmem).toNat = reg m .rcx ∧
          (∃ h : BitVec 64, WordAt m'.dmem (reg m .rdi) 8 h.toNat ∧ A.Joinable σ' m'.dmem h) ∧ RtAt rt σ' m'.dmem)))

/-! ## The library calls that the setup makes itself -/

/-- A call of the C library as the System V ABI asks: the runtime in place, RSP `8` modulo `16`, the direction flag clear. -/
abbrev LibPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- The `n` bytes at `a` are the caller's data memory. -/
abbrev LibBytes (σ : RtState) (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧
    ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (a + BitVec.ofNat 64 i)

/-- What a call leaves that writes the bytes `G` for its caller, takes nothing and keeps the live blocks. -/
def LibRet [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ m'.df = false

/-- A call on the attributes at RDI: they are the caller's bytes, at a multiple of `8` as the type asks. -/
def AttrPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  LibPre rt S σ m ∧ LibBytes σ S m (reg m .rdi) attrBytes ∧ GotApart (reg m .rdi) attrBytes ∧ (reg m .rdi).toNat % 8 = 0

/-- **`pthread_attr_init(a)`**: EAX is `0` and the attributes are initialized, or EAX is an error number. -/
def AttrInitSpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_init") (AttrPre rt S σ)
    (fun m m' ↦ (∃ σ', LibRet rt S σ σ' (InRange (reg m .rdi) attrBytes) m m') ∧
      ((reg m' .rax).setWidth 32 = 0#32 → A.Init m'.dmem (reg m .rdi)))

/-- **`pthread_attr_setstacksize(a, n)`** (RDI, RSI): EAX is `0` and the attributes ask for `n` bytes, or EAX is an
error number and they are initialized as before. -/
def AttrSetStackSizeSpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_setstacksize") (fun m ↦ AttrPre rt S σ m ∧ A.Init m.dmem (reg m .rdi))
    (fun m m' ↦ (∃ σ', LibRet rt S σ σ' (InRange (reg m .rdi) attrBytes) m m') ∧
      (((reg m' .rax).setWidth 32 = 0#32 ∧ A.Size m'.dmem (reg m .rdi) (reg m .rsi).toNat) ∨
        ((reg m' .rax).setWidth 32 ≠ 0#32 ∧ A.Init m'.dmem (reg m .rdi))))

/-- **`pthread_attr_destroy(a)`**: any result. It ends no thread: a joinable handle stays one. -/
def AttrDestroySpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_attr_destroy") (fun m ↦ AttrPre rt S σ m ∧ A.Init m.dmem (reg m .rdi))
    (fun m m' ↦ ∃ σ', LibRet rt S σ σ' (InRange (reg m .rdi) attrBytes) m m' ∧
      ∀ h, A.Joinable σ m.dmem h → A.Joinable σ' m'.dmem h)

/-- **`pthread_detach(h)`** (RDI) of a joinable handle: any result, which the code does not read. The handle is the address of the
library's own record, which the call reads, so the contract says nothing of another word. -/
def DetachSpec [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "pthread_detach") (fun m ↦ LibPre rt S σ m ∧ A.Joinable σ m.dmem (reg m .rdi))
    (fun m m' ↦ ∃ σ', LibRet rt S σ σ' (fun _ ↦ False) m m')

/-- **`sysconf(_SC_PAGESIZE)`** (EDI `30`): a power of two below `2 ^ 63`, the kernel's page size. So the stack size that the setup
rounds with it does not become smaller. -/
def SysconfPageSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "sysconf") (fun m ↦ LibPre rt S σ m ∧ (reg m .rdi).toNat = 30)
    (fun m m' ↦ (∃ σ', LibRet rt S σ σ' (fun _ ↦ False) m m') ∧ ∃ j < 63, (reg m' .rax).toNat = 2 ^ j)

/-- **`dlsym(RTLD_DEFAULT, name)`** (RDI `0`, RSI) for `__pthread_get_minstack`: RAX is `0`, or the function's
address. -/
def DlsymMinStackSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "dlsym") (fun m ↦ LibPre rt S σ m ∧ reg m .rdi = 0 ∧
      LibBytes σ S m (reg m .rsi) minStackName.length ∧ BytesAt m.dmem (reg m .rsi) minStackName)
    (fun m m' ↦ (∃ σ', LibRet rt S σ σ' (fun _ ↦ False) m m') ∧
      (reg m' .rax = 0 ∨ reg m' .rax = (Kraken.label! minStackFnLabel).toBitVec))

/-- **`__pthread_get_minstack(attr)`**, if the C library has it: a size below `2 ^ 63`. An earlier run may have found it, so the
contract does not depend on a call of `dlsym`. -/
def MinStackSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  (Kraken.label! minStackFnLabel).toBitVec ≠ 0 → ∀ σ, Spec (Kraken.label! minStackFnLabel) (LibPre rt S σ)
    (fun m m' ↦ (∃ σ', LibRet rt S σ σ' (fun _ ↦ False) m m') ∧ (reg m' .rax).toNat < 2 ^ 63)

/-- **What the setup takes of the C library itself**, besides `pthread_create` and the contracts of `Contracts`. -/
structure SpawnLibc [Host] (rt : Runtime) (A : Attrs) (S : Nat) : Prop where
  attrInit : AttrInitSpec rt A S
  attrStack : AttrSetStackSizeSpec rt A S
  attrDestroy : AttrDestroySpec rt A S
  detach : DetachSpec rt A S
  sysconf : SysconfPageSpec rt S
  dlsym : DlsymMinStackSpec rt S
  minStack : MinStackSpec rt S

/-! ## The worker's start, and the stack -/

/-- The library functions that `thread_start` itself calls. -/
def Worker.Start.slots : List Label := ["pthread_setspecific", "pthread_self", "pthread_setname_np", "memcpy", "free"]

namespace Worker

/-- **What the creator owes a worker's start**, in the memory `d` where it is created with the start block at `arg`, the
runtime at `σ`, its thread-locals at `tb`, its RSP `sp` with `n` bytes of stack below:

- the block, live; its third word the closure's vtable; the closure's first words `0`; the count of the `Thread` one
  more than the creator's references; the entry's `Once` word incomplete; the worker's number below the array's
  length; the name, if there is one, at least one byte;
- the image: the vtables' calls, the GOT slots, the `tls_index`es' offset words `0`;
- the places of the hand (`workerHand`): data memory, none of it the runtime's, none of it the new thread's, and apart
  from each other; aligned words shared; the GOT slots off what the thread writes. -/
structure ReadyAt [Kraken.Labels] (H : Hand Nat) (t cl pool num arr e np : BitVec 64) (nl nT n off : Nat)
    (tb sp arg : BitVec 64) (σ : RtState) (d : DataMem) : Prop where
  live : (arg, 24) ∈ σ.live
  vt : WordAt d (arg + 16#64) 8 (addrOf startVtableLabel).toNat
  clo : WordAt d cl 8 0 ∧ WordAt d (cl + 16#64) 8 0 ∧ WordAt d (cl + 24#64) 8 0
  count : WordAt d t 8 (H.x0 + 1)
  once : WordAt d (e + 8#64) 4 3
  num : num.toNat < nT
  name : np ≠ 0#64 → 1 ≤ nl
  shim : WordAt d (addrOf startVtableLabel + 24#64) 8 (Kraken.label! startCallLabel).toBitVec.toNat
  handle : WordAt d (addrOf handleVtableLabel + 32#64) 8 (Kraken.label! handleClosureLabel).toBitVec.toNat
  slot : ∀ l ∈ Start.slots ++ ["pthread_key_create", "pthread_key_delete"],
    WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  tls : ∀ l ∈ [currentTlsIndexLabel, spawnHooksTlsIndexLabel, workerIdTlsIndexLabel], WordAt d (addrOf l + 8#64) 8 0
  mem : ∀ q, H.own q ∨ H.ro q ∨ H.atom q →
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ ThreadMem tb off sp n q
  thr : ∀ q, ThreadMem tb off sp n q → GotApart q 1
  ro : ∀ q, H.own q → ¬ H.ro q ∧ ¬ H.atom q
  atom : ∀ q, H.ro q → ¬ H.atom q
  got : ∀ q, H.own q ∨ H.atom q → GotApart q 1
  slotOff : ∀ q, H.ro q → ¬ TlsSlot q
  own_apart : Apart arg 24 e 12
  atom_apart : Apart t 8 (addrOf dtorsKeyLabel) 8
  align : t.toNat % 8 = 0 ∧ (addrOf dtorsKeyLabel).toNat % 8 = 0
  t_pos : t ≠ 0#64 ∧ t.toNat + 48 ≤ 2 ^ 64
  wrap : NoWrap e 12 ∧ NoWrap cl 64 ∧ NoWrap (pool + 576#64) 16 ∧
    NoWrap np (nl) ∧ ∀ r ∈ startTables, NoWrap r.1 r.2

/-- `ReadyAt`, for the hand and the places of a worker. -/
abbrev Ready [Kraken.Labels] (x0 n off : Nat) (tb sp arg : BitVec 64) (σ : RtState) (d : DataMem) : Prop :=
  ReadyAt (workerHand x0 arg d) (tOf arg d) (cloOf arg d) (poolOf arg d) (numOf arg d) (arrOf arg d) (entryOf arg d)
    (nameOf arg d) (wordOf d (tOf arg d + 32#64) 8) (wordOf d (poolOf arg d + 584#64) 8) n off tb sp arg σ d

/-- The thread-locals that a start changes: `CURRENT`, `ID`, `SPAWN_HOOKS`, `WORKER_ID` and `IN_TASK`. -/
abbrev started [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(tb + addrOf currentDtpoffLabel, 8), (tb + addrOf threadIdDtpoffLabel, 8), (spawnHooksCell tb, 16),
    (tb + addrOf workerIdDtpoffLabel, 8), (tb + addrOf inTaskDtpoffLabel, 1)]

/-- The others, which it leaves as the image made them: `SCRATCH`, and std's list of destructors. -/
abbrev idle [Kraken.Labels] (tb : BitVec 64) (off : Nat) : List (BitVec 64 × Nat) :=
  [(scratchCell tb off, scratchCellBytes), (tb + addrOf dtorsListDtpoffLabel, 32)]

/-- **What a worker's start did**, from the runtime `σ1` and the memory `d1` it was created in, to `σ'` and `d'`, when
no other thread ran, the creator holding `x0` references to the `Thread`: the runtime is in place, names the same
threads and left the hole alone, and only the runtime's bytes and the start block's, which it frees, may be
unmapped; the worker's handle is published, `WORKER_ID` and `IN_TASK`
are set, its `Thread`'s count is one higher; the live blocks are those of `σ1` without the start block, and the runtime
took nothing else; `SCRATCH` is as it was made; the memory changed only in the runtime's, the cells `started`, the
thread's stack, the start block, the count, the entry's first 12 bytes and `DTORS`. -/
structure RanAt [Kraken.Labels] (rt : Runtime) (x0 : Nat) (t num e : BitVec 64) (n off : Nat) (tb sp arg : BitVec 64)
    (σ1 : RtState) (d1 : DataMem) (σ' : RtState) (d' : DataMem) : Prop where
  rt : RtAt rt σ' d'
  threads : SameThreads σ1 σ'
  kept : KeptOff (fun q ↦ σ1.own q ∨ InRange arg 24 q) d1 d'
  published : WordAt d' e 8 t.toNat ∧ WordAt d' (e + 8#64) 4 0
  worker : WordAt d' (tb + addrOf workerIdDtpoffLabel) 8 num.toNat ∧
    WordAt d' (tb + addrOf inTaskDtpoffLabel) 1 1
  count : WordAt d' t 8 (x0 + 2)
  live : σ'.live = σ1.live.erase (arg, 24)
  own : ∀ q, σ'.own q → σ1.own q ∨ (d1.get? q).isNone ∨ InRange arg 24 q
  hole : ∀ q, InHole q → (d1.get? q).isNone → (d'.get? q).isNone
  scratch : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → d'.get? q = d1.get? q ∧ ¬ σ'.own q
  same : SameOutside d1 d' fun q ↦ σ1.own q ∨ (d1.get? q).isNone ∨ InWords (started tb) q ∨
    InRange (sp - BitVec.ofNat 64 n) (n + 8) q ∨ InRange arg 24 q ∨ InRange t 8 q ∨ InRange e 12 q ∨
    InRange (addrOf dtorsKeyLabel) 8 q

/-- `RanAt`, for the places of a worker. -/
abbrev Ran [Kraken.Labels] (rt : Runtime) (x0 n off : Nat) (tb sp arg : BitVec 64) (σ1 : RtState) (d1 : DataMem)
    (σ' : RtState) (d' : DataMem) : Prop :=
  RanAt rt x0 (tOf arg d1) (numOf arg d1) (entryOf arg d1) n off tb sp arg σ1 d1 σ' d'

end Worker

/-- **The pinned start routine of a pool worker meets its effect**, with the creator's reference to the `Thread` still held or
dropped. `Worker.Ready` is what the creator owes it, `WorkerDid` and `Worker.Ran` what it has done at its first wait. The set asked for is
`E = StartRefused`; a larger one follows (`WorkerStartSpec.mono`, `WorkerEnds.lean`). -/
def WorkerStartSpec [Host] (E : MachineState → Prop) (rt : Runtime) (K : PthreadKeys) (S Sw off : Nat) : Prop :=
  ∀ x0 ≤ 1, ThreadMeets E rt K (threadStack S Sw) off (Kraken.label! threadStartLabel) Nat
    (Worker.Ready x0 (threadStack S Sw) off) (fun _ _ arg _ d ↦ workerHand x0 arg d) (WorkerDid x0 (threadStack S Sw) off)
    (Worker.Ran rt x0 (threadStack S Sw) off)

/-- std's `key::unix::fail`, which reports that a pthread key could not be used and aborts. -/
def keyFailLabel : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local3key4unix4fail"

/-- `<Stderr as Write>::write_fmt`, which a worker's start calls only to report that no pthread key could be made. -/
def stderrFmtLabel : Label := "_RNvYNtNtNtNtCs8ZKwes1zzDd_3std3sys5stdio4unix6StderrNtNtNtCskADBYZwJmSU_4core2io5write5Write9write_fmtBa_"

/-- **A worker's start was refused**: the run is at the function that reports a failed `pthread_setspecific`, or at the one that prints a failed
`pthread_key_create`. Neither is a stop entry; std aborts after the message. -/
def StartRefused [Kraken.Labels] (st : MachineState) : Prop := st.pc = Kraken.label! keyFailLabel ∨ st.pc = Kraken.label! stderrFmtLabel

/-- **The stack is enough**: a job's stack holds a library call at the runtime's budget, and a worker's need and the `lib` bytes that the library
keeps are within 2 MiB, std's default size. A process that sets `RUST_MIN_STACK` is not covered. -/
def StackLeft (rt : Runtime) (S Sw lib : Nat) : Prop := rt.budget ≤ Sw ∧ threadStack S Sw + lib ≤ 2097152

end

end ProverAsm.Runtime.Spawn
