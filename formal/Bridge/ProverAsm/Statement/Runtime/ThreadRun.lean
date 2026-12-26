module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime

/-! # A new thread's code, from its start to its first wait

HELD DRAFT, not approved. `pthread_create` runs a routine on another thread. This file says what the pinned routine
must meet (`ThreadMeets`), as `OnceCallSpec` says it of its closure; `PthreadCreateSpec` takes it as a premise, so no
effect of pinned code is assumed.

The new thread runs on the same host, in the steps of lane A's machine: an instruction, or a library call taken as one
step of its contract. `__tls_get_addr` returns the block of the thread that calls it (`RtCallIn` at the thread's
`tb`), so the dispatcher's `TlsGetAddrSpec` says nothing of the new thread. The run is cut into segments, each ending
at an atomic access, at `Once::call` or at `free` (`ThreadSegEnd`), and the other threads run between two segments
(`Others`).

TRUSTED, `SPAWN-ATOMIC` (`TCB-runtime.md`): the other threads respect the `Hand`; and the run up to the first wait is
one step, at the return of `pthread_create` or later (`LATE-START`). What supports that placement is proved: the start
does its whole effect however the others run in between (the first half of `ThreadMeets`, `WorkerDid`).

## The placement: what it means to count the others' changes as done after the start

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
   OPEN: what the creator observes of a start during its later creations, and what the claims of a dispatch in flight
   observe of it.

If one of the reasons under 4 stops being true of the code, this file's claim is about a run that need not exist, and
`SPAWN-ATOMIC` must be stated anew. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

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
- `pthread_setspecific(key, v)`: `key` is live; EAX is `0`;
- `pthread_key_delete(key)`: `key` is live; EAX is `0`, and the other live keys stay live;
- `pthread_key_create(out, dtor)`: EAX is `0`, and the 4 bytes at `out` (RDI) hold a live key that was not live before.

All but `pthread_key_delete` keep every live key.

`STD-KEY` (`TCB-runtime.md`): a nonzero word at std's `DTORS` is a live key. `LazyKey` alone writes the word, once, with
a key it has just made, and no code deletes the key in it. `pthread_setspecific` therefore takes that word too. The
fact is used here and not carried through the run, because the contracts of the other library calls (`RtCallIn`) say
nothing of keys.

A failure of the last three is not described: std then prints a message and aborts. That the pinned code between the
failed call and the abort does so is not proved (decision 14 (c)). -/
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
    (fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ keep σ σ' m m') st post ∨
  ThreadCallIn rt "pthread_key_delete" Rd Wr no no (fun _ σ m ↦ K.Live σ m.dmem (keyArg m))
    (fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ K.Keep (· = keyArg m) σ σ' m m') st post ∨
  ThreadCallIn rt "pthread_key_create" Rd Wr no (fun m ↦ InRange (reg m .rdi) 4)
    (fun S σ m ↦ Mapped m.dmem (reg m .rdi) 4 ∧ NoWrap (reg m .rdi) 4 ∧ GotApart (reg m .rdi) 4 ∧
      ∀ q, InRange (reg m .rdi) 4 q → ¬ σ.own q ∧ ¬ scratchRet m S q)
    (fun σ σ' m m' ↦ (reg m' .rax).setWidth 32 = 0 ∧ keep σ σ' m m' ∧
      ∃ n, WordAt m'.dmem (reg m .rdi) 4 n ∧ K.Live σ' m'.dmem n ∧ ¬ K.Live σ m.dmem n) st post

/-- **The calls and the read by which a waiting worker sleeps**, each one step:

- `syscall(SYS_futex, a, FUTEX_WAIT_BITSET | FUTEX_PRIVATE_FLAG, v, NULL, …)` (RDI `202`, RSI `a`, RDX `137`, RCX `v`,
  R8 `0`), a futex WAIT without a time limit. The step speaks ONLY OF FINITE PREFIXES OF A RUN IN WHICH THE CALL
  RESUMES: if it returns, the state is as stated. It may return at any time, woken or not, and RAX is not stated, so the
  code that calls it must be right for a wake-up without a cause. NOT CLAIMED, here or by a proof that uses this step:
  that a wake ever reaches the thread, or that the call ever returns. It writes only the C library's memory (`errno`)
  and the stack. The kernel's own read of the word at `a` tells the caller nothing, so what the others do while the
  thread sleeps counts as done before the call or after it;
- `__errno_location()`: RAX is the address of the calling thread's `errno`, 4 bytes of data memory;
- one instruction that may also READ those 4 bytes. `ERRNO-OWN`, an OUTSIDE FACT of the C library (`TCB-runtime.md`),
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

/-- **One step of the thread** whose block of thread-local storage is at `tb`, reading `Rd` and writing `Wr`: a step of
`SegStepIn`, a library call of `RtCallIn` or `PthreadCallIn`, or a step of a waiting worker (`WaitStepIn`).

Two OUTSIDE FACTS about a new thread are used here, in the two cases of `RtCallIn`. No proof in this repository gives
them (`TCB-runtime.md`):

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
  SegStepIn exe rt Rd Wr st post ∨ RtCallIn rt tb Rd Wr st post ∨
    PthreadCallIn rt K Rd Wr st post ∨ WaitStepIn exe rt K tb Rd Wr st post

/-- **The end of a segment** of a new thread at `st`, with the footprint `Rd`, `Wr`: `oR` and `oW` are the bytes that
the other threads may read and write, `Sh` those that the thread may share. The next boundary, given the bytes freed,
meets `G`, and is

- here (a cut); or
- after an atomic instruction (`AtomicAt`) on an aligned word that no other thread may write, and that none may read
  unless the instruction only reads it; or
- after a call of `Once::call`, its closure's run included, that may also touch the bytes `X`: no other thread may write
  them, nor read them when the closure runs. This is the worker's call on its own entry, so in one piece; the claims'
  calls are `SegEnd`'s, in three; or
- after a call of `free` (`FreeIn`). -/
def ThreadSegEnd [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr oR oW Sh : BitVec 64 → Prop)
    (st : MachineState) (G : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  G (fun _ ↦ False) st ∨
  (∃ a, AlignedWords [a] ∧ (∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q) ∧ AtomicAt exe [a] st ∧
    (((∀ q, InRange a.1 a.2 q → ¬ oR q) ∧ step1 exe st (G fun _ ↦ False)) ∨
      step1In exe (fun q ↦ Rd q ∨ InRange a.1 a.2 q) Wr st (G fun _ ↦ False))) ∨
  (∃ X : BitVec 64 → Prop, (∀ q, X q → Sh q ∧ ¬ oW q) ∧
    (WordAt st.data.dmem (reg st.data .rdi) 4 3 → ∀ q, X q → ¬ oR q) ∧
    OnceCallIn exe rt (fun q ↦ Rd q ∨ X q) (fun q ↦ Wr q ∨ X q) st (G fun _ ↦ False)) ∨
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
(`ThreadSegEnd`; the shared words are touched there only), or to a stop entry. The segment leaves what `SegLeft` says;
`wrote` takes the bytes that it changed; and `post` holds of each state that the others may leave (`I`). -/
def ThreadSeg [Host] {X : Type} (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (F : Reach) (c : OneThread X) (post : OneThread X → Prop) : Prop :=
  let d := c.st.data.dmem
  (∀ q, F.rd q ∨ F.wr q → (d.get? q).isSome ∧ ¬ c.rt.own q) ∧ (∀ q, F.rd q → (c.mine q ∨ H.ro q) ∧ ¬ TlsSlot q) ∧
    (∀ q, F.wr q → c.mine q) ∧
    Eventually (ThreadStep Host.exe rt K tb F.rd F.wr)
      (fun s ↦ AtStop s ∨ ThreadSegEnd Host.exe rt F.rd F.wr (fun q ↦ ¬ c.mine q ∧ ¬ H.atom q)
        (fun q ↦ ¬ c.mine q ∧ ¬ H.ro q ∧ ¬ H.atom q) (fun q ↦ c.mine q ∨ H.atom q) s fun fr s' ↦ ∃ σ' ks,
          SegLeft rt K H c fr s' σ' ks ∧
          ∀ c', I ⟨s', σ', fun q ↦ c.mine q ∧ ¬ fr q, c.aux, ks, fun q ↦ c.wrote q ∨
            ((d.get? q).isSome ∧ ¬ c.rt.own q ∧ s'.data.dmem.get? q ≠ d.get? q)⟩ c' → post c') c.st

/-- **The thread runs from `c` to its first wait**, the others running as `I` allows between two segments: it is about
to load the word `H.wait` by an atomic instruction, the direction flag is clear, and `End` holds; or it has stopped.
-/
def ThreadRun [Host] {X : Type} (rt : Runtime) (K : PthreadKeys) (tb : BitVec 64) (H : Hand X)
    (I : OneThread X → OneThread X → Prop) (End : OneThread X → Prop) (c : OneThread X) : Prop :=
  Eventually (fun c post ↦ ∃ F, ThreadSeg rt K tb H I F c post)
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

- HOWEVER THE OTHER THREADS RUN (`Others`), it reaches its first wait or a stop entry, within its bytes, and at the
  first wait `Did` holds of the thread: all that its start does to its own bytes, to those handed over and to the shared
  words, and which bytes it changed itself (`wrote`);
- when no other thread runs between its segments, the runtime and the memory at its first wait are as `Eff` says.

What `Eff` says beyond `Did` cannot hold when the others run: that the live blocks, the runtime's memory and all other
memory are exactly as this thread left them. To place the start at the creation is to assume that a history exists in
which what the others did to THOSE during the start comes after it, with the same key numbers, block addresses and
owners (`SPAWN-ATOMIC`, case 3 at the head of this file). -/
def ThreadMeets [Host] (rt : Runtime) (K : PthreadKeys) (n off : Nat) (start : Int64) (X : Type)
    (P : (tb sp arg : BitVec 64) → RtState → DataMem → Prop) (H : (tb sp arg : BitVec 64) → RtState → DataMem → Hand X)
    (Did : (tb sp arg : BitVec 64) → RtState → DataMem → OneThread X → Prop)
    (Eff : (tb sp arg : BitVec 64) → RtState → DataMem → RtState → DataMem → Prop) : Prop :=
  ∀ tb sp arg σ m, ThreadEntry rt n off tb sp arg σ m → P tb sp arg σ m.dmem →
    let h := H tb sp arg σ m.dmem
    let c : OneThread X :=
      ⟨⟨m, start⟩, σ, fun q ↦ ThreadMem tb off sp n q ∨ h.own q, h.x0, fun _ ↦ False, fun _ ↦ False⟩
    ThreadRun rt K tb h (Others rt K h) (Did tb sp arg σ m.dmem) c ∧
      ThreadRun rt K tb h Alone (fun c' ↦ Eff tb sp arg σ m.dmem c'.rt c'.st.data.dmem) c

end

end ProverAsm.Runtime
