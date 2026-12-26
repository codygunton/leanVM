module

public import Bridge.ProverAsm.Statement.Runtime.WorkerHand

/-! # `pthread_create`, and a start that comes later

HELD DRAFT r10, not approved, on rc14's text. `pthread_create` takes the blocks that its argument owns, its thread may
start at the return or later (`LateStart`), and two assumptions about the C library have names (`ThreadView`).
Everything here is about the C library and the kernel; the new thread's own code is pinned, and its effect is a premise
that is proved (`ThreadMeets`). -/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64

@[expose] public section

/-- Bytes of a `pthread_attr_t` (x86-64 glibc). -/
def attrBytes : Nat := 56

/-- **What thread attributes hold**, in the library's own layout: `Init d a`, they are initialized; `Size d a n`, they
also ask for a stack of `n` bytes. Both read the attributes' bytes only. -/
structure Attrs where
  Init : DataMem → BitVec 64 → Prop
  Size : DataMem → BitVec 64 → Nat → Prop
  init_of_size : ∀ d a n, Size d a n → Init d a
  init_frame : ∀ d d' a, Init d a →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    Init d' a
  size_frame : ∀ d d' a n, Size d a n →
    (∀ i < attrBytes, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → Size d' a n

/-- The bytes of stack a new thread has below the RSP it is started with: enough for a job, whose budget is `Sw` and
which the pinned code enters `464` bytes below `thread_start`'s entry, and for the thread's code outside jobs, whose
calls of the runtime take `S` bytes at most `3424` below that entry (figures of `e4-stack.py`, not proved). -/
def threadStack (S Sw : Nat) : Nat := max (Sw + 464) (S + 3424)

/-- **The usable bytes of a new thread's stack**, below the RSP of its start routine, for the nominal size `n` in the
attributes. THE EXTERNAL FACT ABOUT THE STACK: the library and the kernel keep at most `lib` bytes of the `n` (the
thread descriptor, the static thread-local storage, the alignment, the start routine's caller; the guard, if it is
inside). -/
def usableStack (lib n : Nat) : Nat := n - lib

/-- **A thread as `pthread_create` makes it**, from the caller's state `m` with the runtime at `σ`, in the memory `d1`
with the runtime at `σ1`: its block of thread-local storage at `tb`, entered with RSP `sp`
and `u` usable bytes of stack.
- The module's thread-locals are as the image holds them (`TlsImageAt`, WorkerHost's: `SCRATCH` among them).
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

/-- **`i` is the number that the next thread gets**: the first one after the dispatcher's that names no thread. -/
def NextThread (i : Nat) (σ : RtState) : Prop := 0 < i ∧ σ.tls i = 0 ∧ ∀ j, 0 < j → j < i → σ.tls j ≠ 0

/-- **`pthread_create(out, attr, start, arg)`** (RDI, RSI, RDX, RCX), with `S` bytes of stack, attributes that ask for
`n` bytes, the blocks that `arg` owns live (`workerGift`), and a start routine that, entered as `P` says with the hand
of a pool worker (`workerHand`, WorkerHost's), meets `Eff` (`ThreadMeets`, WorkerHost's); `K` is the thread library's
keys (`PthreadKeys`). `P`, the hand and `Eff` take the number of references to the worker's `Thread` that the creator
still holds: `1` at the creation, `0` for a start after the creator dropped its join handle. The premise is asked for
both.

EITHER IT FAILS: EAX is an error number, no thread exists, `arg`'s blocks stay the caller's, the live blocks are
unchanged, and `out` holds anything.

OR EAX IS `0`. Then, in this order:
1. it made a thread (`ThreadMade`), changing for its caller only `out`, taking nothing of the caller's (`NoGift`), the
   live blocks unchanged (the library's thread-local storage and stacks are never the allocator's blocks): `σ1` and
   `d1`. Its storage is at `tb`, not `0`. NO STATE NAMES THE THREAD YET: `σ1` has the threads of `σ` (`RtPost`);
2. the thread ran to its first wait (`Eff`), or it has not run at all: `σ2` and the memory at the return. The caller
   must be right in both cases. A start that is still open comes later (`LateStart`);
3. the thread gets its number, and its private memory becomes the runtime's (`TakesThread`): `arg`'s blocks, the stack
   and `CURRENT`. No byte changes. The number `i` is the one in the closure, the record the one in the start block. The
   library reads neither, so the caller proves that `i` is the next number (`NextThread`). From here on the caller owns
   none of that memory, so no contract and no footprint lets it write there. The other thread-locals stay outside the
   runtime's memory.
The caller sees the state after step 3 only: creation and gift are one step for it. The state also names the argument of
the thread, `arg`. So the record law (`Runtime.inv_rec`) follows for it from the other clauses (`rec_of_open`,
`rec_of_run`): the start block is the runtime's and holds the record, or `CURRENT` does.

The usable stack is enough for the worker: `threadStack S Sw ≤ usableStack lib n`. The caller must PROVE this: `n` is
what the pinned code asks for, computed from the environment; only `lib` is external.

Or the program stops (`SpecOrStop`): the new thread's start reached a stop entry (`ThreadRun` allows it). Running out of
stack is NOT such a stop and is not covered.

`Eff` IS NOT ASSUMED: the caller proves the premise `ThreadMeets`, as a caller of `Once::call` proves its closure's
contract, and `P` at the made thread, in a memory `d1` and a runtime `σ1` of which it knows what the return says of them
too: the runtime is in place (`RtAt`) and took nothing of the caller's (`NoGift`). Trusted is the placement of the
thread's start, SPAWN-ATOMIC, and with it that the other threads keep the hand. THE HAND, THE GIFT AND `WorkerDid` ARE
FIXED HERE, not parameters: the hand lists what is trusted of the others, and `WorkerDid` is what the worker is proved
to have done WHATEVER the others do within it. `Eff` is the exact effect when nobody interferes; what it says beyond
`WorkerDid` (the live blocks, the runtime's memory and all other memory just as the worker left them) is what
SPAWN-ATOMIC adds: that what the others did to those during the start may be counted as done after it. -/
def PthreadCreateSpec [Host] (rt : Runtime) (K : PthreadKeys) (A : Attrs) (S Sw lib off : Nat) (start : Int64) : Prop :=
  ∀ (P : Nat → BitVec 64 → BitVec 64 → BitVec 64 → RtState → DataMem → Prop) (Eff : Nat → ThreadEff),
    (∀ x0 ≤ 1, ThreadMeets rt K (threadStack S Sw) off start Nat (P x0) (fun _ _ arg _ d ↦ workerHand x0 arg d)
        (WorkerDid x0 (threadStack S Sw) off) (Eff x0)) →
      startStack rt ≤ threadStack S Sw → ∀ σ n, SpecOrStop (Kraken.label! "pthread_create")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      Mapped m.dmem (reg m .rdi) 8 ∧ NoWrap (reg m .rdi) 8 ∧ GotApart (reg m .rdi) 8 ∧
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
          RtPost rt S σ σ1 (InRange (reg m .rdi) 8) m { m' with dmem := d1 } ∧ NoGift σ σ1 m ∧ σ1.live = σ.live ∧
          ThreadMade (usableStack lib n) off σ σ1 m d1 tb sp ∧
          (Eff 1 tb sp (reg m .rcx) σ1 d1 σ2 m'.dmem ∨ (σ2 = σ1 ∧ m'.dmem = d1)) ∧
          TakesThread (numOf (reg m .rcx) m.dmem).toNat tb (tOf (reg m .rcx) m.dmem) (workerGift (reg m .rcx) m.dmem)
            (usableStack lib n) sp σ2 σ' ∧ σ'.arg (numOf (reg m .rcx) m.dmem).toNat = reg m .rcx ∧
          RtAt rt σ' m'.dmem)))

/-- **A thread that has not run can start now**: its memory and what it was handed are as its start needs them, in each
view of the runtime's state without the thread's private memory. THIS IS AN OBLIGATION, not an assumption: the pinned
code between the creation and the start must be proved to keep it. `d0` is the memory at the creation's return, `G` the
gift, `u` the usable stack, `N` the part of it that the start is promised; the worker is `i`: its thread-local storage,
record and number are the ones that the runtime's state names. -/
def MayStart [Kraken.Labels] (rt : Runtime) (P : BitVec 64 → BitVec 64 → BitVec 64 → RtState → DataMem → Prop)
    (i N u off : Nat) (G : List (BitVec 64 × Nat)) (sp arg : BitVec 64) (d0 : DataMem) (σ : RtState) (d : DataMem) :
    Prop :=
  tOf arg d = σ.thr i ∧ (numOf arg d).toNat = i ∧ ∀ σv, ThreadView rt i G u sp d0 σv σ d →
    P (σ.tls i) sp arg σv d ∧ ∃ m, m.dmem = d ∧ ThreadEntry rt N off (σ.tls i) sp arg σv m

/-- **The start of the worker `i` that comes after its creation, as one step** (`LATE-START`, part of `SPAWN-ATOMIC`):
from the runtime `σ` and the memory `d` to `σ'` and `d'`. The start runs from a view of `σ`, its effect is `Eff`, and
its private memory becomes the runtime's again.

TRUSTED: every thread that is open at its creation's return either never runs before the program ends, or starts so at
one point, which is no later than its first claim; `MayStart` holds there if the pinned code kept it; and the view
exists (`ThreadView`). NOT PROVED: that the dispatcher, which runs at the same time, leaves the worker's entry and the
array's address and length alone DURING the start. "As one step" assumes it. A start that frees its block before a later
call of the allocator hands that block out again must be placed before that call. For a start inside a dispatch the
step stands before the worker's first claim, and `Late` counts its changes at the END: they are moved past the claims,
which touch none of these bytes (`Disp.Barred`). That the step is one of `Late`'s changes from its own state on is
proved (`late_of_start`, for the effect that a worker's start is proved to have). -/
def LateStart [Kraken.Labels] (rt : Runtime) (Eff : ThreadEff) (i u : Nat) (G : List (BitVec 64 × Nat))
    (sp arg : BitVec 64) (d0 : DataMem) (σ : RtState) (d : DataMem) (σ' : RtState) (d' : DataMem) : Prop :=
  ∃ σv σ2, ThreadView rt i G u sp d0 σv σ d ∧ Eff (σ.tls i) sp arg σv d σ2 d' ∧
    TakesThread i (σ.tls i) (σ.thr i) G u sp σ2 σ' ∧ RtAt rt σ' d'

end

end ProverAsm.Runtime.Spawn
