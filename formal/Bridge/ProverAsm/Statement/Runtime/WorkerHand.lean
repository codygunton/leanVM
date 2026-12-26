module

public import Bridge.ProverAsm.Statement.Runtime.ThreadRun

/-! # The hand of a pool worker, and what its start does

HELD DRAFT, not approved. `pthread_create`'s contract (`PthreadCreateSpec`) uses this hand and no other: it lists what
`SPAWN-ATOMIC` trusts of the other threads between a worker's creation and its first wait. `WorkerDid` is what the start
is then PROVED to have done at that wait, however the others ran. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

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
- Shared: the count of the `Thread` and `DTORS`, under `StartRely`; the creator still holds one reference.
- The start ends before the first load of the pool's generation. The hand says nothing after it. -/
def workerHand [Kraken.Labels] (arg : BitVec 64) (d : DataMem) : Hand Nat where
  own := InWords [(arg, 24), (entryOf arg d, 12)]
  ro := InWords ([(cloOf arg d, 64), (tOf arg d + 16#64, 24), (nameOf arg d, wordOf d (tOf arg d + 32#64) 8),
    (poolOf arg d + BitVec.ofNat 64 poolWorkers, 16)] ++ startTables)
  atom := InWords [(tOf arg d, 8), (addrOf dtorsKeyLabel, 8)]
  x0 := 1
  rely := StartRely (tOf arg d)
  guar := StartGuar
  wait := (poolOf arg d, 8)

/-- **What a worker's start has done at its first wait, HOWEVER THE OTHER THREADS RAN**: the thread is at `c`, created
in the memory `d1` with the hand `H`, `t` its `Thread`, `num` its number, `e` its entry.

- `handle`: its entry holds its handle, and the entry's `Once` word is `0` (complete);
- `cells`: `CURRENT` is its `Thread`, `WORKER_ID` its number, `IN_TASK` is set; `scratch`: `SCRATCH` is as it was made,
  and not the runtime's;
- `count`: it holds two references to its `Thread`, `CURRENT`'s and the handle's, beside the at most one that the others
  still hold (`c.aux`);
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
  count : c.aux ≤ 1 ∧ WordAt c.st.data.dmem t 8 (c.aux + 2)
  key : (∃ v, v ≠ 0 ∧ WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 v) ∧
    ∀ v, v ≠ 0 → WordAt d1 (addrOf dtorsKeyLabel) 8 v → WordAt c.st.data.dmem (addrOf dtorsKeyLabel) 8 v
  ro : ∀ q, H.ro q → c.st.data.dmem.get? q = d1.get? q
  mine : ∀ q, c.mine q ↔ ThreadMem tb off sp n q ∨ InRange e 12 q
  wrote : ∀ q, c.wrote q → ThreadMem tb off sp n q ∨ InRange arg 24 q ∨ InRange e 12 q ∨ InRange t 8 q ∨
    InRange (addrOf dtorsKeyLabel) 8 q

/-- `WorkerDidAt`, for the worker whose start block is at `arg`. The contract of `pthread_create` fixes it, as it fixes
the hand. -/
abbrev WorkerDid [Kraken.Labels] (n off : Nat) (tb sp arg : BitVec 64) (_ : RtState) (d1 : DataMem)
    (c : OneThread Nat) : Prop :=
  WorkerDidAt (workerHand arg d1) (tOf arg d1) (numOf arg d1) (entryOf arg d1) n off tb sp arg d1 c

end

end ProverAsm.Runtime
