module

public import Bridge.ProverAsm.StatementX64.Rodata
public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.Hints
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Tables
public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime.Tls

/-!
# The loaded image and the statics at the entries

What the end statements take of the process's memory at a call of an entry, in three parts:

- `ImageData`: the loaded binary's bytes. The read-only tables (`proverRodata`) hold their bytes, and the
  relocated tables (`proverRelro`) their words: each item's bytes, a label's address, or a label's address
  minus its table's. It is a fact about the loader, of the kind sig-asm's `CallHyps` takes. Once
  `LinkedElfTheorems` proves it from the placement, it leaves the premises.
- `ImageApart`: the tables and the statics against the call's objects and the runtime. The input's areas,
  the output's struct, its buffer and the stack are apart from them. Their bytes are mapped, none of the
  runtime's, in no live heap block, and apart from its GOT slots. A loaded-image fact, as `ImageData` is.
- `StaticsOk`: the state of the program's statics and the dispatcher's thread-locals. Each static is as the
  image holds it (`proverData`'s initial items, `Fresh`) or as an earlier call left it: `TOPOLOGY`
  (`TopologyAt`), `POOL` (`PoolUninit` or `PoolReadyCore`), `g_pow`'s `TABLES` (`GPowTablesAt`), `bounded_dlog`'s
  `TABLE` (`DlogBuilt`: the baby table `GPow::dense(2^17 - 1)` and the giant step `g^(-2^17)`),
  `GLOBAL_PANIC_COUNT` (`NoPanic`), and `IN_TASK` clear. The end statements take it at the call and give it
  at the return (`ProveCorrectOn`), so the state an earlier call leaves is one the next call accepts.

`bounded_dlog::TABLE` (664 bytes) is a `OnceLock<(GPow, F64)>`: the table at `0` (`GPow`, 648 bytes:
`strides: Vec<F64>` at `0`, `index: Index` at `24`, `coarse: Index` at `80`, `first: [F64; 64]` at
`136`; `Index`, 56 bytes: `slots: Vec<(F64, u32)>` at `0` with 16-byte slots, `tags: Vec<u8>` at `24`,
`len` at `48`, both vectors of capacity and length the slot count), the giant step at `648`, the `Once`
word at `656` (`3` incomplete, the static's initial value; `0` complete).
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints LeanVM.Parameters

@[expose] public section

/-! ## The loaded binary's bytes -/

/-- The word of an item of the relocated table at `tbl`, at `a`: the item's bytes; the address of `l`
(8 bytes); or the address of `l` minus `tbl`'s, truncated to 32 bits (4 bytes). -/
def RelroItemAt [Kraken.Labels] (d : DataMem) (tbl a : BitVec 64) : BinaryBridge.RelroItem → Prop
  | .bytes bs => BytesAt d a bs
  | .sym l => ProverAsm.Runtime.WordAt d a 8 (Kraken.label! l).toBitVec.toNat
  | .rel32 l => ProverAsm.Runtime.WordAt d a 4 (((Kraken.label! l).toBitVec - tbl).setWidth 32).toNat

/-- The relocated table `t` holds its items from its label on. -/
def RelroAt [Kraken.Labels] (d : DataMem) (t : Label × List BinaryBridge.RelroItem) : Prop :=
  let a := (Kraken.label! t.1).toBitVec
  ∀ k (hk : k < t.2.length),
    RelroItemAt d a (a + BitVec.ofNat 64 ((t.2.take k).map BinaryBridge.RelroItem.size).sum) t.2[k]

/-- The relocated tables' regions: each label's address and its items' bytes. -/
def relroRegions [Kraken.Labels] (ts : List (Label × List BinaryBridge.RelroItem)) :
    List (BitVec 64 × Nat) :=
  ts.map fun t ↦ ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)

/-- The `tls_index` words of the thread-locals the code reaches local-dynamically (each `…@TLSLD` operand
of the pinned assembly, RDI at a `callq __tls_get_addr@PLT`): `parallel`'s `IN_TASK` and `WORKER_ID`,
the NTT's `SCRATCH`, `RandomState`'s `KEYS`, and `std`'s `SPAWN_HOOKS`, `LOCAL_PANIC_COUNT`, `CURRENT`,
the thread id and the destructors' list. -/
def tlsIndexSyms : List Label := [
    "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count17LOCAL_PANIC_COUNT0s_023___RUST_STD_INTERNAL_VAL@TLSLD",
    "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@TLSLD",
    "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@TLSLD",
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@TLSLD"]

/-- **The loaded binary's bytes** at the call: the read-only tables hold their bytes and the relocated
tables their words (`.rodata`, `.data.rel.ro`), as the loader maps them. The local-dynamic `tls_index`
words' offset word is a premise of its own (`LoaderTls`), not part of this. -/
def ImageData [Kraken.Labels] (m : MachineData) : Prop :=
  (∀ t ∈ proverRodata, TableDataAt m.dmem t) ∧ ∀ t ∈ proverRelro, RelroAt m.dmem t

/-- The C library's functions that the first call's setups (`TOPOLOGY`'s, `POOL`'s, the hash keys') and a new worker's
start call through a GOT slot, besides `runtimeSyms`: `__errno_location`; the files and the counts of cores; the
environment; the threads; a thread's name and the key of its destructors' guard. -/
def setupSlotSyms : List Label :=
  ["__errno_location", "read", "open64", "close", "lseek64", "fstat64", "stat64", "sched_getaffinity", "sysconf",
    "getenv", "strlen", "dlsym", "pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy",
    "pthread_create", "pthread_detach", "pthread_setspecific", "pthread_self", "pthread_setname_np",
    "pthread_key_create", "pthread_key_delete"]

/-- The two of the setups' functions that the C library may lack: weak symbols, whose slot then holds `0`. -/
def setupWeakSyms : List Label := ["getrandom", "statx"]

/-- **The setups' GOT slots** at the call: each of `setupSlotSyms` holds the function the loader binds (`SlotBound`),
and each of `setupWeakSyms` holds it or `0` (`WeakSlot`). The dynamic loader's, not the binary's bytes. -/
def SetupSlots [Kraken.Labels] (m : MachineData) : Prop :=
  (∀ l ∈ setupSlotSyms, SlotBound m l) ∧ ∀ l ∈ setupWeakSyms, WeakSlot m l

/-- The setups' GOT slots, 8 bytes each. -/
def setupSlotRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  (setupSlotSyms ++ setupWeakSyms).map fun l ↦ (gotAddr l, 8)

/-- The image's regions: the setups' GOT slots (`setupSlotRegions`), the `tls_index` words (16 read-only bytes per label:
the loader's on the assembly-level host, chosen witnesses on a linked ELF, where the linker relaxes the accesses), the
read-only tables, the relocated tables and the statics (`proverData`). -/
def imageRegions [Kraken.Labels] : List (BitVec 64 × Nat) :=
  setupSlotRegions ++ tlsIndexRegions (tlsIndexSyms.map addrOf) ++ tableRegions proverRodata ++
    relroRegions proverRelro ++ relroRegions proverData

/-- **The offset words of the thread-locals**, at the entry state `m`: in each `tls_index` that the pinned assembly
names (`tlsIndexSyms`), the offset word is `0`, so `__tls_get_addr` returns the thread's block itself. A `tls_index` is
two words that the linker reserves for the program's accesses. The linker sets the second, the offset, to `0`. The
dynamic loader fills in only the first, the module id, before the program runs, and nothing is said of it here. No code
of the program writes the two words. The premise names the labels and not the accesses in the placed code: a new
worker's thread also reads `CURRENT`'s, in functions of std that the theorem does not place. That the 16 bytes are data
memory and do not wrap around is `ImageSafe`'s.

Second part: no byte of a `tls_index` is in a static, so no write to a static changes an offset word. Two of
these labels may name one `tls_index`: a linker that keeps the accesses makes one for the whole program.

Both parts are an assumption about the model of these accesses, and no check of a linked file gives them: on a linked
ELF whose linker replaced the accesses, the file has no such word, and the labels name chosen addresses. -/
def LoaderTls [Kraken.Labels] (m : MachineData) : Prop :=
  (∀ l ∈ tlsIndexSyms, ProverAsm.Runtime.WordAt m.dmem (addrOf l + 8#64) 8 0) ∧
    ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p

/-! ## The image against the call's objects and the runtime -/

/-- The thread-locals the contracts name, as the link places them in the program's block of thread-local storage:
their `@DTPOFF`s and their sizes. `SCRATCH`, `WORKER_ID`, `IN_TASK`, `KEYS`, `SPAWN_HOOKS`. -/
def tlsCellOffs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(addrOf scratchDtpoffLabel, scratchCellBytes), (addrOf workerIdDtpoffLabel, 8), (addrOf inTaskDtpoffLabel, 1),
    (addrOf keysDtpoffLabel, keysBytes), (addrOf spawnHooksDtpoffLabel, 16)]

/-- **The image's sections are apart**: no byte of a read-only table is in a relocated table or a
static, no byte of a setup's GOT slot or of a relocated table is in a static,
the statics are pairwise apart, and so are the thread-locals
in their block (`tlsCellOffs`, by bytes: an offset may be negative, modulo `2 ^ 64`). (Two read-only
tables may share bytes: the linker merges equal constants.) A fact about the link, of `ImageData`'s kind. -/
def ImageSectionsApart [Kraken.Labels] : Prop :=
  (∀ p, InRegions (tableRegions proverRodata) p →
    ¬ InRegions (relroRegions proverRelro ++ relroRegions proverData) p) ∧
  (∀ p, InRegions (setupSlotRegions ++ relroRegions proverRelro) p → ¬ InRegions (relroRegions proverData) p) ∧
  Disjoint (relroRegions proverData) ∧
  tlsCellOffs.Pairwise fun a b ↦ ∀ p, InRange a.1 a.2 p → ¬ InRange b.1 b.2 p

/-- **The image is safe from the runtime**: its regions are mapped and do not wrap around, apart from the
runtime's GOT slots, none of the runtime's (`σ`), and in no live heap block; and its sections are apart
(`ImageSectionsApart`). -/
def ImageSafe [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  (∀ r ∈ imageRegions, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (r.1 + BitVec.ofNat 64 i)) ∧
    ImageSectionsApart

/-- **The call's objects** at the entry state `m`: the input's areas `R`, the output's struct at RSI, its
buffer (`cap` units of `unit` bytes at `buf`) and the `stackSize` bytes of stack with the return address. -/
def CallObjects (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat)
    (p : BitVec 64) : Prop :=
  R p ∨ InRange (reg m .rsi) 32 p ∨ InRange buf (unit * cap) p ∨
    InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p

/-- **The call's objects that a run writes**: the output's struct at RSI, its buffer and the `stackSize` bytes of stack
with the return address. The input's areas are only read. -/
def WrittenObjects (m : MachineData) (stackSize unit : Nat) (buf : BitVec 64) (cap : Nat) (p : BitVec 64) : Prop :=
  InRange (reg m .rsi) 32 p ∨ InRange buf (unit * cap) p ∨
    InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p

/-- **The image at the call**: safe from the runtime (`ImageSafe`) and apart from the call's objects. And the objects
that a run writes are apart from the runtime's GOT slots, which it calls through. The caller gives this: the slots are
the loaded program's, the objects its own. No check of the linked file gives it, and `GotOffStack` says it only of the
stack that the runtime's functions use. -/
def ImageApart [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) : Prop :=
  ImageSafe σ m.dmem ∧
    (∀ p, InRegions imageRegions p → ¬ CallObjects m stackSize unit R buf cap p) ∧
    ∀ p, WrittenObjects m stackSize unit buf cap p → GotApart p 1

/-! ## `bounded_dlog`'s `TABLE` -/

/-- An `Index`'s blocks: its slots' and its tags'. -/
structure IndexHdr where
  slots : BitVec 64
  tags : BitVec 64

/-- The blocks of an `Index` of `n` slots. -/
def IndexHdr.blocks (h : IndexHdr) (n : Nat) : List Region := [(h.slots, 16 * n), (h.tags, n)]

/-- A slot: the key's word, the exponent's `u32`. -/
def SlotAt (d : DataMem) (p : BitVec 64) (e : K × Nat) : Prop :=
  ProverAsm.Runtime.WordAt d p 8 e.1.lane.toNat ∧ ProverAsm.Runtime.WordAt d (p + 8#64) 4 e.2

/-- **The `Index` `t` at `a`**, in the blocks `h`: both vectors of capacity and length the slot count, the
slots and the tags in their blocks, the key count. -/
def IndexAt (d : DataMem) (a : BitVec 64) (h : IndexHdr) (t : Index) : Prop :=
  let n := t.slots.size
  VecHdrAt d a ⟨BitVec.ofNat 64 n, h.slots⟩ n ∧
    VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 n, h.tags⟩ n ∧ ProverAsm.Runtime.WordAt d (a + 48#64) 8 t.len ∧
    (∀ i (hi : i < n), SlotAt d (h.slots + BitVec.ofNat 64 (16 * i)) t.slots[i]) ∧
    t.tags.size = n ∧ BytesAt d h.tags t.tags.toList

/-- A `GPow`'s blocks: the strides' capacity and block, and its two indices'. -/
structure GPowHdr where
  cap : BitVec 64
  strides : BitVec 64
  index : IndexHdr
  coarse : IndexHdr

/-- The blocks of `GPow` `t` in `h`. -/
def GPowHdr.blocks (h : GPowHdr) (t : GPow) : List Region :=
  (h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size

/-- **The `GPow` `t` at `a`**, in the blocks `h`: the strides' vector (capacity not zero), the two indices,
the 64 first powers. -/
def GPowAt (d : DataMem) (a : BitVec 64) (h : GPowHdr) (t : GPow) : Prop :=
  VecHdrAt d a ⟨h.cap, h.strides⟩ t.strides.size ∧ h.cap ≠ 0 ∧
    (∀ j (hj : j < t.strides.size), ProverAsm.Runtime.WordAt d (h.strides + BitVec.ofNat 64 (8 * j)) 8 t.strides[j].lane.toNat) ∧
    IndexAt d (a + 24#64) h.index t.index ∧ IndexAt d (a + 80#64) h.coarse t.coarse ∧ t.first.size = 64 ∧
    ∀ i (hi : i < t.first.size), ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 (136 + 8 * i)) 8 t.first[i].lane.toNat

/-- **`bounded_dlog`'s `TABLE` built**, its blocks at `h`: the `Once` word `0` (complete), the baby table
`GPow::dense(2^17 - 1)` (`dlogBaby`) at `0`, the giant step `g^(-2^17)` (`Exec.giant`) at `648`, the
table's blocks live heap blocks, pairwise apart and apart from `TABLE`. -/
def DlogBuilt [Kraken.Labels] (σ : RtState) (d : DataMem) (h : GPowHdr) : Prop :=
  let a := addrOf Build.X64.dlogTableLabel
  ProverAsm.Runtime.WordAt d (a + 656#64) 4 0 ∧ GPowAt d a h dlogBaby ∧
    ProverAsm.Runtime.WordAt d (a + 648#64) 8 LeanVM.Prover.Exec.giant.lane.toNat ∧
    BlocksLive σ d (h.blocks dlogBaby) ∧ Disjoint ((a, 664) :: h.blocks dlogBaby)

/-! ## The statics' state -/

/-- **`SCRATCH`'s offset**, as the code adds it to the thread's block: its `…@DTPOFF` operand's value
(`scratchDtpoffLabel`), as a number below `2 ^ 64`. A linker that relaxes the access to the thread pointer gives a
negative offset, here modulo `2 ^ 64`: `scratchCell tb hostScratchOff` is then the code's own address too, as its
addition is modulo `2 ^ 64`. -/
def hostScratchOff [Kraken.Labels] : Nat := (addrOf scratchDtpoffLabel).toNat

/-- **The dispatcher's `WORKER_ID`**, where the code reads it: its block of thread-local storage at `tb` plus the
`…@DTPOFF` operand's value (`workerIdDtpoffLabel`). -/
def hostWorkerCell [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf workerIdDtpoffLabel

/-- **The dispatcher's thread-local cells**, with its block of thread-local storage at `tb`, its
`WORKER_ID` at `cell` and the NTT's `SCRATCH` at `@DTPOFF` `off`: `SCRATCH`'s cell, `WORKER_ID`'s word,
`IN_TASK`'s byte, `RandomState`'s `KEYS` and `std`'s `SPAWN_HOOKS`. -/
abbrev TlsCells [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell tb off) scratchCellBytes p ∨ InRange cell 8 p ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRange (keysCell tb) keysBytes p ∨
    InRange (spawnHooksCell tb) 16 p

/-- A static as the image holds it: its start-of-program items (`proverData`: bytes, `.bss` zeros, or
relocated words). -/
def Fresh [Kraken.Labels] (d : DataMem) (l : Label) : Prop :=
  ∀ t ∈ proverData, t.1 = l → RelroAt d t

/-- **The workers' scratches**, one for each of the threads that has run a pass: the thread's block of thread-local
storage and its scratch's line (`TlsScratch`'s `tbs i` and `lines i`). -/
abbrev ScratchList := List (BitVec 64 × BitVec 64 × Nat)

/-- The scratches of `T` workers. -/
def scratchedOf (sc : Commit.X64.Scratches) (T : Nat) : ScratchList := (List.range T).map fun i ↦ (sc.tbs i, sc.lines i)

/-- **The `SCRATCH` at `cell` holds `line`**: its `Vec<Line>`'s capacity and buffer (`ScratchAt`'s words at `8` and
`16`) are `line`'s. -/
def HoldsLine (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) : Prop :=
  ProverAsm.Runtime.WordAt d (cell + 8#64) 8 line.2 ∧ ProverAsm.Runtime.WordAt d (cell + 16#64) 8 line.1.toNat

/-- **A byte that `L`'s scratches released**: a byte of a line in `L`, and of no line that one of `L`'s scratches holds
in `d` (`HoldsLine`). A pass that needs a longer line gives the old block back to the allocator. If the new line is the
old block grown in place, or takes some of its bytes, those bytes are the new line's: they are not released. -/
def ReleasedLine (off : Nat) (L : ScratchList) (d : DataMem) (p : BitVec 64) : Prop :=
  (∃ s ∈ L, InRange (lineBlock s.2).1 (lineBlock s.2).2 p) ∧
    ∀ s ∈ L, ∀ line, HoldsLine d (scratchCell s.1 off) line → ¬ InRange (lineBlock line).1 (lineBlock line).2 p

/-- **The scratches `L` are off the bytes `H`**: no byte of a scratch, its `SCRATCH` cell or its line, is one of
them. -/
def ScratchesOff (off : Nat) (L : ScratchList) (H : BitVec 64 → Prop) : Prop :=
  ∀ s ∈ L, ∀ p, InScratch (scratchCell s.1 off) s.2 p → ¬ H p

/-- **The workers' `SCRATCH` cells are off the dispatcher's thread-local cells** (`TlsCells`), the dispatcher's block of
thread-local storage being at `tb`: a worker's block is another thread's. -/
def WorkersOffTls [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (L : ScratchList) : Prop :=
  ∀ s ∈ L, s.1 ≠ tb → ∀ p, InRange (scratchCell s.1 off) scratchCellBytes p → ¬ TlsCells tb cell off p

/-- **The memory of the pool's threads**, for `T` workers with their blocks of thread-local storage at `tbs`. Worker `0` is
the dispatcher; for each other worker, started or not (it may start during this call):
- its thread record (`RtState.thr`) and its thread-local words (`ThreadWord`) are in the statics' memory `M`, so off the
  call's objects;
- its words are none of the dispatcher's thread-local cells (`TlsCells`), which the call writes;
- its `WORKER_ID` does not wrap around, and what its start writes in its block (`startLocals`) is no worker's `WORKER_ID`.
With one worker it says nothing. The rest of what a dispatch asks of this memory follows from the other premises
(`startReady_of_entry`, `workerMem_apart`). -/
def WorkersMem [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (tb cell : BitVec 64) (off : Nat)
    (M : BitVec 64 → Prop) : Prop :=
  ∀ i, 0 < i → i < T →
    (∀ p, InRange (σ.thr i) threadBytes p ∨ ThreadWord tbs i p → M p) ∧
    (∀ p, ThreadWord tbs i p → ¬ TlsCells tb cell off p) ∧
    NoWrap (tbs i + addrOf workerIdDtpoffLabel) 8 ∧
    ∀ l ∈ startLocals, ∀ p, InRange (tbs i + addrOf l.1) l.2 p →
      ∀ w, 0 < w → w < T → ¬ InRange (tbs w + addrOf workerIdDtpoffLabel) 8 p

/-- **The tables' heap blocks are none of the pool's**, for `T` workers: no byte of the pool's memory (`PoolMem`: the
`Pool`, the workers' array, the parker words) or of a worker's thread record is one of `TABLES`' buffers or of the blocks
of `TABLE`. Each is a heap block of its own; no other premise says so. A dispatch and a worker's late start write the pool's
memory and the records, and the tables must stay as they are (`Contract.Layout.BuildPre` asks it). -/
def TablesOffPool [Kraken.Labels] (σ : RtState) (pool wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  ∀ p, PoolMem pool wp T d p ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes p) →
    ¬ InRegions (Build.X64.gPowBlocks d) p ∧ ∀ h, DlogBuilt σ d h → ¬ InRegions (h.blocks dlogBaby) p

/-- **The statics and the dispatcher's thread-locals**, with the runtime at `σ`, the dispatcher's block of
thread-local storage at `tb`, its `WORKER_ID` at `cell` and `SCRATCH` at `@DTPOFF` `off`, the memory they
hold outside the image within `M`. Each static is fresh (`Fresh`: as the image holds it) or as an earlier
call left it:

- `TOPOLOGY` fresh, or detected with `T` workers, a number of 64 bits (`TopologyAt`): its setup leaves it so, and the
  pool's setup asks it;
- `POOL` fresh (`PoolUninit`), with the dispatcher's `WORKER_ID` `0` and its `SCRATCH` holding a line or
  none (`TlsScratch` for the one thread), and no pool worker created yet (`σ.tls i = 0`); or the pool between two dispatches (`PoolReadyCore`, which carries the
  scratches and `WORKER_ID`) with the image off the pool's memory (`RodataSafe`). With two threads or more the `Pool`
  is then at a multiple of 128 and its entry is closed (`PoolPre.align`, `PoolPre.closed`), and each worker has
  its thread (`σ.tls i ≠ 0`), as its setup and each dispatch leave them;
  and `SPAWN_HOOKS` is data memory: nothing reads it then, but it is in `M`, and the runtime, which may take memory that
  was unmapped, must not take it. With one thread it states no pool, whatever `POOL` holds, since no code reads it;
- `g_pow`'s `TABLES` not built or built (`GPowTablesAt`, which states both);
- `bounded_dlog`'s `TABLE` fresh or built (`DlogBuilt`);
- no thread panicking (`NoPanic`), and `IN_TASK` clear (the dispatcher is not inside a pool task);
- `RandomState`'s thread-local `KEYS` (24 bytes: the keys and the state byte, any value) data memory
  that does not wrap around;
- `std`'s `ENV_LOCK` free. This is the state between two uses of the environment, at the entry and at a return; that the
  lock is free at each lookup inside the call (`EnvLockAt`) is proved there, not assumed;
- the statics of `hashmap_random_keys` unused or as an earlier use of `std` leaves them, by the caller too
  (`RandomStatics`: `DEVICE` uninitialized or holding an initialized descriptor, the two flags a `bool`; it does not
  say what the descriptor names or that it is open). Every call may reach it, by `RandomState::new` or by `TOPOLOGY`'s
  setup. `OS_FUNCTIONS`, which it may write, may hold any value;
- while the pool is not set up, what its setup asks beside: `WORKER_ID` does not wrap around (`PoolReadyCore` states it
  of a pool that is set up; no other premise gives it), and `std`'s private statics are unused or as an earlier use of
  `std` leaves them, by the caller too (`StdUsable`; `SPAWN_HOOKS`' 16 bytes data memory that does not wrap around).

`L` lists the scratches of the threads that have one: the dispatcher's, or the pool's workers'. No byte of them is one
of the pool's memory, of `TABLES`' buffers or of `TABLE`'s blocks (`ScratchesOff`), and the workers' cells are off the
dispatcher's thread-local cells (`WorkersOffTls`): `TlsScratch` separates the scratches only from each other, from the
runtime's memory and from their own lines, and a dispatch asks for more (`SharedApart`). The tables' blocks are none of
the pool's (`TablesOffPool`).

`M` holds the dispatcher's thread-locals (`TlsCells`), the scratches' lines, the
pool's memory (`PoolMem`), its threads' memory (`WorkersMem`), `TABLES`' buffers (`gPowBlocks`) and `TABLE`'s blocks. Each disjunct is the state
the image gives or a state a return of the entries leaves: no call leaves a static mid-initialization (a
`Once` stores `COMPLETE` last, and a panic ends the run at a stop entry). -/
def StaticsOk [Kraken.Labels] (σ : RtState) (tb cell : BitVec 64) (off : Nat) (L : ScratchList)
    (M : BitVec 64 → Prop) (d : DataMem) : Prop :=
  (Fresh d topologyLabel ∨ ∃ T < 2 ^ 64, TopologyAt T d) ∧
    ((PoolUninit d ∧ Fresh d poolLabel ∧ ProverAsm.Runtime.WordAt d cell 8 0 ∧ NoWrap cell 8 ∧
        StdUsable tb d ∧ Mapped d (spawnHooksCell tb) 16 ∧ NoWrap (spawnHooksCell tb) 16 ∧
        (∀ i, 0 < i → σ.tls i = 0) ∧ ∃ line, TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d ∧
          (∀ p, InRange (lineBlock line).1 (lineBlock line).2 p → M p) ∧ L = [(tb, line)]) ∨
      ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ Commit.X64.PoolReadyCore σ T pool wp cell sc d ∧
        RodataSafe σ pool wp T d imageRegions ∧
        (∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p → M p) ∧ L = scratchedOf sc T ∧
        ScratchesOff off L (PoolMem pool wp T d) ∧ WorkersOffTls tb cell off L ∧
        WorkersMem σ T sc.tbs tb cell off M ∧ TablesOffPool σ pool wp T d ∧
        (∀ i, 0 < i → i < T → σ.tls i ≠ 0) ∧ Mapped d (spawnHooksCell tb) 16) ∧
    Build.X64.GPowTablesAt σ d ∧
    ((∀ p, InRegions (Build.X64.gPowBlocks d) p → M p) ∧
      ScratchesOff off L (InRegions (Build.X64.gPowBlocks d))) ∧
    (Fresh d Build.X64.dlogTableLabel ∨
      ∃ h, DlogBuilt σ d h ∧ (∀ p, InRegions (h.blocks dlogBaby) p → M p) ∧
        ScratchesOff off L (InRegions (h.blocks dlogBaby))) ∧
    NoPanic d ∧ ProverAsm.Runtime.WordAt d (addrOf envLockLabel) 4 0 ∧ RandomStatics d ∧
    ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    Mapped d (keysCell tb) keysBytes ∧ NoWrap (keysCell tb) keysBytes ∧
    ∀ p, TlsCells tb cell off p → M p

/-- **The memory of the program's statics** that a call may write, the statics holding `M`: the statics
themselves (`proverData`'s regions: `TOPOLOGY`, `POOL`, `TABLES`, `bounded_dlog`'s `TABLE`, …) and the
memory they hold (`M`, `StaticsOk`'s: the dispatcher's thread-locals, `KEYS`, the pool's memory, the
tables' blocks). It takes every writable static the code names (`.data`, `.bss`), not only those a run
writes: a list of the written ones would make the statement false if it missed one. The relocated
tables (`.data.rel.ro`, `proverRelro`) are not among them: no run writes them. -/
def StaticsMem [Kraken.Labels] (M : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  M p ∨ InRegions (relroRegions proverData) p

/-! ## The entries' image premise and the state they leave -/

/-- **The statics' memory is the program's**: no byte of `M` is the runtime's, a byte of a GOT slot or
a byte of the image. The statics keep the blocks they point to live; the GOT is never handed out; the
thread-local storage block is the loader's. -/
def StaticsMemSafe [Kraken.Labels] (σ : RtState) (M : BitVec 64 → Prop) : Prop :=
  ∀ p, M p → ¬ σ.own p ∧ GotApart p 1 ∧ ¬ InRegions imageRegions p

/-- **What the entries take of the image, the statics and the heap** with the runtime at `σ`, at the
entry state `m`, for a call with `stackSize` bytes of stack, the input's areas `R` and a buffer of `cap`
units of `unit` bytes at `buf`: the image at the call (`ImageApart`), the statics as `StaticsOk` with
their scratches `L` and their memory in `M`, `M` apart from the call's objects and the program's
(`StaticsMemSafe`), and the live heap blocks' bytes within `Lv`, apart from the stack and from the dispatcher's
thread-local cells (`TlsCells`). The last is an entry-state premise, not a callee's contract: the main thread's static
thread-local storage is the dynamic loader's block, set up before the program runs, never a block the
runtime hands out. -/
def EntryImg [Kraken.Labels] (tb cell : BitVec 64) (off : Nat) (L : ScratchList) (M Lv : BitVec 64 → Prop)
    (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (σ : RtState)
    (m : MachineData) : Prop :=
  ImageApart σ m stackSize unit R buf cap ∧ StaticsOk σ tb cell off L M m.dmem ∧
    (∀ p, CallObjects m stackSize unit R buf cap p → ¬ M p) ∧ StaticsMemSafe σ M ∧
    (∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → Lv p) ∧
    (∀ p, InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p → ¬ Lv p) ∧
    ∀ p, TlsCells tb cell off p → ¬ Lv p

/-- **The state a return leaves for the next call**, from the entry state `m0` at which the runtime owned
`own`, the statics held `M`, with the scratches `L`, and the live heap blocks' bytes were within `Lv`: for some
runtime state `σ'`, scratches `L'` and statics' memory `M'`, the runtime's state is in memory (`RtAt`), the image
safe from it (`ImageSafe`), the statics as `StaticsOk` with their memory in `M'`, the program's
(`StaticsMemSafe`), and the runtime and the statics hold no byte that the caller held at `m0`: each byte of `σ'.own` and
of `M'` was the runtime's, the statics' (for `M'`), or unmapped at `m0`, except that the runtime may own bytes of
the scratches' lines in `L` that the call released (`ReleasedLine`); each byte of a live
block was in `Lv`, the runtime's, or unmapped at `m0`, and none is a thread-local cell (`TlsCells`); and the hole is
still unmapped (`HoleUnmapped`). A next call whose objects avoid those bytes and the image, and whose state keeps
the hole as the return left it, meets `EntryImg`, `RuntimeOk` and `EntryPre`'s `HoleUnmapped`
(`ProverAsm.Statement.X64.entryPre_of_left`). -/
def LeftForNext [Kraken.Labels] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) (L : ScratchList)
    (own M Lv : BitVec 64 → Prop) (m0 : MachineData) (d : DataMem) : Prop :=
  ∃ σ' L' M', RtAt rt σ' d ∧ ImageSafe σ' d ∧ StaticsOk σ' tb cell off L' M' d ∧ StaticsMemSafe σ' M' ∧
    (∀ p, σ'.own p → own p ∨ (m0.dmem.get? p).isNone ∨ (M p ∧ ReleasedLine off L d p)) ∧
    (∀ p, M' p → M p ∨ own p ∨ (m0.dmem.get? p).isNone) ∧
    (∀ b ∈ σ'.live, ∀ p, InRange b.1 b.2 p → Lv p ∨ own p ∨ (m0.dmem.get? p).isNone) ∧
    (∀ b ∈ σ'.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p) ∧
    HoleUnmapped d
end

end ProverAsm.Statement.X64
