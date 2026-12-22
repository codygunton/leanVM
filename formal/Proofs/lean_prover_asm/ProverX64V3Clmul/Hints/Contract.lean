module

public import ProverAsm.Model.Hints.Equiv
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# `cpu::hints`' contracts on x86-64

The pinned tier's `cpu::hints` (`crates/prover/lean_vm_core/src/cpu/hints.rs`) is the g-power
table `GPow`, its index `Index` and `bounded_dlog`; its model is `ProverAsm.Model.Hints`
(`GPow.lean`, `Index.lean`), whose soundness (`GPow.Inv`, `Index.WF`) gives the statement's
logarithms (`Equiv.lean`). Each out-of-line function of the module computes the model's function
on the table its arguments point to. `GPow::pow`, `note`, `grow_to`, `lookup`, `log_below`,
`resolve` and `Index::find` are inlined into their callers (`cpu::execute`, the functions below).

| function | instrs | callees |
| --- | --- | --- |
| `Index::new` | 69 | `malloc`, `calloc`, `handle_error` (stop) |
| `Index::insert` | 172 | `malloc`, `calloc`, `free`, itself (re-insertion, no growth), stops |
| `drop_glue::<Index>` | 13 | `free` |
| `GPow::new` | 180 | `malloc`, `Index::new`, `Index::insert`, `GPow::extend`, `memcpy`, stops |
| `GPow::extend` | 79 | `RawVec<F64>::grow_one`, `Index::insert`, stops |
| `drop_glue::<GPow>` | 25 | `free` |
| `GPow::find` | 104 | `bounded_dlog`, stops |
| `GPow::log_miss` | 92 | `GPow::find`, `GPow::extend`, `Index::insert`, stops |
| `bounded_dlog` | 120 | `OnceLock::initialize` (first call), stops |
| `OnceLock::initialize` | 17 | `std::sys::sync::once::futex::Once::call` |
| `call_once_force::{closure#0}` | 161 | `GPow::new`, `GPow::extend`, `Index::insert`, `F64::inv`, `memcpy`, stops |
| `{closure#0}`'s `FnOnce` shim | 161 | as the closure (same body; not reached: the vtable's `call` slot is the closure) |

## Layouts (the pinned build's)

`Index`, 56 bytes: `slots: Vec<(F64, u32)>` at `0` (16-byte slots: the key's word at `0`, the
exponent's `u32` at `8`, 4 bytes of padding), `tags: Vec<u8>` at `24`, `len` at `48`. Both vectors
have capacity and length the slot count (`vec![x; n]`).

`GPow`, 648 bytes: `strides: Vec<F64>` at `0`, `index: Index` at `24`, `coarse: Index` at `80`,
`first: [F64; 64]` at `136`.

`bounded_dlog::TABLE`, 664 bytes: a `OnceLock<(GPow, F64)>`, the table at `0`, the giant step at
`648`, the `Once` word at `656` (`3` incomplete, `0` complete, the static's initial `3`).

## The contracts

Each is a `SpecOrStop`: a panic (`capacity_overflow`, `handle_error` on a failed allocation, a
bounds check, `extend`'s assertion past `MAX_INDEX`) ends the run at a stop entry. A table is the
model's value `t` at its address with ghost block addresses (`IndexAt`, `GPowAt`), its blocks live
and apart from the structure (`HeapOk`). The postcondition gives the model's result, the new
blocks (`LiveSwap`, `Moved`), and an `RtPost` whose given memory is the structure and its old
blocks. A function's stack is `S` below its own frame (`*Frame`, which counts the return slot of
its calls); the callees' contracts are taken at the `S` they then have.

The first `bounded_dlog` builds the baby table through `OnceLock` (`DlogTableAt`): `Once::call` is
std's code, so its contract is the runtime's (`OnceCallSpec`, to be stated in
`Bridge/ProverAsm/Statement/Runtime/` on review: see `OPEN` below).

## OPEN (for review)

1. `OnceCallSpec`: a runtime contract for `std::sys::sync::once::futex::Once::call(&state, data,
   vtable)` from state `3` with no waiter: it calls `vtable[4]` (offset 32, `call_mut`) with
   `(data, &OnceState)`, and on that call's return per its own contract sets the state word to `0`
   and returns. Higher-order, as `DrainSpec` takes a `JobSpec`. Alternative: trust
   `OnceLock::initialize`'s whole run (as `PoolInitSpec` does for `POOL`), 339 instructions of
   our own code more in the TCB.
2. `RawVec<F64>::grow_one` (`Gf264F64GrowOne`) has no contract yet: `GrowOneSpec` below states one
   (as `ReserveSpec`), to be proved from `finish_grow` with the allocator's contracts.
3. Single-threaded use of `TABLE` (`DlogTableAt` with state `3` or `0`, never `1`): `bounded_dlog`
   is reached from `cpu::execute` on the interpreter's thread only.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints
open LeanVM.Parameters

@[expose] public section

/-! ## Labels -/

def indexNewLabel : Label := "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB2_5Index3new"
def indexInsertLabel : Label :=
  "_RNvMNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB2_5Index6insert"
def indexDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints5IndexEBH_"
def gpowNewLabel : Label := "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow3new"
def gpowExtendLabel : Label :=
  "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow6extend"
def gpowDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowEBH_"
def gpowFindLabel : Label := "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow4find"
def gpowLogMissLabel : Label :=
  "_RNvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hintsNtB4_4GPow8log_miss"
def boundedDlogLabel : Label := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog"
def tableInitLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EE10initializeNCINvB2_11get_or_initNCNvBW_12bounded_dlog0E0zEB10_"
def tableClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EE10initializeNCINvB1a_11get_or_initNCNvB1J_12bounded_dlog0E0zE0E0B1N_"
def onceCallLabel : Label :=
  "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"
def growOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64E8grow_oneCs1Q7I9Pn6ABD_14pcs_x86v3clmul"
/-- The static `bounded_dlog::TABLE`. -/
def tableLabel : Label := "_RNvNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints12bounded_dlog5TABLE"

/-! ## Layouts -/

abbrev indexBytes : Nat := 56
abbrev gpowBytes : Nat := 648
abbrev tableBytes : Nat := 664
/-- Offsets in `GPow`. -/
abbrev indexOff : Nat := 24
abbrev coarseOff : Nat := 80
abbrev firstOff : Nat := 136
/-- Offsets in `TABLE`. -/
abbrev giantOff : Nat := 648
abbrev onceOff : Nat := 656

/-- An `Index`'s blocks: its slots' and its tags'. -/
structure IndexHdr where
  slots : BitVec 64
  tags : BitVec 64

/-- The blocks of an `Index` of `n` slots. -/
def IndexHdr.blocks (h : IndexHdr) (n : Nat) : List Region := [(h.slots, 16 * n), (h.tags, n)]

/-- A slot: the key's word, the exponent's `u32`. -/
def SlotAt (d : DataMem) (p : BitVec 64) (e : K × Nat) : Prop :=
  WordAt d p 8 e.1.lane.toNat ∧ WordAt d (p + 8#64) 4 e.2

/-- **The `Index` `t` at `a`**, in the blocks `h`: both vectors of capacity and length the slot
count, the slots and the tags in their blocks, the key count. -/
def IndexAt (d : DataMem) (a : BitVec 64) (h : IndexHdr) (t : Index) : Prop :=
  let n := t.slots.size
  VecHdrAt d a ⟨BitVec.ofNat 64 n, h.slots⟩ n ∧
    VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 n, h.tags⟩ n ∧ WordAt d (a + 48#64) 8 t.len ∧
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
  (h.strides, 8 * h.cap.toNat) :: h.index.blocks t.index.slots.size ++
    h.coarse.blocks t.coarse.slots.size

/-- **The `GPow` `t` at `a`**, in the blocks `h`: the strides' vector (capacity not zero), the
two indices, the 64 first powers. -/
def GPowAt (d : DataMem) (a : BitVec 64) (h : GPowHdr) (t : GPow) : Prop :=
  VecHdrAt d a ⟨h.cap, h.strides⟩ t.strides.size ∧ h.cap ≠ 0 ∧
    (∀ j (hj : j < t.strides.size), WordAt d (h.strides + BitVec.ofNat 64 (8 * j)) 8
      t.strides[j].lane.toNat) ∧
    IndexAt d (a + BitVec.ofNat 64 indexOff) h.index t.index ∧
    IndexAt d (a + BitVec.ofNat 64 coarseOff) h.coarse t.coarse ∧ t.first.size = 64 ∧
    ∀ i (hi : i < t.first.size), WordAt d (a + BitVec.ofNat 64 (firstOff + 8 * i)) 8
      t.first[i].lane.toNat

/-- **An object and its blocks, for a call with `n` bytes of stack**: the blocks live; the
object, the blocks and the call's stack apart; the object data memory the runtime does not own,
apart from the runtime's GOT slots. -/
def HeapOk [Kraken.Labels] (σ : RtState) (m : MachineData) (n : Nat) (obj : Region)
    (bs : List Region) : Prop :=
  BlocksLive σ m.dmem bs ∧ Mapped m.dmem obj.1 obj.2 ∧ Disjoint (stackRegion m n :: obj :: bs) ∧
    NotOwned σ [obj] ∧ GotApart obj.1 obj.2

/-- An `Option<u32>` returned in EAX (`1` for `Some`) and EDX (the value). -/
def OptU32 (m : MachineData) (r : Option Nat) : Prop :=
  (reg m .rax).setWidth 32 = (if r.isSome then 1 else 0) ∧
    ∀ k, r = some k → (reg m .rdx).setWidth 32 = BitVec.ofNat 32 k

/-- Each of the blocks `bs` was handed out by the allocator during a call from `m` to `m'` with `n`
bytes of stack. -/
def HandedAll (n : Nat) (σ σ' : RtState) (m m' : MachineData) (bs : List Region) : Prop :=
  ∀ b ∈ bs, Handed n σ σ' (fun _ ↦ False) m m' b.1 b.2

/-! ## `TABLE` -/

/-- **`bounded_dlog`'s table**, `tb` its blocks once built: `none`, the `Once` word `3`
(incomplete); `some h`, the word `0` (complete), the baby table `babyTable` at `TABLE` in the
blocks `h`, live, and the giant step at `648`. `TABLE`'s bytes are data memory the runtime does
not own, apart from its GOT slots. -/
def DlogTableAt [Kraken.Labels] (σ : RtState) (d : DataMem) (tb : Option GPowHdr) : Prop :=
  let a := addrOf tableLabel
  Mapped d a tableBytes ∧ NoWrap a tableBytes ∧ NotOwned σ [(a, tableBytes)] ∧
    GotApart a tableBytes ∧
    match tb with
    | none => WordAt d (a + BitVec.ofNat 64 onceOff) 4 3
    | some h => WordAt d (a + BitVec.ofNat 64 onceOff) 4 0 ∧ GPowAt d a h babyTable ∧
        WordAt d (a + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat ∧
        BlocksLive σ d (h.blocks babyTable) ∧ Disjoint ((a, tableBytes) :: h.blocks babyTable)

/-- The table's blocks a call built: those of `tb'` if `tb` had none. -/
def tableNew (tb tb' : Option GPowHdr) : List Region :=
  match tb, tb' with
  | none, some h => h.blocks babyTable
  | _, _ => []

/-- A call keeps a built table, and may build one. -/
def TableStep (tb tb' : Option GPowHdr) : Prop := tb.isSome → tb' = tb

/-- The table's bytes and its blocks: what a call that may build it writes. -/
def TableMem [Kraken.Labels] (tb' : Option GPowHdr) (p : BitVec 64) : Prop :=
  InRange (addrOf tableLabel) tableBytes p ∨ ∃ h, tb' = some h ∧ InRegions (h.blocks babyTable) p

/-! ## Frames: own stack and the return slot of a call -/

abbrev indexNewFrame : Nat := 32
abbrev insertFrame : Nat := 80
abbrev dropFrame : Nat := 16
abbrev gpowNewFrame : Nat := 1312
abbrev extendFrame : Nat := 112
abbrev findFrame : Nat := 80
abbrev logMissFrame : Nat := 48
abbrev dlogFrame : Nat := 48
abbrev initFrame : Nat := 48

/-! ## `Index` -/

/-- `Index::new(out)` (RDI): `out`'s 56 bytes. -/
def IndexNewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt (S + indexNewFrame) σ m ∧ m.df = false ∧
    HeapOk σ m (S + indexNewFrame) (reg m .rdi, indexBytes) []

/-- `Index::new`'s postcondition: `out` holds `Index.new` in two blocks the allocator handed out. -/
def IndexNewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  let out := reg m .rdi
  m'.df = false ∧ ∃ σ' h, RtPost rt (S + indexNewFrame) σ σ' (InRange out indexBytes) m m' ∧
    NotOwned σ' [(out, indexBytes)] ∧ IndexAt m'.dmem out h Index.new ∧
    LiveSwap σ σ' [] (h.blocks 16) ∧
    HandedAll (S + indexNewFrame) σ σ' m m' (h.blocks 16)

def IndexNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! indexNewLabel) (IndexNewPre rt S σ) (IndexNewPost rt S σ)

/-- `Index::insert(self, x, k)` (RDI, RSI, EDX) on a well-formed `t` at `self` in the blocks `h`,
`x` nonzero and not in `t`. The re-insertion's call needs `insertFrame` bytes of `S`. -/
def InsertPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : IndexHdr) (t : Index)
    (m : MachineData) : Prop :=
  let a := reg m .rdi; let x : K := ⟨UInt64.ofBitVec (reg m .rsi)⟩
  RtPre rt (S + insertFrame) σ m ∧ m.df = false ∧ insertFrame ≤ S ∧
    IndexAt m.dmem a h t ∧ t.WF ∧ HeapOk σ m (S + insertFrame) (a, indexBytes) (h.blocks t.slots.size) ∧
    x ≠ 0 ∧ ∀ j, ¬ t.Mem x j

/-- `Index::insert`'s postcondition: `t.insert x k` at `self`; past half full, in two new blocks
(the old ones freed), else in `h`. -/
def InsertPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : IndexHdr) (t : Index)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let x : K := ⟨UInt64.ofBitVec (reg m .rsi)⟩
  let k := ((reg m .rdx).setWidth 32).toNat; let t' := t.insert x k
  let old := h.blocks t.slots.size
  m'.df = false ∧ ∃ σ' h', RtPost rt (S + insertFrame) σ σ'
      (fun p ↦ InRange a indexBytes p ∨ InRegions old p) m m' ∧
    NotOwned σ' [(a, indexBytes)] ∧ IndexAt m'.dmem a h' t' ∧
    LiveSwap σ σ' old (h'.blocks t'.slots.size) ∧
    (t.slots.size < 2 * (t.len + 1) ∨ h' = h) ∧
    Moved (S + insertFrame) σ σ' m m' old (h'.blocks t'.slots.size)

def InsertSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, SpecOrStop (Kraken.label! indexInsertLabel) (InsertPre rt S σ h t) (InsertPost rt S σ h t)

/-- `drop_glue::<Index>(self)` (RDI). -/
def IndexDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : IndexHdr) (t : Index)
    (m : MachineData) : Prop :=
  RtPre rt (S + dropFrame) σ m ∧ m.df = false ∧ IndexAt m.dmem (reg m .rdi) h t ∧
    0 < t.slots.size ∧ HeapOk σ m (S + dropFrame) (reg m .rdi, indexBytes) (h.blocks t.slots.size)

/-- The drop gives both blocks back. -/
def IndexDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : IndexHdr) (t : Index)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ', RtPost rt (S + dropFrame) σ σ' (InRegions (h.blocks t.slots.size)) m m' ∧
    LiveSwap σ σ' (h.blocks t.slots.size) []

def IndexDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, Spec (Kraken.label! indexDropLabel) (IndexDropPre rt S σ h t) (IndexDropPost rt S σ h t)

/-! ## `GPow` -/

/-- `RawVec<F64>::grow_one(vec)` (RDI): the `Vec<F64>` at `vec` full (capacity `cap` and length
equal), holding `xs`: afterwards capacity `max (2 cap) 4` and the same words, in a block that
replaces the old one. The callee's contract; its proof is `finish_grow`'s. -/
def GrowOnePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (xs : List Nat)
    (m : MachineData) : Prop :=
  let a := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ VecHdrAt m.dmem a h xs.length ∧ h.cap.toNat = xs.length ∧
    (∀ j (hj : j < xs.length), WordAt m.dmem (h.ptr + BitVec.ofNat 64 (8 * j)) 8 xs[j]) ∧
    BlocksLive σ m.dmem (h.block 8) ∧ Disjoint (stackRegion m S :: (a, 24) :: h.block 8) ∧
    NotOwned σ [(a, 24)] ∧ GotApart a 24

def GrowOnePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (xs : List Nat)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  m'.df = false ∧ ∃ σ' h', RtPost rt S σ σ' (fun p ↦ InRange a 16 p ∨ InRegions (h.block 8) p) m m' ∧
    NotOwned σ' [(a, 24)] ∧ VecHdrAt m'.dmem a h' xs.length ∧
    h'.cap.toNat = max (2 * xs.length) 4 ∧
    (∀ j (hj : j < xs.length), WordAt m'.dmem (h'.ptr + BitVec.ofNat 64 (8 * j)) 8 xs[j]) ∧
    LiveSwap σ σ' (h.block 8) (h'.block 8) ∧ Moved S σ σ' m m' (h.block 8) (h'.block 8)

def GrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h xs, SpecOrStop (Kraken.label! growOneLabel) (GrowOnePre rt S σ h xs) (GrowOnePost rt S σ h xs)

/-- `GPow::new(out, upto)` (RDI, RSI): `out`'s 648 bytes. -/
def GPowNewPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt (S + gpowNewFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    HeapOk σ m (S + gpowNewFrame) (reg m .rdi, gpowBytes) []

/-- `GPow::new`'s postcondition: `out` holds `GPow.new upto` in blocks the allocator handed out. -/
def GPowNewPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let t := GPow.new (reg m .rsi).toNat
  m'.df = false ∧ ∃ σ' h, RtPost rt (S + gpowNewFrame) σ σ' (InRange out gpowBytes) m m' ∧
    NotOwned σ' [(out, gpowBytes)] ∧ GPowAt m'.dmem out h t ∧ LiveSwap σ σ' [] (h.blocks t) ∧
    HandedAll (S + gpowNewFrame) σ σ' m m' (h.blocks t)

def GPowNewSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! gpowNewLabel) (GPowNewPre rt S σ) (GPowNewPost rt S σ)

/-- A sound `GPow` `t` at RDI in the blocks `h`, with a call's stack. -/
def GPowPre [Kraken.Labels] (rt : Runtime) (n : Nat) (σ : RtState) (h : GPowHdr) (t : GPow)
    (m : MachineData) : Prop :=
  RtPre rt n σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ GPowAt m.dmem (reg m .rdi) h t ∧
    t.Inv ∧ HeapOk σ m n (reg m .rdi, gpowBytes) (h.blocks t)

/-- After a call on the `GPow` at `a` in the blocks `h`, holding `t` before: it holds `t'` in the
blocks `h'`, memory changed only in the structure, its old blocks and `W`, and the table's blocks
went from `tb` to `tb'`. -/
def GPowPost [Kraken.Labels] (rt : Runtime) (n : Nat) (σ σ' : RtState) (a : BitVec 64)
    (h h' : GPowHdr) (t t' : GPow) (W : BitVec 64 → Prop) (tb tb' : Option GPowHdr)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧
    RtPost rt n σ σ' (fun p ↦ InRange a gpowBytes p ∨ InRegions (h.blocks t) p ∨ W p) m m' ∧
    NotOwned σ' [(a, gpowBytes)] ∧ GPowAt m'.dmem a h' t' ∧
    LiveSwap σ σ' (h.blocks t) (h'.blocks t' ++ tableNew tb tb') ∧
    Moved n σ σ' m m' (h.blocks t) (h'.blocks t') ∧ HandedAll n σ σ' m m' (tableNew tb tb')

/-- `GPow::extend(self, upto)` (RDI, RSI). -/
def ExtendSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, SpecOrStop (Kraken.label! gpowExtendLabel) (GPowPre rt (S + extendFrame) σ h t)
    (fun m m' ↦ ∃ σ' h', GPowPost rt (S + extendFrame) σ σ' (reg m .rdi) h h' t
      (t.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m')

/-- `drop_glue::<GPow>(self)` (RDI): its blocks given back. -/
def GPowDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, Spec (Kraken.label! gpowDropLabel) (GPowPre rt (S + dropFrame) σ h t)
    (fun m m' ↦ m'.df = false ∧ ∃ σ', RtPost rt (S + dropFrame) σ σ' (InRegions (h.blocks t)) m m' ∧
      LiveSwap σ σ' (h.blocks t) [])

/-- `GPow::find(self, x, bound)` (RDI, RSI, RDX), `bound ≤ MAX_INDEX`: `findBelow` in EAX:EDX;
memory changes only on the stack and in the table, which it may build. -/
def FindSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t tb, SpecOrStop (Kraken.label! gpowFindLabel)
    (fun m ↦ GPowPre rt (S + findFrame) σ h t m ∧ (reg m .rdx).toNat ≤ maxIndex ∧
      DlogTableAt σ m.dmem tb)
    (fun m m' ↦ ∃ σ' tb', GPowPost rt (S + findFrame) σ σ' (reg m .rdi) h h t t (TableMem tb') tb tb'
      m m' ∧ DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
      OptU32 m' (t.findBelow ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat))

/-- `GPow::log_miss(self, x, bound)` (RDI, RSI, RDX), `bound ≤ MAX_INDEX`: `logMiss`, its
logarithm in EAX:EDX and its table at `self`. -/
def LogMissSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t tb, SpecOrStop (Kraken.label! gpowLogMissLabel)
    (fun m ↦ GPowPre rt (S + logMissFrame) σ h t m ∧ (reg m .rdx).toNat ≤ maxIndex ∧
      DlogTableAt σ m.dmem tb)
    (fun m m' ↦ let r := t.logMiss ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat
      ∃ σ' h' tb', GPowPost rt (S + logMissFrame) σ σ' (reg m .rdi) h h' t r.2 (TableMem tb') tb tb'
        m m' ∧ DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧ OptU32 m' r.1)

/-! ## `bounded_dlog` -/

/-- `bounded_dlog(out, x, nbits)` (RDI, RSI, EDX): `out`'s 32 bytes, an `Option<u128>`. -/
def DlogPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : Option GPowHdr)
    (m : MachineData) : Prop :=
  RtPre rt (S + dlogFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    HeapOk σ m (S + dlogFrame) (reg m .rdi, 32) [] ∧
    Apart (reg m .rdi) 32 (addrOf tableLabel) tableBytes ∧ DlogTableAt σ m.dmem tb

/-- `bounded_dlog`'s postcondition: `out` is `boundedDlog x nbits` (the tag word `1` and the
`u128` at `16` for `Some`, `0` for `None`), and the table is built. -/
def DlogPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (tb : Option GPowHdr)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  let r := boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩ ((reg m .rdx).setWidth 32).toNat
  m'.df = false ∧ ∃ σ' h, RtPost rt (S + dlogFrame) σ σ'
      (fun p ↦ InRange out 32 p ∨ TableMem (some h) p) m m' ∧
    DlogTableAt σ' m'.dmem (some h) ∧ TableStep tb (some h) ∧
    LiveSwap σ σ' [] (tableNew tb (some h)) ∧ HandedAll (S + dlogFrame) σ σ' m m' (tableNew tb (some h)) ∧
    NotOwned σ' [(out, 32)] ∧
    WordAt m'.dmem out 8 (if r.isSome then 1 else 0) ∧ WordAt m'.dmem (out + 8#64) 8 0 ∧
    ∀ k, r = some k → WordAt m'.dmem (out + 16#64) 16 k

def DlogSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ tb, SpecOrStop (Kraken.label! boundedDlogLabel) (DlogPre rt S σ tb) (DlogPost rt S σ tb)

/-- `OnceLock::initialize` (no argument): `TABLE` built, by `Once::call` and the closure, if it was
not. -/
def TableInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ tb, SpecOrStop (Kraken.label! tableInitLabel)
    (fun m ↦ RtPre rt (S + initFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      DlogTableAt σ m.dmem tb)
    (fun m m' ↦ m'.df = false ∧ ∃ σ' h, RtPost rt (S + initFrame) σ σ' (TableMem (some h)) m m' ∧
      DlogTableAt σ' m'.dmem (some h) ∧ TableStep tb (some h) ∧
      LiveSwap σ σ' [] (tableNew tb (some h)) ∧
      HandedAll (S + initFrame) σ σ' m m' (tableNew tb (some h)))

end

end ProverX64V3Clmul.Hints
