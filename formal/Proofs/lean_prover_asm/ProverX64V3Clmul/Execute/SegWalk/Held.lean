module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Segments.GPowTable

/-!
# A segment's machine in memory (x86-64)

`walk::<Segment>` and the out-of-line functions it calls on its segment (`Segment::over`,
`spread`, `link`, `heap_base::<Segment>`, `{closure#17}`; `Execute/SegWalk/Callees.lean`) read
and write the model's `SegMem GPow` (`ProverAsm.Model.Segments.SegMachine`) as these bytes:

- the segment's 272 bytes (`SegAt`, `Execute/SegRun/Repr.lean`), with what `SegAt` leaves out:
  the cache `HashMap<u64, u32>` at `192` (`CacheAt`: 16-byte buckets, the key's word at `0`, the
  exponent's `u32` at `8`, hashed by `Fold`), the pending counts' values (`PendingAt`), `nbump`
  (`u8`, at `265`), the page table's slice (`72`, `80`) and the g-power table's pointer (`184`);
- the blocks the segment owns (`SegHdrs.blocks`): its `Vec`s', its four tables', and the links'
  `Vec<u32>`s (`LinkVecsIn`);
- memory's pages: the cells a segment reads (`segReads`) hold memory's, the own ones in place;
- the shared g-power table (`GPowAt`, `cpu::hints`' contracts) and `bounded_dlog`'s `TABLE`
  (`DlogTableAt`), which a miss in the coarse index may build.

`SegHeld` gathers them, with the facts a call needs (the regions apart, none the runtime's);
`SegCallPre` and `SegCallPost` are a call's on the segment, for the callees' contracts and the
walk's pieces.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The cache -/

/-- A `u64`'s 8 bytes, little-endian. -/
def u64Bytes (k : UInt64) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (k.toNat / 256 ^ i)

/-- A cache entry's bytes: the key's word, then the exponent's `u32` (4 bytes of padding follow
in the 16-byte bucket). -/
def enc64 (k : UInt64) (v : UInt32) : List UInt8 := u64Bytes k ++ HashTable.u32Bytes v

/-- `Fold`'s hash of a `u64` key (`execute.rs:33`, `write_u64` from `0`): the 128-bit product with
`0x9e3779b97f4a7c15`, its halves xored. -/
def foldHash64 (k : UInt64) : Nat :=
  let p := k.toNat * 0x9e3779b97f4a7c15
  (p % 2 ^ 64) ^^^ (p / 2 ^ 64)

/-- `HashMap<u64, u32, BuildHasherDefault<Fold>>::insert`, `lean_vm_core`'s copy: the segment's
cache (`Segment::g_note`, `g_log_below`). -/
def cacheInsertLabel : Label :=
  "_RNvMs1_NtCs3BTM885nGDo_9hashbrown3mapINtB5_7HashMapymINtNtCskADBYZwJmSU_4core4hash18BuildHasherDefaultNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4FoldEE6insertB1I_"

/-- The cache insert's arguments: the key (RSI), the exponent (EDX). -/
def cacheArgs (m : MachineData) : UInt64 × UInt32 :=
  (UInt64.ofBitVec (reg m .rsi), UInt32.ofBitVec ((reg m .rdx).setWidth 32))

/-- **The cache insert's contract** (`HashTable.InsertSpecFor`): `insert(self, key, exponent)`
(RDI, RSI, EDX); the old value, which `walk::<Segment>` drops, is not stated. -/
def CacheInsertSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  HashTable.InsertSpecFor cacheInsertLabel 16 enc64 foldHash64 (fun _ ↦ True) cacheArgs
    (fun _ _ ↦ True) rt S

/-- The cache's control bytes and values. -/
structure CacheHdr where
  ctrl : BitVec 64
  t : HashTable.RawTable UInt64 UInt32

/-- **The cache at `a` holds `c`**: its table's bytes, which hold a map under `Fold`'s hash whose
entries, read as exponents, are `c`'s. -/
def CacheAt (d : DataMem) (a : BitVec 64) (cx : CacheHdr) (c : K → Option Nat) : Prop :=
  HashTable.RawTableAt 16 enc64 d a cx.ctrl cx.t ∧
    ∃ mp : UInt64 → Option UInt32, cx.t.Rep foldHash64 mp ∧ ∀ k, (mp k).map UInt32.toNat = c ⟨k⟩

/-! ## The segment -/

/-- **The pending counts at `ptr` are `p`** (`Vec<(u8, u32)>`): element `i`'s 8 bytes, the count's
place (`u8`) at `0`, the cell (`u32`) at `4` (`Segment::bump`). -/
def PendingAt (d : DataMem) (ptr : BitVec 64) (p : Array (Nat × Nat)) : Prop :=
  ∀ i (hi : i < p.size), WordAt d (ptr + BitVec.ofNat 64 (8 * i)) 1 p[i].1 ∧
    WordAt d (ptr + BitVec.ofNat 64 (8 * i + 4)) 4 p[i].2

/-- The links' `Vec<u32>`s are blocks of `lv`: each full bucket's `Vec` (at the bucket's `8`) owns
a block of `lv` unless of capacity `0`. -/
def LinkVecsIn (d : DataMem) (x : SegTables) (lv : List Region) : Prop :=
  ∀ i ≤ x.links.mask, (x.links.ctrl i).toNat < 0x80 → ∃ h : VecHdr,
    VecHdrAt d (linkBucket x.linkCtrl i + 8#64) h (x.links.val i).length ∧ ∀ b ∈ h.block 4, b ∈ lv

/-- A segment's tables and `Vec`s: `SegAt`'s, the cache's, and the blocks `lv` of the links'
`Vec<u32>`s. -/
structure SegHdrs where
  x : SegTables
  cx : CacheHdr
  lv : List Region

/-- **The blocks a segment owns**: its events', fixups' and pending counts' `Vec`s (32, 12 and 8
bytes an element), its seeds' (if allocated), overlay's, links' and cache's tables (40, 48, 32
and 16 bytes a bucket), and the links' `Vec<u32>`s. -/
def SegHdrs.blocks (h : SegHdrs) : List Region :=
  h.x.events.block 32 ++ h.x.fixups.block 12 ++ h.x.pending.block 8 ++ seedBlock h.x ++
    HashTable.block 48 h.x.overCtrl h.x.over.mask ++ HashTable.block 32 h.x.linkCtrl h.x.links.mask ++
    HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

/-- **The segment at `sa` holds `g`, in full**, its tables `h`: `SegAt`, the cache, the pending
counts, `nbump`, the links' `Vec`s in `h.lv`, the page table's slice (the `n` page pointers at
`pgt`) and the g-power table's pointer `ga`. -/
structure SegFullAt (d : DataMem) (sa : BitVec 64) (h : SegHdrs) (g : Segment) (pgt ga : BitVec 64)
    (n : Nat) : Prop where
  seg : SegAt d sa h.x g
  cache : CacheAt d (sa + 192#64) h.cx g.cache
  pending : PendingAt d h.x.pending.ptr g.pending
  nbump : WordAt d (sa + 265#64) 1 g.nbump
  linkVecs : LinkVecsIn d h.x h.lv
  pages : WordAt d (sa + 72#64) 8 pgt.toNat ∧ WordAt d (sa + 80#64) 8 n
  g : WordAt d (sa + 184#64) 8 ga.toNat

/-- The `n` pages at `pg`, each `pageCells` cells. -/
def pageRegs (pg : Nat → BitVec 64) (n : Nat) : List Region :=
  (List.range n).map fun i ↦ (pg i, cellBytes * pageCells)

/-- Where a segment's machine lies: the segment, the g-power table, the page pointers, the pages,
the segment's blocks and the table's. -/
def segRegions (sa ga pgt : BitVec 64) (n : Nat) (pg : Nat → BitVec 64) (h : SegHdrs) (gh : GPowHdr)
    (t : GPow) : List Region :=
  (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++ gh.blocks t

/-- **The segment's machine `s` in memory `d`**, the runtime at `σ`: the segment at `sa` in full
(`SegFullAt`, tables `h`); the `n` page pointers `pg` at `pgt`, memory's pages, each data memory;
every cell the segment reads holds `s`'s memory's; the segment's blocks live; the sound g-power
table `s.mem.g` at `ga` in the blocks `gh`, live; `bounded_dlog`'s table (`tb`); the regions
(`segRegions`) pairwise apart, apart from `TABLE` and its blocks and the module's constants, none
the runtime's or a GOT slot. -/
structure SegHeld [Kraken.Labels] (σ : RtState) (d : DataMem) (sa : BitVec 64) (h : SegHdrs)
    (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr)
    (tb : Option GPowHdr) : Prop where
  full : SegFullAt d sa h s.seg pgt ga n
  pageCount : s.mem.pages = n
  page : ∀ i < n, WordAt d (pgt + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  mapped : ∀ r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n,
    Mapped d r.1 r.2
  cells : ∀ k < pageCells * n, segReads s.seg k = true → CellAt d (cellAddr pg k) (s.mem.cells k)
  live : BlocksLive σ d h.blocks
  gpow : GPowAt d ga gh s.mem.g
  inv : s.mem.g.Inv
  gLive : BlocksLive σ d (gh.blocks s.mem.g)
  table : DlogTableAt σ d tb
  disj : Disjoint (segRegions sa ga pgt n pg h gh s.mem.g)
  notOwned : NotOwned σ (segRegions sa ga pgt n pg h gh s.mem.g)
  got : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, GotApart r.1 r.2
  offTable : OffTable tb (segRegions sa ga pgt n pg h gh s.mem.g)
  lookups : LookupsOff (segRegions sa ga pgt n pg h gh s.mem.g)

/-! ## A call on the segment -/

/-- **A call on the segment's machine `s` at `sa`**, the runtime at `σ`, with `S` bytes of stack:
the runtime's precondition, the direction flag clear, RSP `8` modulo `16`; the machine in memory
(`SegHeld`); the module's constants, `TABLE`'s closure and its vtable (as `GPow::find`'s contract
asks); the stack apart from the machine's regions. -/
structure SegCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  held : SegHeld σ m.dmem sa h s pg pgt ga n gh tb
  consts : HintsConsts σ m S
  vtable : VtableAt m.dmem ∧ VtableOffStack σ m S
  constsOff : ConstsOffTable
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  stack : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g,
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- What a call on the segment writes beside the stack and the runtime's memory: the segment,
its blocks, its own cells in the pages. -/
def SegW (sa : BitVec 64) (h : SegHdrs) (g : Segment) (pg : Nat → BitVec 64) (n : Nat)
    (p : BitVec 64) : Prop :=
  InRange sa segBytes p ∨ InRegions h.blocks p ∨ OwnCells g pg n p

/-- **A call on the segment's machine, returned**: the machine `s'` in memory in the tables `h'`
and `bounded_dlog`'s table `tb'` (`SegHeld`, the pages, the g-power table and its blocks kept);
memory changed only in what a call on the segment writes (`SegW`), in `W` and in `TABLE`'s memory;
the runtime owns only what it owned, what was unmapped and the segment's old blocks; the
segment's blocks swapped for `h'`'s, each new one handed out, and `TABLE`'s, if built; the
direction flag clear; and the call's own result `ret h'`. -/
def SegCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (s' : SegMem GPow) (W : BitVec 64 → Prop)
    (ret : SegHdrs → MachineData → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (h' : SegHdrs) (tb' : Option GPowHdr),
    RtPost rt S σ σ' (fun p ↦ SegW sa h s.seg pg n p ∨ W p ∨ TableMem tb' p) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p) ∧
    SegHeld σ' m'.dmem sa h' s' pg pgt ga n gh tb' ∧ s'.mem.g = s.mem.g ∧ TableStep tb tb' ∧
    LiveSwap σ σ' h.blocks (h'.blocks ++ tableNew tb tb') ∧
    (∀ b ∈ h'.blocks, b ∈ h.blocks ∨ Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2) ∧
    HandedAll S σ σ' m m' (tableNew tb tb') ∧ ret h' m'

end

end ProverX64V3Clmul.Execute.SegWalk
