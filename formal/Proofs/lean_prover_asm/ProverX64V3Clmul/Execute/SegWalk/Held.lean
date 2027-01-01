module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Segments.GPowTable
public import ProverAsm.Runtime.X64.CallRule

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

namespace ProverX64V3Clmul.Execute

open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The links' `Vec<u32>`s' blocks: one per full bucket, by index, bucket `i`'s of `lvh i`. -/
def linkBlocks (t : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr) : List Region :=
  ((List.range (t.mask + 1)).filter fun i ↦ decide ((t.ctrl i).toNat < 0x80)).flatMap
    fun i ↦ (lvh i).block 4

end

end ProverX64V3Clmul.Execute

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

/-- **The cache insert's contract** (`HashTable.InsertSpecFor`'s pre and post): `insert(self, key,
exponent)` (RDI, RSI, EDX), reading the pools `cachePools`, the hole left alone (`HoleKept`, as
the allocator calls inside it leave it); the old value, which `walk::<Segment>` drops, is not
stated. -/
def CacheInsertSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ctrl (t : HashTable.RawTable UInt64 UInt32) mp, SpecOrStop (Kraken.label! cacheInsertLabel)
    (HashTable.TablePre 16 (HashTable.bytesE enc64) foldHash64 cachePools (fun _ ↦ True) rt S σ
      ctrl t mp)
    (fun m m' ↦ HashTable.TablePost 16 (HashTable.bytesE enc64) foldHash64 0 rt S σ ctrl t
      (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m' ∧ HoleKept m m')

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

/-- **The links' `Vec<u32>`s' blocks are exactly `lv`**, in the buckets' order (`linkBlocks`): each full
bucket's `Vec`, at the bucket's `8`, with the header `lvh i`. -/
def LinkVecsIn (d : DataMem) (x : SegTables) (lv : List Region) : Prop :=
  ∃ lvh : Nat → VecHdr, lv = linkBlocks x.links lvh ∧
    ∀ i ≤ x.links.mask, (x.links.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket x.linkCtrl i + 8#64) (lvh i) (x.links.val i).length

/-- An overlay entry's 44 bytes after its key (`(u32, Over)`, 48 bytes: padding, the cell, `init`,
`delta`), as `Segment::over`'s insert and the overlay's `reserve_rehash` move them whole. -/
def encOver (k : Nat) (v : Vector UInt8 44) : List UInt8 :=
  HashTable.u32Bytes (UInt32.ofNat k) ++ v.toList

/-- A seed's 36 bytes after its key (`(u32, Cell)`, 40 bytes: padding, the cell). -/
def encSeed (k : Nat) (v : Vector UInt8 36) : List UInt8 :=
  HashTable.u32Bytes (UInt32.ofNat k) ++ v.toList

/-- The little-endian number in the bytes `bs` (`wordOf` of a list). -/
def leNat (bs : List UInt8) : Nat :=
  ((List.range bs.length).map fun i ↦ (bs.getD i 0).toNat * 256 ^ i).sum

/-- **A seed's 36 raw bytes decode to cell `c`**: the bytes `4..40` of a `(u32, Cell)` bucket, the
cell at `4` (the bucket's `8`) read as `CellAt` reads it (the lanes, the count, the state's byte,
little-endian); the padding ignored (bytes `0..4` and `33..36`, the bucket's `4..8` and `37..40`). -/
def SeedCell (v : Vector UInt8 36) (c : ProverAsm.Model.Execute.Cell) : Prop :=
  leNat (v.toList.extract 4 12) = c.word.c0.lane.toNat ∧
    leNat (v.toList.extract 12 20) = c.word.c1.lane.toNat ∧
    leNat (v.toList.extract 20 28) = c.word.c2.lane.toNat ∧
    leNat (v.toList.extract 28 32) = c.count ∧ leNat (v.toList.extract 32 33) = stateCode c.state

/-- **The table at `a` as the generic model** (`HashTable.RawTableAt`: with `growth_left`, the
control bytes 16-aligned) of the segments' table `t` (`SegRun`'s `RawTable`, keys `key`): the same
buckets, control bytes and keys, holding under `hash` a map whose keys are the full buckets'. The
segments' table gives the values; this gives what an insert or a rehash moves; each full bucket's
value `val`-related to the segments' (the raw bytes decoding to the model's). -/
def GenTableAt {K V W : Type} [DecidableEq K] (size : Nat) (enc : K → V → List UInt8)
    (hash : K → Nat) (key : K → Nat) (d : DataMem) (a ctrl : BitVec 64)
    (t : ProverAsm.Model.Segments.RawTable W) (val : V → W → Prop := fun _ _ ↦ True) : Prop :=
  ∃ g : HashTable.RawTable K V, HashTable.RawTableAt size enc d a ctrl g ∧ g.mask = t.mask ∧
    g.items = t.items ∧ (∀ j, g.ctrl j = t.ctrl j) ∧ (∀ i, key (g.key i) = t.key i) ∧
    (∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → val (g.val i) (t.val i)) ∧
    ∃ mp, g.Rep hash mp ∧ ∀ k, (mp k).isSome ↔ ∃ i ≤ t.mask, (t.ctrl i).toNat < 0x80 ∧ g.key i = k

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

/-- **The segment at `sa` holds `g`, in full**, its tables `h`: `SegAt`, its seeds, overlay and links as
the generic model (`GenTableAt`, which `Segment::over` and `link` insert into), the cache, the
pending counts, `nbump`, the links' `Vec`s in `h.lv`, the page table's slice (the `n` page
pointers at `pgt`) and the g-power table's pointer `ga`. -/
structure SegFullAt (d : DataMem) (sa : BitVec 64) (h : SegHdrs) (g : Segment) (pgt ga : BitVec 64)
    (n : Nat) : Prop where
  seg : SegAt d sa h.x g
  seedsGen : GenTableAt 40 encSeed ProverAsm.Model.Segments.foldHash id d (sa + 88#64) h.x.seedCtrl
    h.x.seeds SeedCell
  overGen : GenTableAt 48 encOver ProverAsm.Model.Segments.foldHash id d (sa + 120#64) h.x.overCtrl
    h.x.over
  linksGen : GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d (sa + 152#64)
    h.x.linkCtrl h.x.links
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

/-- The control pointers of the segment's tables of one bucket, hashbrown's static empty group
(16 `EMPTY` bytes, owned by no table). -/
def emptyCtrls (h : SegHdrs) : List (BitVec 64) :=
  (if h.x.seeds.mask = 0 then [h.x.seedCtrl] else []) ++
    (if h.x.over.mask = 0 then [h.x.overCtrl] else []) ++
    (if h.x.links.mask = 0 then [h.x.linkCtrl] else []) ++
    (if h.cx.t.mask = 0 then [h.cx.ctrl] else [])

/-- **The segment's machine `s` in memory `d`**, the runtime at `σ`: the segment at `sa` in full
(`SegFullAt`, tables `h`); the `n` page pointers `pg` at `pgt`, memory's pages, each data memory;
every cell the segment reads holds `s`'s memory's; the segment's blocks live; the sound g-power
table `s.mem.g` at `ga` in the blocks `gh`, live; `bounded_dlog`'s table (`tb`); the regions
(`segRegions`) pairwise apart, apart from `TABLE` and its blocks and the module's constants, none
the runtime's or a GOT slot; an empty table's static group read-only data apart from them, none the
runtime's or a GOT slot. -/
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
  empty : ∀ c ∈ emptyCtrls h, NoWrap c 16 ∧ Mapped d c 16 ∧ NotOwned σ [(c, 16)] ∧ GotApart c 16 ∧
    (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart c 16 r.1 r.2) ∧ OffTable tb [(c, 16)] ∧
    BytesAt d c (List.replicate 16 0xFF)
  pos : ∀ b ∈ h.blocks, 0 < b.2
  /-- The segment's `Vec`s below `2^63` bytes, as `RawVec` keeps them. -/
  caps : h.x.CapsOk
  pagesPos : 0 < n
  consts : ConstsOff (segRegions sa ga pgt n pg h gh s.mem.g)
  vtable : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart (addrOf vtableLabel + 32#64) 8 r.1 r.2
  vtableOff : OffTable tb [(addrOf vtableLabel + 32#64, 8)]

/-! ## A call on the segment -/

/-- **The rodata constants `over` and `link` read**, for a call with `S` bytes of stack on the
regions `rs`: the two lookups (16-aligned, `vmovdqa`) and `Cell::UNWRITTEN`, each its bytes, not the
runtime's, apart from the stack and from `rs`. -/
def SegPools [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List Region) : Prop :=
  (∀ l ∈ [overPoolLabel, linkPoolLabel], BytesAt m.dmem (addrOf l) poolBytes ∧
    (addrOf l).toNat % 16 = 0 ∧ ConstArea σ m S (addrOf l) 16 ∧ ∀ r ∈ rs, Apart (addrOf l) 16 r.1 r.2) ∧
  BytesAt m.dmem (addrOf unwrittenLabel) (List.replicate 32 0) ∧
    ConstArea σ m S (addrOf unwrittenLabel) 32 ∧ ∀ r ∈ rs, Apart (addrOf unwrittenLabel) 32 r.1 r.2

/-- **Code on the segment's machine `s` at `sa`**, the runtime at `σ`, with `S` bytes of stack
below RSP (and the 8 at RSP): the runtime's precondition, the direction flag clear; the machine in
memory (`SegHeld`); the module's constants, `TABLE`'s closure and its vtable (as `GPow::find`'s
contract asks); the stack apart from the machine's regions. A call's is `SegCallPre`; a piece of
`walk::<Segment>` runs from one with its frame's locals in the 8 bytes at RSP and above. -/
structure SegOn [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  held : SegHeld σ m.dmem sa h s pg pgt ga n gh tb
  consts : HintsConsts σ m S
  vtable : VtableAt m.dmem ∧ VtableOffStack σ m S
  constsOff : ConstsOffTable
  tableOff : TableOffStack m S ∧ TableBlocksOffStack tb m S
  stack : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g,
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  emptyStack : ∀ c ∈ emptyCtrls h, Apart c 16 (rspOf m - BitVec.ofNat 64 S) (S + 8)
  pools : SegPools σ m S (segRegions sa ga pgt n pg h gh s.mem.g)
  /-- The cache insert's pools: their bytes, read-only data off the stack, apart from each other
  and from the machine's regions. -/
  cachePools : HashTable.PoolsAt m.dmem cachePools ∧ Disjoint (HashTable.poolRegions cachePools) ∧
    ∀ r ∈ HashTable.poolRegions cachePools, ConstArea σ m S r.1 r.2 ∧
      ∀ r' ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 r'.1 r'.2
  /-- `walk::<Segment>`'s own constants (`segConsts`): their bytes, 16-aligned, read-only data off
  the stack, apart from the machine's regions. -/
  segConsts : HashTable.PoolsAt m.dmem SegWalk.segConsts ∧
    ∀ r ∈ HashTable.poolRegions SegWalk.segConsts, ConstArea σ m S r.1 r.2 ∧
      ∀ r' ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 r'.1 r'.2
  /-- The pools apart from `TABLE` and its blocks, which a call on the segment may write. -/
  poolsOff : OffTable tb segPoolRegions

/-- **A call on the segment's machine `s` at `sa`** (`SegOn`), RSP `8` modulo `16`. -/
structure SegCallPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (m : MachineData) : Prop
    extends SegOn rt S σ sa h s pg pgt ga n gh tb m where
  align : (rspOf m).toNat % 16 = 8

/-- What a call on the segment writes beside the stack and the runtime's memory: the segment,
its blocks, its own cells in the pages. -/
def SegW (sa : BitVec 64) (h : SegHdrs) (g : Segment) (pg : Nat → BitVec 64) (n : Nat)
    (p : BitVec 64) : Prop :=
  InRange sa segBytes p ∨ InRegions h.blocks p ∨ OwnCells g pg n p

/-- **A call on the segment's machine, returned**: the machine `s'` in memory in the tables `h'`
and `bounded_dlog`'s table `tb'` (`SegHeld`, the pages, the g-power table and its blocks kept);
memory changed only in what a call on the segment writes (`SegW`), in `W` and in `TABLE`'s memory, and
stays mapped but the runtime's own and the segment's old blocks;
the runtime owns only what it owned, what was unmapped and the segment's old blocks; the
segment's blocks swapped for `h'`'s, each new one handed out, and `TABLE`'s, if built; the new
tables' static groups old ones; the direction flag clear; the hole left alone (`HoleKept`); and the
call's own result `ret h'`. -/
def SegCallPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sa : BitVec 64)
    (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat)
    (gh : GPowHdr) (tb : Option GPowHdr) (s' : SegMem GPow) (W : BitVec 64 → Prop)
    (ret : SegHdrs → MachineData → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ HoleKept m m' ∧ ∃ (σ' : RtState) (h' : SegHdrs) (tb' : Option GPowHdr),
    RtPostRel rt S σ σ' (fun p ↦ SegW sa h s.seg pg n p ∨ W p ∨ TableMem tb' p) (InRegions h.blocks) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions h.blocks p) ∧
    SegHeld σ' m'.dmem sa h' s' pg pgt ga n gh tb' ∧ s'.mem.g = s.mem.g ∧ TableStep tb tb' ∧
    LiveSwap σ σ' h.blocks (h'.blocks ++ tableNew tb tb') ∧
    (∀ b ∈ h'.blocks, b ∈ h.blocks ∨ Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2) ∧
    (∀ b ∈ tableNew tb tb', Handed S σ σ' (InRegions h.blocks) m m' b.1 b.2) ∧
    (∀ c ∈ emptyCtrls h', c ∈ emptyCtrls h) ∧ ret h' m'

end

end ProverX64V3Clmul.Execute.SegWalk
