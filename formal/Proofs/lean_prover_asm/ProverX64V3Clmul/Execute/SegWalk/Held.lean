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
- the shared g-power table (`GPowAt`, `cpu::hints`' contracts) and `bounded_dlog`'s `TABLE`
  (`DlogTableAt`), which a miss in the coarse index may build.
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

/-- The control pointers of the segment's tables of one bucket, hashbrown's static empty group
(16 `EMPTY` bytes, owned by no table). -/
def emptyCtrls (h : SegHdrs) : List (BitVec 64) :=
  (if h.x.seeds.mask = 0 then [h.x.seedCtrl] else []) ++
    (if h.x.over.mask = 0 then [h.x.overCtrl] else []) ++
    (if h.x.links.mask = 0 then [h.x.linkCtrl] else []) ++
    (if h.cx.t.mask = 0 then [h.cx.ctrl] else [])

/-! ## A call on the segment -/

end

end ProverX64V3Clmul.Execute.SegWalk
