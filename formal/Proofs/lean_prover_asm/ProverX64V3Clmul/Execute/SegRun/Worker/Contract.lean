module

public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
public import ProverX64V3Clmul.Execute.SegRun.Worker.Pools
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.GPowTable
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0.Names
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment.Names
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.Execute.EmitCount
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import ProverAsm.Heavy
public import ProverAsm.Model.Segments.MemInv
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Shim.Spec

/-!
# The segment worker's kit and its read-only data (x86-64)

`WalkKit`: what `walk::<Segment>`'s proof takes of the shared data and of the heap that a segment's objects own, with the laws that a
change of memory keeps them. `SegWalk/Kit/Walk.lean` has its instance.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open ProverX64V3Clmul.Shim (SpecOrAlloc)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Parameters

@[expose] public section

/-- The 24 bytes at `a` hold the word `v`'s lanes. -/
def WordE (d : DataMem) (a : BitVec 64) (v : E) : Prop :=
  WordAt d a 8 v.c0.lane.toNat ∧ WordAt d (a + 8#64) 8 v.c1.lane.toNat ∧
    WordAt d (a + 16#64) 8 v.c2.lane.toNat

/-- **A witness entry's `Vec<F192>` at `a` holds `vs`**, on the shared reads `reads`: its header
(`VecHdrAt`), its 24 bytes read and not wrapping; its buffer not wrapping, value `v` at `24 v`
(`WordE`), each value's 24 bytes read. `Stream::pop` reads it (`Pop.PopPre`). -/
def EntryVecAt (reads : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (vs : List E) : Prop :=
  ∃ h : VecHdr, VecHdrAt d a h vs.length ∧ NoWrap a 24 ∧ (∀ q < 24, reads (a + BitVec.ofNat 64 q)) ∧
    NoWrap h.ptr (24 * vs.length) ∧ ∀ v (hv : v < vs.length),
      WordE d (h.ptr + BitVec.ofNat 64 (24 * v)) vs[v] ∧
        ∀ q < 24, reads (h.ptr + BitVec.ofNat 64 (24 * v) + BitVec.ofNat 64 q)

/-- **A stream's name at `a`, on the reads `reads`**: the `&str` in the stream's first 16 bytes (the
pointer `q` at `0`, the length `sl` at `8`, below `2 ^ 63`), its `sl` bytes not wrapping and
read. `Stream::pop`'s failing paths format it (`PopFailPre`). -/
def StreamNameIn (reads : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) : Prop :=
  ∃ q sl : Nat, WordAt d a 8 q ∧ WordAt d (a + 8#64) 8 sl ∧ sl < 2 ^ 63 ∧
    NoWrap (BitVec.ofNat 64 q) sl ∧ ∀ j < sl, reads (BitVec.ofNat 64 q + BitVec.ofNat 64 j)

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem Run Plan WalkState ExecError GPowTable maxSteps PlanWF)
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverAsm.Model.Segments (Prediction Arg Segment SegMem SegOut SharedGPowTable segMachine segInterp segOut segInit Walk Stop inRange low parLo predArgs)

@[expose] public section

/-! ## A segment's cells -/

/-! ## What `walk::<Segment>` keeps abstract -/

/-- A segment's bytes. -/
def segBytes : Nat := 272

/-- **The fresh objects' words the worker writes**, beyond `RunAt` and `SegAt` (`Run::new`,
`RowSet::new`, `Segment { .. }`): the run's six empty `Rows` (each its chunks' `Vec`, capacity
`0` and dangling pointer `8`, and its count `0`, at `48 + 32 i`), its profile `None` (`-1` at
`240`); the segment's empty `events`, `fixups` and `pending` (`Vec::new()`: capacity `0` at `0`,
`24`, `48`), its empty `overlay`, `links` and cache (`HashMap::default()`, at `120`, `152`, `192`:
hashbrown's static empty group `e`, bucket mask `0`, `growth_left` and `items` `0`; the worker
writes the overlay's and the links' last two at frame `360`, `368`, `392`, `400`, `segInitWords`)
and `nbump` `0` (at `265`); an empty `Vec<Lanes>`. The segment's tables then own no block and read
only the static empty group. -/
structure FreshAt (d : DataMem) (ra sa la e : BitVec 64) : Prop where
  rows : ∀ i < 6, WordAt d (ra + BitVec.ofNat 64 (48 + 32 * i)) 8 0 ∧
    WordAt d (ra + BitVec.ofNat 64 (56 + 32 * i)) 8 8 ∧
    WordAt d (ra + BitVec.ofNat 64 (64 + 32 * i)) 8 0 ∧
    WordAt d (ra + BitVec.ofNat 64 (72 + 32 * i)) 8 0
  prof : WordAt d (ra + 240#64) 8 (2 ^ 64 - 1)
  vecs : WordAt d sa 8 0 ∧ WordAt d (sa + 24#64) 8 0 ∧ WordAt d (sa + 48#64) 8 0
  cacheCtrl : WordAt d (sa + 192#64) 8 e.toNat ∧ WordAt d (sa + 200#64) 8 0 ∧
    WordAt d (sa + 208#64) 8 0 ∧ WordAt d (sa + 216#64) 8 0 ∧
    WordAt d (sa + 120#64) 8 e.toNat ∧ WordAt d (sa + 128#64) 8 0 ∧
    WordAt d (sa + 152#64) 8 e.toNat ∧ WordAt d (sa + 160#64) 8 0
  tabs : WordAt d (sa + 136#64) 8 0 ∧ WordAt d (sa + 144#64) 8 0 ∧ WordAt d (sa + 168#64) 8 0 ∧
    WordAt d (sa + 176#64) 8 0
  nbump : WordAt d (sa + 265#64) 1 0
  lanes : WordAt d la 8 0 ∧ WordAt d (la + 8#64) 8 8 ∧ WordAt d (la + 16#64) 8 0

/-- The seeds' table's block, if allocated (`mask > 0`; hashbrown's static empty table has none). -/
def seedBlock (x : SegTables) : List Region :=
  if x.seeds.mask = 0 then [] else [cellTableBlock x.seedCtrl x.seeds.mask]

/-- **What `walk::<Segment>`'s representation keeps abstract**, over the g-power table's model `T`,
with the laws the worker needs:

- `Shared d pl ga plan g`: the plan at `pl` is `plan` and the g-power table at `ga` is `g` (with
  `cpu::hints`' `TABLE`: CpuHints2's `TableBuilt` / `DlogSpec`), reading only `reads`
  (`shared_frame`); `gBlocks d ga g` names the g-power table's blocks (its header's, as `GPowAt`
  gives them), which `walk::<Segment>`'s precondition asks live;
- `Entries d e st`: the entries' slice `e` of a stream holds `st`'s entries (a witness stream's
  values, the plan's), reading only `reads` and not the cursor (`entries_frame`, `entries_next`);
  entry `j` a `Vec<F192>` at `24 j` into the slice (`entries_vec`: `SegWalk.EntryVecAt`, which
  `Stream::pop` reads);
- `Heap d ra sa la r g ks bl`: the run at `ra`, the segment at `sa` and the Keccak steps' `Vec` at
  `la` hold, beyond `RunAt`, `SegAt` and the `Vec`'s header, the values `r`, `g`, `ks` (the run's
  rows, its profile, the segment's cache, pending counts and `nbump`, the steps' lanes), and own
  exactly the heap blocks `bl`. It reads only their 288, 272, 24 bytes, the blocks and the
  read-only data `ro` (an empty table's control bytes are hashbrown's static empty group), wherever
  they are (`heap_move`); and it holds for the fresh objects the worker builds, which own the
  streams', the counts' and the seeds' blocks, their empty tables at a static group `e` among `ro`
  (`heap_init`): `e` 16-aligned and its 16 bytes `EMPTY`; the seeds' table at `88` the
  `RawTable<(u32, Cell)>` `Prediction::args` returned (`SeedTableAt`, the header the worker copied
  to `sa + 88`), its block data memory (the buckets' padding); the overlay and the links
  hashbrown's empty table (every control byte `EMPTY`, the links' keys `u32`s); no cache, pending
  count, bump or row. An out's representation (`OutAt`)
  whose objects own `bl` reads only the out's bytes, the blocks, the shared reads and `ro`
  (`out_frame`); and the objects copied into an out's bytes, their blocks, the shared reads and `ro`
  unchanged, are an out (`objs_out`, the worker's output's `memcpy`s). -/
structure WalkKit (T : Type) where
  Shared : DataMem → BitVec 64 → BitVec 64 → Plan → T → Prop
  Entries : DataMem → BitVec 64 × Nat → ProverAsm.Model.Execute.Stream → Prop
  reads : BitVec 64 → Prop
  gBlocks : DataMem → BitVec 64 → T → List Region
  shared_frame : ∀ d d' pl ga plan g, Shared d pl ga plan g →
    (∀ p, reads p → d'.get? p = d.get? p) → Shared d' pl ga plan g
  entries_frame : ∀ d d' e st, Entries d e st → (∀ p, reads p → d'.get? p = d.get? p) →
    Entries d' e st
  entries_next : ∀ d e st k, Entries d e st → Entries d e { st with next := k }
  entries_vec : ∀ d e st es, Entries d e st → st.entries = some es → ∀ j (hj : j < es.size),
    SegWalk.EntryVecAt reads d (e.1 + BitVec.ofNat 64 (24 * j)) es[j]
  /-- The read-only data the kit's predicates may read, which the laws require kept
  (`WorkerPre.kitRo` bounds it by `walkConsts`). -/
  ro : List Region
  Heap : DataMem → BitVec 64 → BitVec 64 → BitVec 64 → Run → Segment →
    Array LeanVM.Semantics.KeccakState → List Region → Prop
  heap_move : ∀ d d' ra sa la ra' sa' la' r g ks bl, Heap d ra sa la r g ks bl →
    (∀ i < runBytes, d'.get? (ra' + BitVec.ofNat 64 i) = d.get? (ra + BitVec.ofNat 64 i)) →
    (∀ i < segBytes, d'.get? (sa' + BitVec.ofNat 64 i) = d.get? (sa + BitVec.ofNat 64 i)) →
    (∀ i < 24, d'.get? (la' + BitVec.ofNat 64 i) = d.get? (la + BitVec.ofNat 64 i)) →
    (∀ p, InRegions bl p → d'.get? p = d.get? p) →
    (∀ p, InRegions ro p → d'.get? p = d.get? p) → Heap d' ra' sa' la' r g ks bl
  heap_init : ∀ d ra sa la e (r : Run) (g : Segment) hs es hc pcs x, RunAt d ra hs es hc pcs r →
    SegAt d sa x g → FreshAt d ra sa la e → (∀ p, InRange e 16 p → InRegions ro p) →
    BytesAt d e (List.replicate 16 HashTable.ctrlEmpty) → e.toNat % 16 = 0 →
    (x.seeds.mask = 0 → x.seedCtrl = e) →
    (∃ ts mp, Args.SeedTableAt d (sa + 88#64) x.seedCtrl ts mp ∧ ts.toSeg = x.seeds) →
    (∀ b ∈ seedBlock x, Mapped d b.1 b.2) →
    (∀ j, x.over.ctrl j = HashTable.ctrlEmpty) → (∀ j, x.links.ctrl j = HashTable.ctrlEmpty) →
    (∀ i, x.links.key i < 2 ^ 32) →
    g.cache = (fun _ ↦ none) → g.pending = #[] → g.nbump = 0 → g.rows = (fun _ ↦ 0) →
    Heap d ra sa la r g #[] (hs.block 40 ++ hc.block 4 ++ seedBlock x)
  out_frame : ∀ d d' o x (g : SegOut) bl,
    Heap d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl → OutAt d o x g →
    (∀ p, InRange o outBytes p ∨ InRegions bl p ∨ reads p → d'.get? p = d.get? p) →
    (∀ p, InRegions ro p → d'.get? p = d.get? p) → OutAt d' o x g
  objs_out : ∀ d d' ra sa la o r g ks bl hs es hc pcs x h, Heap d ra sa la r g ks bl →
    RunAt d ra hs es hc pcs r → SegAt d sa x g → VecHdrAt d la h ks.size →
    (∀ i < runBytes, d'.get? (o + BitVec.ofNat 64 i) = d.get? (ra + BitVec.ofNat 64 i)) →
    (∀ i < segBytes, d'.get? (o + 288#64 + BitVec.ofNat 64 i) = d.get? (sa + BitVec.ofNat 64 i)) →
    (∀ i < 24, d'.get? (o + 560#64 + BitVec.ofNat 64 i) = d.get? (la + BitVec.ofNat 64 i)) →
    (∀ p, InRegions bl p ∨ reads p → d'.get? p = d.get? p) →
    (∀ p, InRegions ro p → d'.get? p = d.get? p) → ∃ x', OutAt d' o x' (r, g, ks)
  /-- The steps' `Vec`'s block (200-byte elements, its header at `la`) is among the blocks `bl`
  the objects own. -/
  heap_lanes : ∀ d ra sa la r g ks bl h n, Heap d ra sa la r g ks bl → VecHdrAt d la h n →
    ∀ b ∈ h.block 200, b ∈ bl
  /-- The run's streams' `Vec`'s block (40-byte elements, its header at `ra`) is among `bl`. -/
  heap_streams : ∀ d ra sa la r g ks bl hs n, Heap d ra sa la r g ks bl → VecHdrAt d ra hs n →
    ∀ b ∈ hs.block 40, b ∈ bl
  /-- The run's counts' `Vec`'s block (4-byte elements, its header at `ra + 24`) is among `bl`. -/
  heap_counts : ∀ d ra sa la r g ks bl hc n, Heap d ra sa la r g ks bl → VecHdrAt d (ra + 24#64) hc n →
    ∀ b ∈ hc.block 4, b ∈ bl
  /-- The run's `RowSet` at `ra + 48` (`WalkMem.RowSetAt`), its blocks among `bl`. -/
  heap_rows : ∀ d ra sa la r g ks bl, Heap d ra sa la r g ks bl →
    ∃ rh, WalkMem.RowSetAt d (ra + 48#64) rh ∧ ∀ b ∈ WalkMem.rowSetBlocks rh, b ∈ bl

/-! ## `walk::<Segment>` -/

/-- A `Result<bool, ExecError>`'s bytes, as the worker reserves them. -/
def walkResBytes : Nat := 104

/-- `KECCAK`'s read-only tables (`WalkMem.keccakRoLabels`: the handler's own and its callee
`place_value`'s pools, `WalkMem.placeValueRoLabels`) as regions. -/
def keccakRoRegions [Kraken.Labels] : List Region :=
  WalkMem.keccakRoLabels.map fun o ↦ (addrOf o.1, o.2)

/-- **The read-only data a walk's callees read** (all in `.rodata`): `cpu::hints`' lookups
(`lookupLabels`, 16 bytes each), `FROBENIUS` (6144 bytes), `TABLE`'s closure's vtable word (the 8
bytes at 32), the pools (`segPoolRegions`), hashbrown's static empty group (16 bytes), `KECCAK`'s
tables (`keccakRoRegions`), the strings `ExecError::new` reads (`errConstRegions`). -/
def walkConsts [Kraken.Labels] : List Region :=
  Hints.lookupLabels.map (fun l ↦ (addrOf l, 16)) ++
    [(addrOf Field.Inv.frobLabel, 6144), (addrOf Hints.vtableLabel + 32#64, 8)] ++
    SegWalk.segPoolRegions ++ ((addrOf emptyGroupLabel, 16) :: keccakRoRegions) ++ errConstRegions

/-- `walk::<Segment>`'s jump tables: the hint loop's (`.LJTI520_0`, 16 entries, `RHint`'s order)
and the opcode dispatch's (`.LJTI520_1`, 6 entries, `Op`'s order). -/
def segJtLabel : Nat → Label
  | 0 => ".LJTI520_0"
  | _ => ".LJTI520_1"

/-- Table `t`'s targets, the ingested labels of `.LJTI520_<t>`'s entries (`.LBB520_<n>` is
`.LSegmentsSegment_<n>`): `FrameAddress`, `AllocFrames`, `Alloc`, `AllocDyn`, `AllocArm`,
`CellAddress`, `WitnessStack`, `WitnessHeap`, `Log2Ceil`, `BitDecompose`, `BitDecomposeExp`,
`DigitDecomposeExp`, `WindowsExp`, `FieldLimbs`, `Inverse`, `Print`; `Xor` and `Mul`, `Set`,
`Deref`, `Jump`, `Keccak`. -/
def segJtTargets : Nat → List Label
  | 0 => [32, 125, 76, 87, 52, 132, 146, 92, 180, 68, 173, 45, 60, 138, 38, 77].map
      fun n ↦ s!".LSegmentsSegment_{n}"
  | _ => [809, 809, 838, 829, 855, 845].map fun n ↦ s!".LSegmentsSegment_{n}"

/-- **The jump tables in `d`**: table `t`'s entry `j`, the `i32` at its label plus `4 j`, is its
target's offset from the table. -/
def SegJtAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ t < 2, ∀ j (hj : j < (segJtTargets t).length), ∃ v : BitVec 32,
    WordAt d (addrOf (segJtLabel t) + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
      addrOf (segJtLabel t) + v.signExtend 64 = (Kraken.label! (segJtTargets t)[j]).toBitVec

/-! ## The out's drop -/

/-! ## The worker -/

end

end ProverX64V3Clmul.Execute.SegRun
