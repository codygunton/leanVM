module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
public import ProverX64V3Clmul.Execute.SegRun.Worker.Pools
public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Model
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0.Names
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment.Names
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Segments.CountBound
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Shim.Spec

/-!
# The segment worker: its contract and its callees' (x86-64)

The segment worker is `map_collect`'s range closure (`ExecuteRunClosure0`, `segments.rs:299-349`,
794 lines, 62 blocks): called with the closure's environment (RDI) and a range of segments `lo..hi`
(RSI, RDX), for each segment `c` it

1. computes the predicted starts of iterations `a = bounds[c]` and `b = bounds[c + 1]` (the
   cursors in two `malloc`'d blocks, `segments.rs:84`);
2. calls `Prediction::args(a)`, writes the arguments at or above `LOW` of a segment but the first
   into its own pages, and erases them from the map (`retain`), which becomes the seeds;
3. calls `Prediction::own(a, b)` and builds the `Segment` (empty overlay, links, cache, events,
   fixups and pending counts), the streams with the cursors of `a` (`malloc`, a copy loop), the
   bytecode counts (`calloc`) and the `Run`;
4. calls `walk::<Segment>` to `pred.stop(b)`;
5. writes output `c` (`Option<Out>`): `Some` of the run, the segment and the Keccak steps if the
   walk stopped and the segment did not give up; else `None`, dropping them
   (`drop_glue::<(Run, Segment, Vec<Lanes>)>`) and the walk's error;
6. frees the cursors' blocks.

This module states the worker's contract (`WorkerSpec`: per segment of the range, `SegDone`) and
the contracts of the callees no other module states, as hypotheses of its proof:
`walk::<Segment>` (`SegWalkSpec`) and the out's drop (`OutDropSpec`); `Prediction::args`'s is
`SegRun.Args.ArgsSpec`. What `walk::<Segment>`'s representation keeps abstract (the plan, the g-power
table, `TABLE`, the streams' entries; the heap of a run, a segment and their Keccak steps) is a
`WalkKit`: its laws say what the worker needs of it (a frame, relocation, the fresh objects the
worker builds), and `walk::<Segment>`'s proof instantiates it.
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

/-- **A stream's name stays** on more reads, in memory that agrees on the stream's first 16
bytes. -/
theorem StreamNameIn.transfer {R R' : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    (h : StreamNameIn R d a) (hR : ∀ p, R p → R' p)
    (hag : ∀ i < 16, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    StreamNameIn R' d' a := by
  obtain ⟨q, sl, hq, hsl, hlt, hnw, hrd⟩ := h
  refine ⟨q, sl, hq.of_agree fun i hi ↦ hag i (by omega), hsl.of_agree fun i hi ↦ ?_, hlt, hnw,
    fun j hj ↦ hR _ (hrd j hj)⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hag _ (by omega)

/-- **A stream's name stays** in memory that agrees on the stream's 40 bytes. -/
theorem StreamNameIn.agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    (h : StreamNameIn R d a) (hag : ∀ p, InRange a 40 p → d'.get? p = d.get? p) :
    StreamNameIn R d' a :=
  h.transfer (fun _ h ↦ h) fun _ hi ↦ hag _ (ProverX64V3Clmul.Hints.inRange_off0 (by omega))

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters
open ProverAsm.Model.Execute (Cell Mem Run Plan WalkState ExecError GPowTable maxSteps PlanWF
  cellBumps cellBumps_room)
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverAsm.Model.Segments (Prediction Arg Segment SegMem SegOut SharedGPowTable segMachine
  segInterp segOut segInit Walk Stop inRange low parLo predArgs CountsAtMost segInit_view_count_le)

@[expose] public section

/-! ## A segment's cells -/

/-- `Segment::own` (`segments.rs:531`) on the segment's values. -/
def segOwn (g : Segment) (k : Nat) : Bool := inRange g.own.1 k || inRange g.own.2 k

/-- Another segment's cell, or past every segment's (`segments.rs:548`). -/
def segForeign (g : Segment) (k : Nat) : Bool :=
  !inRange g.next k && Nat.ble low k && Nat.ble g.parLo k

/-- The cells of memory's pages a segment reads or writes: its own, and those `over` reads from
the pages (`segments.rs:555`): neither the next segment's first frame nor another segment's. -/
def segReads (g : Segment) (k : Nat) : Bool := segOwn g k || !(inRange g.next k || segForeign g k)

/-- The 32 bytes of cell `k` in the pages at `pg`. -/
def cellReg (pg : Nat → BitVec 64) (k : Nat) : Region := (cellAddr pg k, cellBytes)

/-- The bytes of a segment's own cells in the pages at `pg`, of `n` pages. -/
def OwnCells (g : Segment) (pg : Nat → BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ∃ k < pageCells * n, segOwn g k = true ∧ InRange (cellAddr pg k) cellBytes p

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

/-- **The `Stop` at `a` is `stop`** (`enum Stop`): `Stop::At`'s tag `2` (`u32`), its pc and stream
(`u32` at `4`, `8`) and its pops (at `16`). -/
def StopAt (d : DataMem) (a : BitVec 64) : Stop → Prop
  | .at pc stream pops => WordAt d a 4 2 ∧ WordAt d (a + 4#64) 4 pc ∧
      WordAt d (a + 8#64) 4 stream ∧ WordAt d (a + 16#64) 8 pops
  | _ => False

/-- **The walk's error at `a` owns exactly the blocks `eb`** (`ExecError`): its site's `String`
(capacity, not the `Ok` niche `-1`, at `0`, pointer at `8`), and if its fault is `Witness` (tag
`5` at `24`) the message's `String` (at `32`, `40`); each a block of `eb` unless of capacity `0`,
the site's first, the two at distinct addresses. -/
def ErrAt (d : DataMem) (a : BitVec 64) (eb : List Region) : Prop :=
  ∃ cap ptr tag cap' ptr' : Nat, WordAt d a 8 cap ∧ cap < 2 ^ 63 ∧ WordAt d (a + 8#64) 8 ptr ∧
    WordAt d (a + 24#64) 4 tag ∧
    (tag = 5 → WordAt d (a + 32#64) 8 cap' ∧ WordAt d (a + 40#64) 8 ptr') ∧
    (cap ≠ 0 → tag = 5 → cap' ≠ 0 → ptr ≠ ptr') ∧
    eb = (if cap = 0 then [] else [(BitVec.ofNat 64 ptr, cap)]) ++
      (if tag = 5 ∧ cap' ≠ 0 then [(BitVec.ofNat 64 ptr', cap')] else [])

/-- The objects of a walk at `ra`, `sa`, `la` hold the run (its streams' entries `Entries`, its
streams' `Vec`'s capacity below `2^63`, `RawVec`'s `isize::MAX` bound), the
segment and the steps of `y`, own `bl`, and the segment's pages are the `n` pages at `pgt`, the
g-power table at `ga`. -/
structure ObjsAt {T : Type} (K : WalkKit T) (d : DataMem) (ra sa la pgt ga : BitVec 64) (n : Nat)
    (y : WalkState T × SegOut) (bl : List Region) : Prop where
  run : ∃ hs es hc pcs, RunAt d ra hs es hc pcs y.2.1 ∧ hs.cap.toNat < 2 ^ 63 ∧
    ∀ i (hi : i < y.2.1.streams.size), K.Entries d (es i) y.2.1.streams[i]
  seg : ∃ x, SegAt d sa x y.2.2.1
  lanes : ∃ h, VecHdrAt d la h y.2.2.2.size
  heap : K.Heap d ra sa la y.2.1 y.2.2.1 y.2.2.2 bl
  pages : WordAt d (sa + 72#64) 8 pgt.toNat ∧ WordAt d (sa + 80#64) 8 n
  g : WordAt d (sa + 184#64) 8 ga.toNat

/-- The regions a walk from `m` writes: the result, its objects, their blocks, the segment's own
cells. -/
def WalkW (m : MachineData) (bl : List Region) (g : Segment) (pg : Nat → BitVec 64) (n : Nat)
    (p : BitVec 64) : Prop :=
  InRegions ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl) p ∨ OwnCells g pg n p

/-- The bytes a walk from `m` writes (`WalkW`), or reads beside the shared reads: the page
pointers at `pgt`, the `n` pages. -/
def WalkT (m : MachineData) (bl : List Region) (g : Segment) (pg : Nat → BitVec 64) (pgt : BitVec 64)
    (n : Nat) (p : BitVec 64) : Prop :=
  WalkW m bl g pg n p ∨ InRange pgt (8 * n) p ∨ ∃ i < n, InRange (pg i) (cellBytes * pageCells) p

/-- `KECCAK`'s read-only tables (`WalkMem.keccakRoLabels`: the handler's own and its callee
`place_value`'s pools, `WalkMem.placeValueRoLabels`) as regions. -/
def keccakRoRegions [Kraken.Labels] : List Region :=
  WalkMem.keccakRoLabels.map fun o ↦ (addrOf o.1, o.2)

/-- **The read-only data a walk's callees read** (all in `.rodata`): `cpu::hints`' lookups
(`lookupLabels`, 16 bytes each), `FROBENIUS` (6144 bytes), `TABLE`'s closure's vtable word (the 8
bytes at 32), `Once::call`'s GOT slot (`Hints.errnoSlot`), the pools (`segPoolRegions`), hashbrown's static empty group (16 bytes), `KECCAK`'s
tables (`keccakRoRegions`), the strings `ExecError::new` reads (`errConstRegions`). -/
def walkConsts [Kraken.Labels] : List Region :=
  Hints.lookupLabels.map (fun l ↦ (addrOf l, 16)) ++
    [(addrOf Field.Inv.frobLabel, 6144), (addrOf Hints.vtableLabel + 32#64, 8), (Hints.errnoSlot, 8)] ++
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

/-- The jump tables' regions, `4` bytes an entry. -/
def segJtRegions [Kraken.Labels] : List Region :=
  [(addrOf (segJtLabel 0), 4 * (segJtTargets 0).length),
    (addrOf (segJtLabel 1), 4 * (segJtTargets 1).length)]

/-- **The jump tables in `d`**: table `t`'s entry `j`, the `i32` at its label plus `4 j`, is its
target's offset from the table. -/
def SegJtAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ t < 2, ∀ j (hj : j < (segJtTargets t).length), ∃ v : BitVec 32,
    WordAt d (addrOf (segJtLabel t) + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
      addrOf (segJtLabel t) + v.signExtend 64 = (Kraken.label! (segJtTargets t)[j]).toBitVec

/-- **Room for `cellBumps` bumps of each cell per step left** at the state `x` (the most one step
bumps a cell, `ProverAsm.Model.Execute.CountBound`): every cell's count as the segment sees it
(`slot`'s cell, its own or its overlay cell), plus `cellBumps` for each of the `maxSteps - steps`
steps left, is below `2^32`.

A segment's run restarts its steps at `0` while its cells carry the run's counts: it holds at a
segment's start when those counts are at most `cellBumps · maxSteps` (`CountsRoom.of_le`), as a
serial run's are (`walk_cnt_le`). -/
def CountsRoom {T : Type} (x : WalkState T × SegOut) : Prop :=
  SegWalk.CountsFit (cellBumps * (maxSteps - x.2.1.steps)) (⟨x.1.1, x.2.2.1⟩ : SegMem T)

/-- **Room from a bound on the counts**: counts at most `cellBumps` times the step limit leave room
for `cellBumps` bumps per step left (`cellBumps_room`, `2 · 10 · 2^27 < 2^32`). -/
theorem CountsRoom.of_le {T : Type} {x : WalkState T × SegOut}
    (h : ∀ k, ((⟨x.1.1, x.2.2.1⟩ : SegMem T).view k).count ≤ cellBumps * maxSteps) :
    CountsRoom x := fun k ↦ by
  rw [ProverAsm.Model.Segments.SegMem.slot_fst]
  have h1 := h k
  have h2 := cellBumps_room
  have h3 : cellBumps * (maxSteps - x.2.1.steps) ≤ cellBumps * maxSteps :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

/-- **`walk::<Segment>`'s precondition**, the runtime at `σ` with `S` bytes of stack, from the
state `x` to `stop`: RDI the result's bytes, RSI the plan, RDX the segment, RCX the run, R8 the
Keccak steps, R9 the stop (`StopAt`); the objects hold `x` (`ObjsAt`) and own the live blocks
`bl`; the `n` page pointers `pg` at `pgt`, memory's pages; every cell the segment reads holds
`x`'s memory's; the segment's `Vec`s below `2^63` bytes; the read-only data its callees read off
`TABLE` (`roOff`); what it writes (`WalkW`) is data memory
that does not wrap, apart from the stack, the runtime's memory, its GOT slots, the shared reads and
the cells it only reads, and the objects and blocks are pairwise apart. -/
structure SegWalkPre [Kraken.Labels] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat)
    (σ : RtState) (plan : Plan) (x : WalkState T × SegOut) (stop : Stop) (pg : Nat → BitVec 64)
    (pgt ga : BitVec 64) (n : Nat) (bl : List Region) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  stop : StopAt m.dmem (reg m .r9) stop
  shared : K.Shared m.dmem (reg m .rsi) ga plan x.1.1.g
  objs : ObjsAt K m.dmem (reg m .rcx) (reg m .rdx) (reg m .r8) pgt ga n x bl
  /-- The segment's `Vec`s below `2^63` bytes (`RawVec`'s `isize::MAX` bound), which `grow_one`
  asks. -/
  caps : ∀ xt, SegAt m.dmem (reg m .rdx) xt x.2.2.1 → xt.CapsOk
  /-- The segment fresh, as `segInit` builds it: no rows recorded (the prologue's empty `RowSet`
  matches it), no pending counts, no bump. -/
  fresh : x.2.2.1.rows = (fun _ ↦ 0) ∧ x.2.2.1.pending = #[] ∧ x.2.2.1.nbump = 0
  /-- The run's six tables of rows new: the chunks' `Vec` of each is `Vec::new`'s, at the dangling address `8`. So the tables that
  the walk leaves are aligned (`RowTable.Aligned`), which `ObjsAt`'s heap does not say. -/
  rowsNew : ∀ t < 6, WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (56 + 32 * t)) 8 8
  live : BlocksLive σ m.dmem bl
  disj : Disjoint ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl)
  res : Mapped m.dmem (reg m .rdi) walkResBytes
  pageCount : x.1.1.pages = n
  page : ∀ i < n, WordAt m.dmem (pgt + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  cells : ∀ k < pageCells * n, segReads x.2.2.1 k = true →
    CellAt m.dmem (cellAddr pg k) (x.1.1.cells k)
  wOk : ∀ p, WalkW m bl x.2.2.1 pg n p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ K.reads p ∧
    (∀ k < pageCells * n, segReads x.2.2.1 k = true → segOwn x.2.2.1 k = false →
      ¬ InRange (cellAddr pg k) cellBytes p)
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW m bl x.2.2.1 pg n (gotAddr l + BitVec.ofNat 64 i)
  /-- Each op's bytecode count at most the steps: the dispatch's `incl` on the `u32` count
  (`bytecode_count[pc] += 1`, directives 4478 to 4486) does not wrap (`ModelOk.counts`). -/
  countsLe : ∀ i, x.2.1.bytecodeCount i ≤ x.2.1.steps
  /-- Room for the walk's count bumps (`CountsRoom`), so the code's `u32` counts (`incl`) match
  the model's (`ModelOk.room`). -/
  countsRoom : CountsRoom x
  /-- The stop's 24 bytes: data memory, not wrapping, none of what the walk writes or of the stack.
  The prologue reads them (directives 77 to 83) as a read-only region of its walk. -/
  stopOk : Mapped m.dmem (reg m .r9) 24 ∧ NoWrap (reg m .r9) 24 ∧
    ∀ p, InRange (reg m .r9) 24 p → ¬ WalkW m bl x.2.2.1 pg n p ∧ ¬ scratchRet m S p
  /-- The blocks are not empty: the loop's `Held.pos` (each block a region of the loop's
  `Disjoint`). -/
  pos : ∀ b ∈ bl, 0 < b.2
  /-- The segment's, the run's and the `Vec<Lanes>`' bytes are data memory: the prologue reads the
  run's words and writes its placeholders (directives 15 to 76), the loop's `Held.mapped` and
  `SegHeld.mapped`. -/
  objsMapped : Mapped m.dmem (reg m .rdx) segBytes ∧ Mapped m.dmem (reg m .rcx) runBytes ∧
    Mapped m.dmem (reg m .r8) 24
  /-- The bytecode counts (the run's `Vec` at `24`, its length at `40`) one per op at least: the
  dispatch's `bytecode_count[pc] += 1` (directives 4478 to 4486) indexes them unchecked, the loop's
  `TakenAt`. -/
  countsLen : ∃ k, WordAt m.dmem (reg m .rcx + 40#64) 8 k ∧ plan.prog.size ≤ k
  /-- The plan's hints ones the code computes as the model does, none a print hint (`PlanWF`,
  `Compiled.Good.planNew_wf` of the statement's input), as `WalkMemPre.planWF`. -/
  planWF : PlanWF plan
  /-- Each stream's name (`StreamNameIn`, the `&str` in its first 16 bytes) on the shared reads, for
  the run's streams' `Vec` `hs` at its entry: `Stream::pop`'s failing paths format it
  (`PopFailPre`). Its source is the plan's hints' names (`ExecOnce.HintNameAt`), which `Plan::new`
  copies into the streams and the worker into its copy of them. -/
  names : ∀ hs es hc pcs, RunAt m.dmem (reg m .rcx) hs es hc pcs x.2.1 →
    ∀ i < x.2.1.streams.size,
      SegWalk.StreamNameIn K.reads m.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  /-- A table of the segment of bucket mask `0` (the seeds at `88`, the overlay at `120`, the
  links at `152`, the cache at `192`; the mask at `+ 8`) is hashbrown's static empty table: its
  control pointer the static empty group, which no table owns and the walk's inserts replace
  (`emptyCtrls`, `SegHeld.empty`). -/
  emptyCtrl : ∀ o ∈ [88, 120, 152, 192], WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 (o + 8)) 8 0 →
    WordAt m.dmem (reg m .rdx + BitVec.ofNat 64 o) 8 (addrOf emptyGroupLabel).toNat
  /-- The shared reads (the plan, the g-power table) are data memory, none of the runtime's, of
  the stack, of a GOT slot or of `TABLE`'s memory in either state: the loop's frame, its callees'
  stack and `TABLE`, which calls on the segment write, lie apart from the plan and the g-power table
  the loop reads (`Held.readsOk`; `SegHeld.notOwned`, `got`, `offTable` of the g-power table). -/
  readsOk : ∀ p, K.reads p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧
    (∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → ¬ Hints.TableMem tb p
  /-- The g-power table's blocks (`gBlocks`) live: `GPow::find`'s contract asks them (`SegHeld.gLive`). -/
  gLive : BlocksLive σ m.dmem (K.gBlocks m.dmem ga x.1.1.g)
  /-- The page pointers and the pages: at least one page; not wrapping, the pages pairwise apart
  and apart from the pointers; each byte data memory, none of the runtime's, of the stack, of the
  shared reads, of the objects or their blocks, or of a GOT slot. The cells are loaded and stored
  through `pg` while the loop's frame, its objects, the g-power table and the runtime's memory lie
  elsewhere (`SegHeld.mapped`, `disj`, `notOwned`, `got`, `pagesPos`; `SegOn.stack`;
  `Held.rowsSeg`, `disj`, `reads`). -/
  pages : 0 < n ∧ NoWrap pgt (8 * n) ∧ (∀ i < n, NoWrap (pg i) (cellBytes * pageCells)) ∧
    (∀ i < n, ∀ j < n, i ≠ j →
      Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells)) ∧
    (∀ i < n, Apart pgt (8 * n) (pg i) (cellBytes * pageCells)) ∧
    ∀ p, (InRange pgt (8 * n) p ∨ ∃ i < n, InRange (pg i) (cellBytes * pageCells) p) →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ K.reads p ∧
      ¬ InRegions ([(reg m .rdi, walkResBytes), (reg m .rdx, segBytes), (reg m .rcx, runBytes),
        (reg m .r8, 24)] ++ bl) p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i
  /-- The read-only data the walk's callees read lies off `bounded_dlog`'s `TABLE` and the table
  built in it, which a call on the segment may write: the lookups and `FROBENIUS`
  (`ConstsOffTable`), the vtable's word and the pools (`walkRo`), for `TABLE` in either state. -/
  roOff : Hints.ConstsOffTable ∧ ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb SegWalk.walkRo
  /-- `walk::<Segment>`'s own constants (`segConsts`): their bytes, 16-aligned, read-only data off
  the stack, none of them what the walk writes or the shared reads. -/
  segConsts : HashTable.PoolsAt m.dmem SegWalk.segConsts ∧
    ∀ r ∈ HashTable.poolRegions SegWalk.segConsts, Hints.ConstArea σ m S r.1 r.2 ∧
      ∀ p, InRange r.1 r.2 p → ¬ WalkW m bl x.2.2.1 pg n p ∧ ¬ K.reads p
  /-- The strings `ExecError::new` reads (`ErrConstsAt`), off `TABLE` in either state; `roApart`
  keeps them off what the walk writes and the shared reads (`walkConsts`). -/
  errConsts : ErrConstsAt σ m S ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb errConstRegions
  /-- `KECCAK`'s tables (`WalkMem.KeccakConsts`): read-only data off the stack, none the
  runtime's, off `TABLE` in either state; `roApart` keeps them off what the walk writes and the
  shared reads (`walkConsts`). -/
  keccakConsts : WalkMem.KeccakConsts m.dmem ∧
    (∀ r ∈ keccakRoRegions, Hints.ConstArea σ m S r.1 r.2) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb keccakRoRegions
  /-- The segment's own cells lie in the `n` pages: the page index of an own cell is in the page
  table (its bounds check, `.LBB520_898`, is dead). -/
  ownPaged : ∀ k, segOwn x.2.2.1 k = true → k < pageCells * n
  /-- `bounded_dlog`'s `TABLE` in a state `tb` (`DlogTableAt`): off the stack, the built table's
  blocks not empty, apart from the static empty group, its bytes and blocks none of what the walk
  writes, the page pointers or the pages (`WalkT`). -/
  table : ∃ tb, Hints.DlogTableAt σ m.dmem tb ∧ Hints.TableOffStack m S ∧
    Hints.TableBlocksOffStack tb m S ∧
    (∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    Hints.OffTable tb [(addrOf emptyGroupLabel, 16)] ∧
    ∀ p, Hints.TableMem tb p → ¬ WalkT m bl x.2.2.1 pg pgt n p
  /-- `cpu::hints`' constants (`HintsConsts`) and `TABLE`'s closure's vtable (`VtableAt`), read-only
  data off the stack. -/
  hints : Hints.HintsConsts σ m S ∧ Hints.VtableAt m.dmem ∧ Hints.VtableOffStack σ m S
  /-- The pools `over` and `link` read (`poolRegions`) and the cache insert's (`cachePools`): their
  bytes, the lookups 16-aligned, read-only data off the stack; the static empty group's 16 `EMPTY`
  bytes, read-only data off the stack, not a GOT slot. -/
  pools : (∀ l ∈ [SegWalk.overPoolLabel, SegWalk.linkPoolLabel],
      BytesAt m.dmem (addrOf l) SegWalk.poolBytes ∧ (addrOf l).toNat % 16 = 0) ∧
    BytesAt m.dmem (addrOf SegWalk.unwrittenLabel) (List.replicate 32 0) ∧
    HashTable.PoolsAt m.dmem SegWalk.cachePools ∧
    Disjoint (HashTable.poolRegions SegWalk.cachePools) ∧
    (∀ r ∈ SegWalk.poolRegions ++ HashTable.poolRegions SegWalk.cachePools,
      Hints.ConstArea σ m S r.1 r.2) ∧
    BytesAt m.dmem (addrOf emptyGroupLabel) (List.replicate 16 HashTable.ctrlEmpty) ∧
    Hints.ConstArea σ m S (addrOf emptyGroupLabel) 16 ∧ GotApart (addrOf emptyGroupLabel) 16
  /-- The read-only data (`walkConsts`) is none of what the walk writes, the page pointers, the
  pages (`WalkT`) or the shared reads. -/
  roApart : ∀ r ∈ walkConsts, ∀ p, InRange r.1 r.2 p → ¬ WalkT m bl x.2.2.1 pg pgt n p ∧ ¬ K.reads p
  /-- The jump tables (`SegJtAt`): read-only data off the stack, none of what the walk writes, the
  page pointers, the pages or the shared reads, off `TABLE` in either state. -/
  jt : SegJtAt m.dmem ∧ ∀ r ∈ segJtRegions, Hints.ConstArea σ m S r.1 r.2 ∧ GotApart r.1 r.2 ∧
    (∀ p, InRange r.1 r.2 p → ¬ WalkT m bl x.2.2.1 pg pgt n p ∧ ¬ K.reads p) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb [r]
  /-- The program's address `prog`, the plan's word at `72` (the prologue copies it to
  `88(%rsp)`), and the program's sites (`SitesAt`, which `ExecError::new` reads), their bytes
  (`sitesFoot`) none of the runtime's, of what the walk writes, the page pointers or the pages
  (`WalkT`), of the g-power table or its blocks (`gBlocks`), of `TABLE`'s memory in either state,
  or of the stack: all of these lie among the loop's regions while `ExecError::new` reads the sites
  (`Held.sites`). -/
  sites : ∃ prog : Nat, WordAt m.dmem (reg m .rsi + 72#64) 8 prog ∧
    SegWalk.SitesAt m.dmem (BitVec.ofNat 64 prog) ∧
    ∀ p, SegWalk.sitesFoot m.dmem (BitVec.ofNat 64 prog) p → ¬ σ.own p ∧
      ¬ WalkT m bl x.2.2.1 pg pgt n p ∧
      ¬ InRegions ((ga, Hints.gpowBytes) :: K.gBlocks m.dmem ga x.1.1.g) p ∧
      (∀ tb, Hints.DlogTableAt σ m.dmem tb → ¬ Hints.TableMem tb p) ∧ ¬ scratchRet m S p

/-- **`walk::<Segment>`'s postcondition**: the model's walk from `x` to `stop` ends in `r`; the
runtime goes to `σ'`, memory changing only in what the walk writes (`WalkW`) and `TABLE`'s memory
(`TableMem`, the table built in it), the runtime owning no byte it did not own but the blocks `bl`
(those the walk frees) and unmapped ones, the direction flag clear; the objects hold a state (the
walk's end if it returned) and own `bl'`, the live blocks `bl` swapped for `bl'`, the error's `eb`
and the blocks of the table built `tn` (`bl'`, `eb` and `tn` pairwise apart, `bl'` none empty), each new
one handed out; `TABLE` from its state `tb` at the entry to `tb'`, `tn` its new blocks, none empty
(as the next segment's `SegWalkPre.table` asks); the result is `Ok(b)` (`-1`, then `b`), the run's
`RowSet` holding the walk's rows (`RowsRan`) and its bytecode counts as many as at the entry, or an
error owning `eb` (`ErrAt`); either way the segment's own cells hold the end's memory's (after an error,
those of the state the walk stopped in); the hole left alone (`HoleKept`). -/
def SegWalkPost [Kraken.Labels] {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T)
    (rt : Runtime) (S : Nat) (σ : RtState) (plan : Plan) (x : WalkState T × SegOut) (stop : Stop)
    (pg : Nat → BitVec 64) (pgt ga : BitVec 64) (n : Nat) (bl : List Region)
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (r : Except ExecError (Bool × (WalkState T × SegOut))) (y : WalkState T × SegOut)
    (bl' eb tn : List Region) (tb' : Option Hints.GPowHdr),
    Walk (segInterp plan) stop x r ∧
    RtPostRel rt S σ σ' (fun p ↦ WalkW m bl x.2.2.1 pg n p ∨ Hints.TableMem tb' p) (InRegions bl) m m' ∧
    m'.df = false ∧
    (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) ∧
    ObjsAt K m'.dmem (reg m .rcx) (reg m .rdx) (reg m .r8) pgt ga n y bl' ∧
    LiveSwap σ σ' bl (bl' ++ eb ++ tn) ∧ Disjoint (bl' ++ eb ++ tn) ∧ (∀ b ∈ bl', 0 < b.2) ∧
    (∀ b ∈ bl' ++ eb ++ tn, b ∈ bl ∨ Handed S σ σ' (InRegions bl) m m' b.1 b.2) ∧
    (∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.DlogTableAt σ' m'.dmem tb' ∧
      Hints.TableStep tb tb' ∧ tn = Hints.tableNew tb tb' ∧
      ∀ hb, tb' = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    (match r with
      | .ok (b, y') => y = y' ∧ eb = [] ∧ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
          WordAt m'.dmem (reg m .rdi + 8#64) 1 (if b then 1 else 0) ∧
          RowsRan plan stop x (reg m .rcx + 48#64) bl' m'.dmem ∧
          ∀ k, WordAt m.dmem (reg m .rcx + 40#64) 8 k → WordAt m'.dmem (reg m .rcx + 40#64) 8 k
      | .error _ => ErrAt m'.dmem (reg m .rdi) eb) ∧
    (∀ k < pageCells * n, segOwn x.2.2.1 k = true →
      CellAt m'.dmem (cellAddr pg k) (y.1.1.cells k)) ∧
    HoleKept m m'

/-- **The contract of `walk::<Segment>`**, at its entry. -/
def SegWalkSpec [Host] {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan (x : WalkState T × SegOut) stop pg pgt ga n bl,
    SpecOrStop (Kraken.label! SegmentsSegment.entryLabel)
      (SegWalkPre K rt S σ plan x stop pg pgt ga n bl)
      (SegWalkPost K rt S σ plan x stop pg pgt ga n bl)

/-! ## The out's drop -/

/-- **Where an out at RDI and its blocks `bl` lie**, for a call with `S` bytes of stack: the out's bytes
are data memory, do not wrap around and are apart from the runtime's GOT slots, none of them the
runtime's, on the call's stack or in a block; no byte of a block is on the call's stack. The drop's
pushes and `free` then change none of the headers it still reads. -/
def OutPlace [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (bl : List Region) : Prop :=
  Mapped m.dmem (reg m .rdi) outBytes ∧ NoWrap (reg m .rdi) outBytes ∧
    GotApart (reg m .rdi) outBytes ∧
    (∀ p, InRange (reg m .rdi) outBytes p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions bl p) ∧
    ∀ p, InRegions bl p → ¬ scratchRet m S p

/-- **The contract of `drop_glue::<(Run, Segment, Vec<Lanes>)>`** (an `Out`, `segments.rs:278`):
from an out at RDI holding `g` and owning the live blocks `bl` (`OutAt`, `Heap`), off the call's
stack, the runtime's memory and each other (`OutPlace`), the runtime takes the blocks back, memory changing only in its memory, the stack and the blocks, the hole left
alone (`HoleKept`: its only calls are `free`'s, whose post states it, and its own writes are to
data memory). -/
def OutDropSpec [Host] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (g : SegOut) bl, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! ExecuteRunVec2.entryLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (∃ x, OutAt m.dmem (reg m .rdi) x g) ∧
      K.Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64) g.1 g.2.1 g.2.2 bl ∧
      BlocksLive σ m.dmem bl ∧ Disjoint bl ∧ OutPlace σ m S bl)
    (fun m m' ↦ ∃ σ', RtPostRel rt S σ σ' (InRegions bl) (InRegions bl) m m' ∧ LiveSwap σ σ' bl [] ∧ m'.df = false ∧
      HoleKept m m')

/-! ## The worker -/

/-- The worker's frame: six pushes, 2040 bytes of locals, the return slot of its calls. -/
def workerFrame : Nat := 2096

/-- **The worker's environment** (the closures' captures, `segments.rs:299`): RDI holds `env`,
whose word is the `map_collect` closure `mc`: its first word the outputs' pointer's address `op`
(which holds `base`), its second the dispatch closure `dc`, whose words are the bounds' slice
(`bp`, `bs.length`), the prediction `pr`, the page pointers' `Vec` `pv`, `par_lo` (`plo`), the
g-power table `ga`, the run's streams' `Vec` `sv`, its bytecode counts' `Vec` `cv`, and the
plan `pl`. -/
structure WorkerEnv where
  env : BitVec 64
  mc : BitVec 64
  op : BitVec 64
  base : BitVec 64
  dc : BitVec 64
  bp : BitVec 64
  pr : BitVec 64
  pv : BitVec 64
  plo : BitVec 64
  ga : BitVec 64
  sv : BitVec 64
  cv : BitVec 64
  pl : BitVec 64

/-- **The environment's words**. -/
structure WorkerEnvAt (d : DataMem) (E : WorkerEnv) (len : Nat) : Prop where
  env : WordAt d E.env 8 E.mc.toNat
  op : WordAt d E.mc 8 E.op.toNat
  base : WordAt d E.op 8 E.base.toNat
  dc : WordAt d (E.mc + 8#64) 8 E.dc.toNat
  bp : WordAt d E.dc 8 E.bp.toNat
  len : WordAt d (E.dc + 8#64) 8 len
  pr : WordAt d (E.dc + 16#64) 8 E.pr.toNat
  pv : WordAt d (E.dc + 24#64) 8 E.pv.toNat
  plo : WordAt d (E.dc + 32#64) 8 E.plo.toNat
  ga : WordAt d (E.dc + 40#64) 8 E.ga.toNat
  sv : WordAt d (E.dc + 48#64) 8 E.sv.toNat
  cv : WordAt d (E.dc + 56#64) 8 E.cv.toNat
  pl : WordAt d (E.dc + 64#64) 8 E.pl.toNat

/-- **`par_lo` at `a` is `v`** (`Option<u32>`, `segments.rs:296`, read as `unwrap_or(u32::MAX)`):
`Some` (tag `1`) of `v`, or another tag and `v = u32::MAX`. -/
def ParLoAt (d : DataMem) (a : BitVec 64) (v : Nat) : Prop :=
  (WordAt d a 4 1 ∧ WordAt d (a + 4#64) 4 v) ∨ (∃ t, WordAt d a 4 t ∧ t ≠ 1 ∧ v = 2 ^ 32 - 1)

/-- Output slots `lo..hi`'s bytes. -/
def Slots (base : BitVec 64) (lo hi : Nat) (p : BitVec 64) : Prop :=
  ∃ c, lo ≤ c ∧ c < hi ∧ InRange (slot base c) outBytes p

/-- Segment `c`'s values at its start. -/
abbrev seg0 {T : Type} (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) :
    Segment :=
  (segInit s p bs c).2.2.1

/-- The bytes the worker writes outside its frame and the runtime's memory: the slots `lo..hi`
and the own cells of their segments. -/
def WorkerW {T : Type} (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (base : BitVec 64)
    (lo hi : Nat) (pg : Nat → BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  Slots base lo hi q ∨ ∃ c, lo ≤ c ∧ c < hi ∧ OwnCells (seg0 s p bs c) pg n q

/-- **The `.rodata` constants the worker's callees read**: `Prediction::args`' (`argsConsts`, the
static empty group first) and `Prediction::own`'s `.LCPI496_0`, with their bytes. -/
def workerConsts : List (Label × List UInt8) :=
  Args.argsConsts ++ [(ownLowLabel, [0, 0, 1, 0])]

/-- The regions the worker reads outside its frame: the environment's words, the bounds, the
prediction and its `Vec`s, the page pointers, `par_lo`, the streams and the counts' `Vec`s,
`emptyTable` and the constants (`workerConsts`). -/
def workerReads [Kraken.Labels] {T : Type} (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (E : WorkerEnv)
    (hc hd ha hp hs : VecHdr) (n : Nat) : List Region :=
  [(E.env, 8), (E.mc, 16), (E.op, 8), (E.dc, 72), (E.bp, 8 * bs.length),
    (E.pr, predBytes), (hc.ptr, 8 * p.at2.cursors.length), (hd.ptr, 8 * p.dcur.length),
    (ha.ptr, 48 * p.args.length), (E.pv, 24), (hp.ptr, 8 * n), (E.plo, 8), (E.sv, 24),
    (hs.ptr, 40 * s.2.1.streams.size), (E.cv, 24), (addrOf emptyTableLabel, 32)] ++
    workerConsts.map fun q ↦ (addrOf q.1, q.2.length)

/-- The bytes the worker reads outside its frame and the heap blocks it allocates: `workerReads`,
the shared reads, and every cell a segment reads but does not own. -/
def WorkerR [Kraken.Labels] {T : Type} (K : WalkKit T) (s : WalkState T) (p : Prediction Arg) (bs : List Nat)
    (E : WorkerEnv) (hc hd ha hp hs : VecHdr) (lo hi : Nat) (pg : Nat → BitVec 64) (n : Nat)
    (q : BitVec 64) : Prop :=
  InRegions (workerReads s p bs E hc hd ha hp hs n) q ∨ K.reads q ∨
  ∃ c, lo ≤ c ∧ c < hi ∧ ∃ k < pageCells * n, segReads (seg0 s p bs c) k = true ∧
    segOwn (seg0 s p bs c) k = false ∧ InRange (cellAddr pg k) cellBytes q

/-- What the worker writes (`WorkerW`) and the page pointers' and the pages' bytes, which its
segments' walks read. -/
def WorkerT {T : Type} (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (base : BitVec 64)
    (lo hi : Nat) (pg : Nat → BitVec 64) (n : Nat) (pgt : BitVec 64) (q : BitVec 64) : Prop :=
  WorkerW s p bs base lo hi pg n q ∨ InRange pgt (8 * n) q ∨
    ∃ i < n, InRange (pg i) (cellBytes * pageCells) q

/-- **The worker's precondition**, the runtime at `σ` with `S` bytes below its frame for the
callees, for the segments `lo..hi` (RSI, RDX) of the dispatch of the loop predicted by `p` with
bounds `bs` from the run `s` (at the first segment's start), on the plan `plan`:

- the runtime's precondition, the direction flag clear, RSP `8` modulo `16`;
- `hi < bs.length` (each segment's bounds are in the slice), the bounds increasing;
- the environment (`WorkerEnvAt`), the bounds, the prediction (`PredAt`, `ArgsAt`, its offsets
  distinct and below the stride, the predicted frames and heaps below `2 ^ 32`), the `n` page
  pointers `pg` (memory's pages, `s.1.pages = n`, holding every cell a segment owns), `par_lo`
  (`parLo p bs`), the run's streams
  (`StreamAt`, `es`; their first 16 bytes, their names `StreamNameIn`, the worker copies), its
  `pcs` bytecode counts' `Vec`,
  the shared reads (`Shared`);
- every cell segment `c` reads holds `s`'s memory's;
- what it reads (`WorkerR`) data memory, none of it the runtime's or on the stack, its regions
  (`workerReads`) not wrapping and apart from `TABLE`; `emptyTable` holding the static empty
  group's address and zeros, the constants their bytes (`workerConsts`), `Prediction::args`' 16-aligned, the static empty
  group apart from the seeds' rehash's pool;
- what it writes (`WorkerW`) data memory, not wrapping, apart from what it reads (`WorkerR`),
  the stack, the runtime's memory and its GOT slots; a segment's
  own cells apart from the slots and from the other segments' own cells; the call's slots
  (`lo..hi`) ending below `2 ^ 64` (the outputs' block is live: `LiveMapped`). -/
structure WorkerPre [Kraken.Labels] {T : Type} (K : WalkKit T) (rt : Runtime) (S : Nat)
    (σ : RtState) (plan : Plan) (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (E : WorkerEnv)
    (hc hd ha hp hs hcv : VecHdr) (es : Nat → BitVec 64 × Nat) (pcs : Nat)
    (pg : Nat → BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rt : RtPre rt (S + workerFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  envReg : reg m .rdi = E.env
  hi : (reg m .rdx).toNat < bs.length
  incr : ∀ i j, i < j → j < bs.length → bs.getD i 0 < bs.getD j 0
  two : ∀ i < bs.length, 2 ≤ bs.getD i 0
  env : WorkerEnvAt m.dmem E bs.length
  bounds : ∀ i (hi : i < bs.length), WordAt m.dmem (E.bp + BitVec.ofNat 64 (8 * i)) 8 bs[i]
  pred : PredAt m.dmem E.pr hc hd p
  args : ArgsAt m.dmem (E.pr + 56#64) ha p.args
  nodup : (p.args.map (·.1)).Nodup
  offs : ∀ a ∈ p.args, a.1 < p.stride
  fits : ∀ i < bs.length, (p.start (bs.getD i 0)).fp + p.stride < 2 ^ 32 ∧
    (p.start (bs.getD i 0)).nextFree < 2 ^ 32
  pages : VecHdrAt m.dmem E.pv hp n
  pageCount : s.1.pages = n
  owned : ∀ c, (reg m .rsi).toNat ≤ c → c < (reg m .rdx).toNat → ∀ k,
    p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → k < pageCells * n
  page : ∀ i < n, WordAt m.dmem (hp.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  /-- The pages do not wrap and are pairwise apart (`SegHeld`'s `pages_apart`): the `retain` loops
  write one cell without touching another. -/
  pageNoWrap : ∀ i < n, NoWrap (pg i) (cellBytes * pageCells)
  pagesApart : ∀ i < n, ∀ j < n, i ≠ j →
    Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells)
  parLo : ParLoAt m.dmem E.plo (parLo p bs)
  streams : VecHdrAt m.dmem E.sv hs s.2.1.streams.size
  stream : ∀ i (hi : i < s.2.1.streams.size),
    StreamAt m.dmem (hs.ptr + BitVec.ofNat 64 (40 * i)) (es i) s.2.1.streams[i] ∧
      K.Entries m.dmem (es i) s.2.1.streams[i]
  /-- Each stream's name (`StreamNameIn`) on the shared reads, for `SegWalkPre.names`: the worker
  copies the 16 bytes (`Worker.Copied`). Producer: the launch, from `Launch.names`
  (`Launch.launch_names`). -/
  names : ∀ i < s.2.1.streams.size,
    SegWalk.StreamNameIn K.reads m.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))
  counts : VecHdrAt m.dmem E.cv hcv pcs
  /-- The counts' bytes below `2 ^ 63` (`RawVec`'s `isize::MAX` bound of a live `Vec<u32>`): the
  worker's `calloc(4 n_c, 1)` computes its size modulo `2 ^ 64` and does not check it. -/
  countsLow : 4 * pcs < 2 ^ 63
  /-- The bytecode counts one per op at least, for `SegWalkPre.countsLen`. -/
  countsLen : plan.prog.size ≤ pcs
  /-- The run has the plan's streams, as `SegRunPre.streamsLen`. -/
  streamsLen : plan.streams.size ≤ s.2.1.streams.size
  /-- The plan's hints well formed, none a print hint, for `SegWalkPre.planWF`. -/
  planWF : PlanWF plan
  /-- The shared reads none of a GOT slot or of `TABLE`'s memory in either state, for
  `SegWalkPre.readsOk`. -/
  readsOk : ∀ q, K.reads q → (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → ¬ Hints.TableMem tb q
  /-- The g-power table's blocks live, for `SegWalkPre.gLive`. -/
  gLive : BlocksLive σ m.dmem (K.gBlocks m.dmem E.ga s.1.g)
  /-- At least one page, the page pointers apart from the pages, and each byte of the pointers
  and the pages data memory, none of the runtime's, of the stack, of the shared reads or of a GOT
  slot, for `SegWalkPre.pages`. -/
  pagesOk : 0 < n ∧ (∀ i < n, Apart hp.ptr (8 * n) (pg i) (cellBytes * pageCells)) ∧
    ∀ q, (InRange hp.ptr (8 * n) q ∨ ∃ i < n, InRange (pg i) (cellBytes * pageCells) q) →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m (S + workerFrame) q ∧ ¬ K.reads q ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i
  shared : K.Shared m.dmem E.pl E.ga plan s.1.g
  cells : ∀ c, (reg m .rsi).toNat ≤ c → c < (reg m .rdx).toNat → ∀ k < pageCells * n,
    segReads (seg0 s p bs c) k = true → CellAt m.dmem (cellAddr pg k) (s.1.cells k)
  rOk : ∀ q, WorkerR K s p bs E hc hd ha hp hs (reg m .rsi).toNat (reg m .rdx).toNat pg n q →
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m (S + workerFrame) q
  rNoWrap : ∀ r ∈ workerReads s p bs E hc hd ha hp hs n, NoWrap r.1 r.2
  /-- No byte of its regions (`workerReads`) is `TABLE`'s or the table's built in it (`TableMem`):
  the walk may write `TABLE`, and the worker reads these again after it. -/
  readsTable : ∀ tb, Hints.DlogTableAt σ m.dmem tb →
    ∀ q, InRegions (workerReads s p bs E hc hd ha hp hs n) q → ¬ Hints.TableMem tb q
  empty : WordAt m.dmem (addrOf emptyTableLabel) 8 (addrOf emptyGroupLabel).toNat ∧
    WordAt m.dmem (addrOf emptyTableLabel + 8#64) 8 0 ∧
    WordAt m.dmem (addrOf emptyTableLabel + 16#64) 8 0 ∧
    WordAt m.dmem (addrOf emptyTableLabel + 24#64) 8 0
  consts : ∀ q ∈ workerConsts, BytesAt m.dmem (addrOf q.1) q.2
  aligned : ∀ q ∈ Args.argsConsts, (addrOf q.1).toNat % 16 = 0
  groupPool : Apart (addrOf emptyGroupLabel) 16 (addrOf Args.seedsPoolLabel) 16
  wMapped : ∀ q, WorkerW s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n q →
    (m.dmem.get? q).isSome
  ownApart : ∀ c, (reg m .rsi).toNat ≤ c → c < (reg m .rdx).toNat → ∀ k < pageCells * n,
    segOwn (seg0 s p bs c) k = true → ∀ q, InRange (cellAddr pg k) cellBytes q →
    ¬ Slots E.base (reg m .rsi).toNat (reg m .rdx).toNat q ∧
    ∀ c', (reg m .rsi).toNat ≤ c' → c' < (reg m .rdx).toNat → c' ≠ c →
      ¬ OwnCells (seg0 s p bs c') pg n q
  wOk : ∀ q, WorkerW s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n q →
    ¬ WorkerR K s p bs E hc hd ha hp hs (reg m .rsi).toNat (reg m .rdx).toNat pg n q ∧
    ¬ σ.own q ∧ ¬ scratchRet m (S + workerFrame) q
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬ WorkerW s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n (gotAddr l + BitVec.ofNat 64 i)
  slotsLow : E.base.toNat + outBytes * (reg m .rdx).toNat < 2 ^ 64
  /-- `bounded_dlog`'s `TABLE` in a state `tb` (`DlogTableAt`): off the stack, the built table's
  blocks not empty, apart from the static empty group; its bytes and blocks none of what the
  worker writes, the page pointers or the pages (`WorkerT`). -/
  table : ∃ tb, Hints.DlogTableAt σ m.dmem tb ∧ Hints.TableOffStack m (S + workerFrame) ∧
    Hints.TableBlocksOffStack tb m (S + workerFrame) ∧
    (∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    Hints.OffTable tb [(addrOf emptyGroupLabel, 16)] ∧
    ∀ q, Hints.TableMem tb q →
      ¬ WorkerT s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n hp.ptr q
  /-- `cpu::hints`' constants (`HintsConsts`) and `TABLE`'s closure's vtable (`VtableAt`), read-only
  data off the stack. -/
  hints : Hints.HintsConsts σ m (S + workerFrame) ∧ Hints.VtableAt m.dmem ∧
    Hints.VtableOffStack σ m (S + workerFrame)
  /-- The pools `over` and `link` read and the cache insert's: their bytes, the lookups 16-aligned,
  read-only data off the stack; the static empty group read-only data off the stack, not a GOT
  slot. -/
  pools : (∀ l ∈ [SegWalk.overPoolLabel, SegWalk.linkPoolLabel],
      BytesAt m.dmem (addrOf l) SegWalk.poolBytes ∧ (addrOf l).toNat % 16 = 0) ∧
    BytesAt m.dmem (addrOf SegWalk.unwrittenLabel) (List.replicate 32 0) ∧
    HashTable.PoolsAt m.dmem SegWalk.cachePools ∧
    Disjoint (HashTable.poolRegions SegWalk.cachePools) ∧
    (∀ r ∈ SegWalk.poolRegions ++ HashTable.poolRegions SegWalk.cachePools,
      Hints.ConstArea σ m (S + workerFrame) r.1 r.2) ∧
    Hints.ConstArea σ m (S + workerFrame) (addrOf emptyGroupLabel) 16 ∧
    GotApart (addrOf emptyGroupLabel) 16
  /-- The read-only data the walks' callees read lies off `TABLE` and the table built in it
  (`ConstsOffTable`, `walkRo`), for `TABLE` in either state. -/
  roOff : Hints.ConstsOffTable ∧ ∀ tb, Hints.DlogTableAt σ m.dmem tb →
    Hints.OffTable tb SegWalk.walkRo
  /-- `walk::<Segment>`'s own constants (`segConsts`): their bytes, 16-aligned, read-only data off
  the stack. -/
  segConsts : HashTable.PoolsAt m.dmem SegWalk.segConsts ∧
    ∀ r ∈ HashTable.poolRegions SegWalk.segConsts, Hints.ConstArea σ m (S + workerFrame) r.1 r.2
  /-- The kit's read-only data (`WalkKit.ro`, which its laws keep) is among `walkConsts`. -/
  kitRo : ∀ q, InRegions K.ro q → InRegions walkConsts q
  /-- hashbrown's static empty group, which the fresh segment's empty tables point to, is among
  the kit's read-only data (`heap_init`). -/
  kitGroup : ∀ q, InRange (addrOf emptyGroupLabel) 16 q → InRegions K.ro q
  /-- The strings `ExecError::new` reads (`ErrConstsAt`), off `TABLE` in either state; `roApart`
  keeps them off what the worker writes and the shared reads (`walkConsts`). -/
  errConsts : ErrConstsAt σ m (S + workerFrame) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb errConstRegions
  /-- `KECCAK`'s tables (`WalkMem.KeccakConsts`), read-only data off the stack, none the
  runtime's, off `TABLE` in either state; `roApart` keeps them off what the worker writes and
  the shared reads (`walkConsts`). -/
  keccakConsts : WalkMem.KeccakConsts m.dmem ∧
    (∀ r ∈ keccakRoRegions, Hints.ConstArea σ m (S + workerFrame) r.1 r.2) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb keccakRoRegions
  /-- The read-only data (`walkConsts`, `segConsts`) is none of what the worker writes, the page
  pointers, the pages (`WorkerT`) or the shared reads. -/
  roApart : ∀ r ∈ walkConsts ++ HashTable.poolRegions SegWalk.segConsts, ∀ q, InRange r.1 r.2 q →
    ¬ WorkerT s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n hp.ptr q ∧ ¬ K.reads q
  /-- `walk::<Segment>`'s jump tables (`SegJtAt`): read-only data off the stack, none of what the
  worker writes, the page pointers, the pages (`WorkerT`) or the shared reads, off `TABLE` in
  either state. -/
  jt : SegJtAt m.dmem ∧ ∀ r ∈ segJtRegions, Hints.ConstArea σ m (S + workerFrame) r.1 r.2 ∧
    GotApart r.1 r.2 ∧
    (∀ q, InRange r.1 r.2 q →
      ¬ WorkerT s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n hp.ptr q ∧ ¬ K.reads q) ∧
    ∀ tb, Hints.DlogTableAt σ m.dmem tb → Hints.OffTable tb [r]
  /-- The program's address `prog`, the plan's word at `72`, and the program's sites (`SitesAt`,
  which the walks' `ExecError::new` reads): the word's and the sites' bytes (`sitesFoot`) none of
  the runtime's, of what the worker writes, the page pointers or the pages (`WorkerT`), of the
  g-power table or its blocks (`gBlocks`, for `SegWalkPre.sites`), of `TABLE`'s memory in
  either state, or of the stack. -/
  sites : ∃ prog : Nat, WordAt m.dmem (E.pl + 72#64) 8 prog ∧
    SegWalk.SitesAt m.dmem (BitVec.ofNat 64 prog) ∧
    ∀ q, (InRange (E.pl + 72#64) 8 q ∨ SegWalk.sitesFoot m.dmem (BitVec.ofNat 64 prog) q) →
      ¬ σ.own q ∧ ¬ WorkerT s p bs E.base (reg m .rsi).toNat (reg m .rdx).toNat pg n hp.ptr q ∧
      ¬ InRegions ((E.ga, Hints.gpowBytes) :: K.gBlocks m.dmem E.ga s.1.g) q ∧
      (∀ tb, Hints.DlogTableAt σ m.dmem tb → ¬ Hints.TableMem tb q) ∧
      ¬ scratchRet m (S + workerFrame) q

/-- **Two cells of non-wrapping, pairwise apart pages are apart.** -/
theorem cellsApart_of_pages {pg : Nat → BitVec 64} {n : Nat}
    (hnw : ∀ i < n, NoWrap (pg i) (cellBytes * pageCells))
    (hap : ∀ i < n, ∀ j < n, i ≠ j →
      Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells))
    {k k' : Nat} (hk : k < pageCells * n) (hk' : k' < pageCells * n) (hne : k ≠ k') :
    Apart (cellAddr pg k) cellBytes (cellAddr pg k') cellBytes := by
  have addr : ∀ x, x < pageCells * n → (cellAddr pg x).toNat =
      (pg (x / pageCells)).toNat + cellBytes * (x % pageCells) ∧
      (pg (x / pageCells)).toNat + cellBytes * pageCells ≤ 2 ^ 64 ∧ x / pageCells < n := by
    intro x hx
    have hj : x / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hx
    have h1 := hnw _ hj
    unfold NoWrap at h1
    have hm := Nat.mod_lt x (show 0 < pageCells by decide)
    have : cellBytes * (x % pageCells) < cellBytes * pageCells := by unfold cellBytes; omega
    refine ⟨?_, h1, hj⟩
    unfold cellAddr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show cellBytes * (x % pageCells) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨e1, n1, j1⟩ := addr k hk
  obtain ⟨e2, n2, j2⟩ := addr k' hk'
  have m1 := Nat.mod_lt k (show 0 < pageCells by decide)
  have m2 := Nat.mod_lt k' (show 0 < pageCells by decide)
  have d1 := Nat.div_add_mod k pageCells
  have d2 := Nat.div_add_mod k' pageCells
  unfold Apart
  rw [e1, e2]
  by_cases hp : k / pageCells = k' / pageCells
  · rw [hp]
    have : k % pageCells ≠ k' % pageCells := fun e ↦ hne (by rw [← d1, ← d2, hp, e])
    unfold cellBytes; omega
  · have := hap _ j1 _ j2 hp
    unfold Apart at this
    unfold cellBytes at *; omega

/-- **Segment `c` ran** (`SegDone`), its walk ending in `r`; its output, if `Some`, owns the
blocks `bl` (`Heap`) and its first word (the run's streams' capacity) is below `2^63`; if `None`,
`bl` is empty; `bl`'s blocks are not empty (these three are what the outputs' drop asks of an
output, `OutsDropPre`'s `cap`, `noneBl`, `pos`). Each cell the segment owns holds some cell,
whatever the walk's end: a segment that gave up leaves the cells it wrote in the pages, so the pages
hold a memory after the round either way. An output that is `Some` holds the walk's rows
(`OutRowsRan`). -/
def SegRan {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T) (plan : Plan)
    (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64)
    (pg : Nat → BitVec 64) (bl : List Region) (d : DataMem) : Prop :=
  ∃ r, Walk (segMachine plan).interp (p.stop (bs.getD (c + 1) 0)) ((segMachine plan).init s p bs c)
      r ∧
    SlotAt d (slot base c) ((segOut (segMachine plan) r).map (·.2)) ∧
    (∀ x g, segOut (segMachine plan) r = some (x, g) →
      ∀ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → CellAt d (cellAddr pg k) (x.1.cells k)) ∧
    (∀ g, (segOut (segMachine plan) r).map (·.2) = some g →
      K.Heap d (slot base c) (slot base c + 288#64) (slot base c + 560#64) g.1 g.2.1 g.2.2 bl ∧
        ∃ v, WordAt d (slot base c) 8 v ∧ v < 2 ^ 63) ∧
    ((segOut (segMachine plan) r).map (·.2) = none → bl = []) ∧ (∀ b ∈ bl, 0 < b.2) ∧
    (∀ k, p.Owns (bs.getD c 0) (bs.getD (c + 1) 0) k → ∃ y, CellAt d (cellAddr pg k) y) ∧
    ∀ g, (segOut (segMachine plan) r).map (·.2) = some g → OutRowsRan plan s p bs c (slot base c) bl d

/-- **Output `c` has `k` bytecode counts**, unless it is `None` (first word `-1`): its counts' `Vec`'s
length, at `40`. -/
def OutLen (base : BitVec 64) (c k : Nat) (d : DataMem) : Prop :=
  ¬ WordAt d (slot base c) 8 (2 ^ 64 - 1) → WordAt d (slot base c + 40#64) 8 k

/-- **Segment `c` ran** (`SegRan`), its output with the run's `k` bytecode counts (`OutLen`). -/
def SegRanL {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T) (plan : Plan)
    (s : WalkState T) (p : Prediction Arg) (bs : List Nat) (c : Nat) (base : BitVec 64)
    (pg : Nat → BitVec 64) (bl : List Region) (k : Nat) (d : DataMem) : Prop :=
  SegRan K plan s p bs c base pg bl d ∧ OutLen base c k d

theorem SegRan.done {T : Type} [GPowTable T] [SharedGPowTable T] {K : WalkKit T} {plan : Plan}
    {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat} {base : BitVec 64}
    {pg : Nat → BitVec 64} {bl : List Region} {d : DataMem}
    (h : SegRan K plan s p bs c base pg bl d) : SegDone plan s p bs c base pg d :=
  let ⟨r, h1, h2, h3, _, _, _⟩ := h
  ⟨r, h1, h2, h3⟩

/-- **The worker's postcondition**: `bounded_dlog`'s `TABLE` goes from its state `tb` at the entry
to `tb'` (`DlogTableAt`, `TableStep`: kept if built, perhaps built); the runtime goes to `σ'`,
memory changing only in what it writes (`WorkerW`) and `TABLE`'s memory (`TableMem tb'`), the
runtime owning no byte it did not own but unmapped ones (the worker frees only blocks it took);
each segment `c` of `lo..hi` ran (`SegRan`: `SegDone`, and output `c`, if `Some`, owns the new live
blocks `bl c`), its output with as many bytecode counts as the run (`OutLen`); the other live blocks
stay, and the blocks of the table built (`tableNew tb tb'`) are live too; the direction flag stays
clear; each block live at the end that was not live at the entry was handed out by the runtime from the
entry (`Handed`, nothing given: `Fr.RtNow.handed`). The hole is
left alone (`HoleKept m m'`: `Fr.RtNow.hole` at the return). The outputs' blocks are pairwise apart,
within an output and between two (the merge drops them output by output). -/
def WorkerPost [Kraken.Labels] {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T)
    (rt : Runtime) (S : Nat) (σ : RtState) (plan : Plan) (s : WalkState T) (p : Prediction Arg)
    (bs : List Nat) (E : WorkerEnv) (pg : Nat → BitVec 64) (n : Nat) (m m' : MachineData) :
    Prop :=
  let lo := (reg m .rsi).toNat
  let hi := (reg m .rdx).toNat
  ∃ (σ' : RtState) (bl : Nat → List Region) (tb tb' : Option Hints.GPowHdr),
    Hints.DlogTableAt σ m.dmem tb ∧ Hints.DlogTableAt σ' m'.dmem tb' ∧ Hints.TableStep tb tb' ∧
    RtPost rt (S + workerFrame) σ σ'
      (fun q ↦ WorkerW s p bs E.base lo hi pg n q ∨ Hints.TableMem tb' q) m m' ∧
    m'.df = false ∧
    (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) ∧
    (∀ c, lo ≤ c → c < hi → SegRan K plan s p bs c E.base pg (bl c) m'.dmem ∧
      ∀ k, WordAt m.dmem (E.cv + 16#64) 8 k → OutLen E.base c k m'.dmem) ∧
    (∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ (∃ c, lo ≤ c ∧ c < hi ∧ b ∈ bl c) ∨
      b ∈ Hints.tableNew tb tb') ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → Handed (S + workerFrame) σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
    (∀ b ∈ Hints.tableNew tb tb', b ∉ σ.live) ∧ HoleKept m m' ∧
    (∀ c, lo ≤ c → c < hi → ∀ b ∈ bl c, b ∉ σ.live ∧ b ∉ Hints.tableNew tb tb') ∧
    Disjoint ((List.range' lo (hi - lo)).flatMap bl)

/-- **Room for every segment's walk**, at the worker's entry `m`: each segment `c` of `lo..hi`
starts (`segMachine`'s `init`) with room for its count bumps (`CountsRoom`), as `walk::<Segment>`
needs (`SegWalkPre.countsRoom`). `WorkerPre` does not give it: a segment's run restarts its steps at
`0` while its cells carry the run's counts. The caller gives it from a bound on the run's counts and
the prediction's (`workerRoom_of_le`). -/
def WorkerRoom {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (s : WalkState T)
    (p : Prediction Arg) (bs : List Nat) (m : MachineData) : Prop :=
  ∀ c, (reg m .rsi).toNat ≤ c → c < (reg m .rdx).toNat →
    CountsRoom ((segMachine plan).init s p bs c)

/-- **Room for every segment's walk from the run's counts**: memory's counts and the predicted
arguments' (cells of memory, `predictArgs_count_le`) at most `cellBumps` times the step limit, as a
serial run's are (`walk_cnt_le` from a count-free start). -/
theorem workerRoom_of_le {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan}
    {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {m : MachineData}
    (hm : CountsAtMost (cellBumps * maxSteps) s.1)
    (hp : ∀ a ∈ p.args, a.2.1.count ≤ cellBumps * maxSteps) : WorkerRoom plan s p bs m :=
  fun _ _ _ ↦ CountsRoom.of_le (segInit_view_count_le hm hp)

#guard_axioms ProverX64V3Clmul.Execute.SegRun.workerRoom_of_le

/-- **The contract of the segment worker**, at its entry: `WorkerPre` and room for the segments'
walks (`WorkerRoom`). -/
def WorkerSpec [Host] {T : Type} [GPowTable T] [SharedGPowTable T] (K : WalkKit T)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan (s : WalkState T) p bs E hc hd ha hp hs hcv es pcs pg n,
    SpecOrStop (Kraken.label! ExecuteRunClosure0.entryLabel)
      (fun m ↦ WorkerPre K rt S σ plan s p bs E hc hd ha hp hs hcv es pcs pg n m ∧
        WorkerRoom plan s p bs m)
      (WorkerPost K rt S σ plan s p bs E pg n)

end

end ProverX64V3Clmul.Execute.SegRun
