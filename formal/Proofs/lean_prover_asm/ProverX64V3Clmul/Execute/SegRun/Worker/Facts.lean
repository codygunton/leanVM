module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Ends
public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverX64V3Clmul.Execute.SegRun.HashTableErase
public import ProverAsm.Model.HashTable.Rehash

/-!
# The segment worker (x86-64): what each cut carries

The worker as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. Every cut's heap part is `Call.H` (what the runtime may hand out, the page
pointers' `Vec`, the slots).

Inside segment `cc` (from its head to `outW`) every fact has `InSeg c g cc xb F d`: `lo ≤ cc < hi`,
the closures' ghosts (`Ghosts`), the direction flag clear, and `Mid`: the done segments as
`Between` has them, the runtime with the segment's own live blocks `xb` too, memory as at the entry
but in `Heapish`, the stack, and the writes of segments `lo` to `cc` (`SegW`), and segment `cc`'s
own cells holding `F`'s values.

The facts, by phase:

- the head (`Ph`, `Head.lean`);
- the cursors (`PredG`: `n`, the prediction's `u32` words; `LoopG`: the steps' and cursors'
  pointers; `WinG`: a loop's windows; `Filled`: a block holds iteration `k`'s first cursors):
  `Pa1`, `Pv1`, `Po1` for `start(a)`'s block, `Pa2`, `Pv2`, `Po2` for `start(b)`'s;
- `Prediction::args` (`Curs`: both blocks filled, or none; `SeedsAt`: the seeds' table):
  `PpA` before, `PpB` after;
- the `retain` loops (`Iter`: hashbrown's full-bucket iterator after `v` full buckets of the
  table `t0`; `BodyAt`: the table's control bytes and entries; `retainTo`; `retCells`): `Pg0` at
  the first group, `Prt`, its per-cut extras `RtCur`, `RtKey`, `RtCopy`, `RtErase`, `RtDel`,
  `RtMir`;
- `Prediction::own`: `PpO`;
- the streams, the counts, `walk::<Segment>`: `PmS`, `PcS`, `PcC`, `PpW`;
- the output: `Pout` at each cut of the output path, `PoutW` at `outW` (`Between` at `cc + 1`).

`μ`: `(hi - c) · 2 ^ 160` for the segments left, the phase `(60 - j) · 2 ^ 150` (one phase per
`retain` loop), and in a loop the entries left (`2 ^ 64 - i`) or, in a `retain` loop, the full
buckets left (`2 ^ 80` each), the step in the loop's cycle (`2 ^ 68` each) and the groups left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlLen bucketAt)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (SeedTableAt cellTableBlock)

@[expose] public section

variable {T : Type}

/-! ## The segment's values -/

namespace Call

/-- `n`, the cursors' count: `min(start(a).cursors.len(), steps.len())`. -/
abbrev nn (c : Call T) : Nat := min c.p.at2.cursors.length c.p.dcur.length

/-- A cursors' block's bytes. -/
abbrev blk (c : Call T) : Nat := 8 * c.nn

/-- Segment `cc`'s first iteration `a = bounds[cc]`. -/
abbrev ka (c : Call T) (cc : Nat) : Nat := c.bs.getD cc 0

/-- Segment `cc`'s stop `b = bounds[cc + 1]`. -/
abbrev kb (c : Call T) (cc : Nat) : Nat := c.bs.getD (cc + 1) 0

/-- The run's streams the worker copies: `run.streams.iter().zip(&start.cursors)`. -/
abbrev ns (c : Call T) : Nat := min c.s.2.1.streams.size c.nn

end Call

/-- Iteration `k`'s cursor `i`, as the code computes it: `cursors[i] + (k - 2) steps[i]`, modulo
`2 ^ 64`. -/
def curAt (c : Call T) (k i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (c.p.at2.cursors.getD i 0 + (k - 2) * c.p.dcur.getD i 0)

/-- **The block at `b` holds iteration `k`'s first `m` cursors.** -/
def Filled (c : Call T) (d : DataMem) (b : BitVec 64) (k m : Nat) : Prop :=
  ∀ i < m, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (curAt c k i).toNat

/-! ## Inside a segment -/

/-- **Inside segment `cc`**: segments `lo` to `cc - 1` done (`SegRan`, their outputs owning
`bl c'`); `TABLE` now (`TabNow`); the runtime at `σ'` with their blocks, the table's and the
segment's own blocks `xb` live; memory as at the entry but in `Heapish`, the stack below the entry's
RSP, the writes of segments `lo` to `cc` and `TABLE`'s memory at the entry;
segment `cc`'s own cells holding `F`; the segment's blocks off the done segments' footprint,
pairwise apart and not empty. -/
structure Mid [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T) (cc : Nat)
    (σ' : RtState) (bl : Nat → List Region) (xb : List Region) (F : Option (Nat → Cell))
    (d : MachineData) : Prop where
  rt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d
  kept : Kept c.m0.dmem d.dmem
  frame : SameOutside c.m0.dmem d.dmem fun q =>
    c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨
      (∃ c', c.lo ≤ c' ∧ c' ≤ cc ∧ SegW c c' q) ∨ c.TabW q
  done : ∀ c', c.lo ≤ c' → c' < cc → SegRanL c.K c.plan c.s c.p c.bs c' c.E.base c.pg (bl c') c.pcs d.dmem
  table : TabNow c σ' bl d
  tabApart : ∀ q, InRegions (segBlocks bl c.lo cc) q → ¬InRegions (bl tabIdx) q
  /-- The outputs' blocks pairwise apart, within an output and between two. -/
  segDisj : ProverAsm.Statement.TranscriptTier.Disjoint (segBlocks bl c.lo cc)
  cells : ∀ F', F = some F' → ∀ k < pageCells * c.n, segOwn (seg0 c.s c.p c.bs cc) k = true →
    CellAt d.dmem (cellAddr c.pg k) (F' k)
  xbFoot : ∀ b ∈ xb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)
  xbDisj : ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2

/-- **At a cut of segment `cc`**: `lo ≤ cc < hi`, the closures' ghosts, the direction flag clear,
`Mid` with the segment's blocks `xb` and its own cells `F`. -/
structure InSeg [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (c : Call T)
    (g : Nat → BitVec 64) (cc : Nat) (xb : List Region) (F : Option (Nat → Cell))
    (d : MachineData) :
    Prop where
  lo : c.lo ≤ cc
  hi : cc < c.hi
  gh : Ghosts c g cc
  df : d.df = false
  mid : ∃ σ' bl, Mid c cc σ' bl xb F d

/-- The cells before the `retain` loops: the run's. -/
abbrev F0 (c : Call T) : Nat → Cell := c.s.1.cells

/-- **The head's prediction ghosts**: `n` (below `2 ^ 60`), the prediction's `next_free`, `dnf`,
`fp` and `stride` (`segWords`). -/
structure PredG (c : Call T) (g : Nat → BitVec 64) : Prop where
  n : g 39 = BitVec.ofNat 64 c.nn
  nlt : c.nn < 2 ^ 60
  nf : g 108 = BitVec.ofNat 64 c.p.at2.nextFree
  dnf : g 109 = BitVec.ofNat 64 c.p.dnf
  fp : g 110 = BitVec.ofNat 64 c.p.at2.fp
  stride : g 111 = BitVec.ofNat 64 c.p.stride

/-- The cursors' loops' pointers: the steps' (ghost 47) and the cursors' (48). -/
structure LoopG (c : Call T) (g : Nat → BitVec 64) : Prop where
  steps : g 47 = c.hd.ptr
  curs : g 48 = c.hc.ptr

/-- `fp` and `stride` spilled again (`spillWords`). -/
structure SpillG (c : Call T) (g : Nat → BitVec 64) : Prop where
  fp : g 106 = BitVec.ofNat 64 c.p.at2.fp
  stride : g 107 = BitVec.ofNat 64 c.p.stride

/-- **A cursor loop's windows** at ghosts `w`, `w + 1`, `w + 2`: offset `o` of the steps, the
cursors and the block at `b`. -/
structure WinG (c : Call T) (g : Nat → BitVec 64) (w : Nat) (b : BitVec 64) (o : Nat) : Prop where
  steps : g w = c.hd.ptr + BitVec.ofNat 64 o
  curs : g (w + 1) = c.hc.ptr + BitVec.ofNat 64 o
  blk : g (w + 2) = b + BitVec.ofNat 64 o

/-! ## The cursors -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- After `malloc` of `start(a)`'s block: the block (ghost 40) handed out, or a null pointer. -/
def Pa1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc xb, InSeg c g cc xb (F0 c) d ∧ PredG c g ∧ LoopG c g ∧ 0 < c.nn ∧
    ((g 40 = 0 ∧ xb = []) ∨ (g 40 ≠ 0 ∧ xb = [(g 40, c.blk)]))

/-- `start(a)`'s vector loop at byte offset `x` (ghost 43): entries below `x / 8` filled. -/
def Pv1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc, InSeg c g cc [(g 41, c.blk)] (F0 c) d ∧ PredG c g ∧ LoopG c g ∧ 8 ≤ c.nn ∧ g 41 ≠ 0 ∧
    (g 43).toNat % 64 = 0 ∧ (g 43).toNat + 64 ≤ 64 * (c.nn / 8) ∧
    WinG c g 44 (g 41) (g 43).toNat ∧ Filled c d.dmem (g 41) (c.ka cc) ((g 43).toNat / 8)

/-- `start(a)`'s scalar loop at entry `i` (ghost 49). -/
def Po1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc, InSeg c g cc [(g 41, c.blk)] (F0 c) d ∧ PredG c g ∧ LoopG c g ∧ g 41 ≠ 0 ∧
    (g 49).toNat < c.nn ∧ WinG c g 50 (g 41) (8 * (g 49).toNat) ∧
    Filled c d.dmem (g 41) (c.ka cc) (g 49).toNat

/-- After `malloc` of `start(b)`'s block (ghost 42): `start(a)`'s filled. -/
def Pa2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc xb, InSeg c g cc xb (F0 c) d ∧ PredG c g ∧ LoopG c g ∧ SpillG c g ∧ 0 < c.nn ∧
    g 41 ≠ 0 ∧ Filled c d.dmem (g 41) (c.ka cc) c.nn ∧
    ((g 42 = 0 ∧ xb = [(g 41, c.blk)]) ∨
      (g 42 ≠ 0 ∧ xb = [(g 42, c.blk), (g 41, c.blk)] ∧ Apart (g 42) c.blk (g 41) c.blk))

/-- `start(b)`'s vector loop at entry `i` (ghost 53). -/
def Pv2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc, InSeg c g cc [(g 42, c.blk), (g 41, c.blk)] (F0 c) d ∧ PredG c g ∧ LoopG c g ∧
    SpillG c g ∧ 8 ≤ c.nn ∧ g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ Apart (g 42) c.blk (g 41) c.blk ∧
    Filled c d.dmem (g 41) (c.ka cc) c.nn ∧
    (g 53).toNat % 8 = 0 ∧ (g 53).toNat + 8 ≤ 8 * (c.nn / 8) ∧
    WinG c g 54 (g 42) (8 * (g 53).toNat)

/-- `start(b)`'s scalar loop at entry `i` (ghost 57). -/
def Po2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc, InSeg c g cc [(g 42, c.blk), (g 41, c.blk)] (F0 c) d ∧ PredG c g ∧ LoopG c g ∧
    SpillG c g ∧ g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ Apart (g 42) c.blk (g 41) c.blk ∧
    Filled c d.dmem (g 41) (c.ka cc) c.nn ∧
    (g 57).toNat < c.nn ∧ WinG c g 58 (g 42) (8 * (g 57).toNat)

/-- **The cursors' blocks `cb`**: none (`n = 0`, both the dangling `8`), or both live, `start(a)`'s
(ghost 41) holding its cursors and `start(b)`'s (42), whose cursors the segment does not read. -/
def Curs (c : Call T) (g : Nat → BitVec 64) (cc : Nat) (cb : List Region) (d : DataMem) : Prop :=
  (c.nn = 0 ∧ g 41 = 8#64 ∧ g 42 = 8#64 ∧ cb = []) ∨
    (0 < c.nn ∧ g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ cb = [(g 42, c.blk), (g 41, c.blk)] ∧
      Filled c d (g 41) (c.ka cc) c.nn)

/-- Before `Prediction::args(a)`. -/
def PpA (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb, InSeg c g cc cb (F0 c) d ∧ PredG c g ∧ SpillG c g ∧ Curs c g cc cb d.dmem

end

/-! ## The seeds -/

/-- The frame's seeds' table (body offset 184, frame 192). -/
abbrev Call.seedsA (c : Call T) : BitVec 64 := c.fr.base + 192#64

/-- **The seeds' table `t`'s block `sb`**: hashbrown's static empty table (its control bytes the
static empty group, no block), or its allocated block, of at least four buckets (hashbrown never
allocates fewer). -/
def SeedBlk [Kraken.Labels] (ctrl : BitVec 64) (t : RawTable Nat Cell) (sb : List Region) : Prop :=
  (t.mask = 0 ∧ t.items = 0 ∧ ctrl = addrOf Args.emptyGroupLabel ∧ sb = []) ∨
    (3 ≤ t.mask ∧ sb = [cellTableBlock ctrl t.mask])

/-- **The seeds' table's ghosts**: its mask (ghost 62), `growth_left` (63) and `items` (64) as
`Prediction::args` returned them (`argsRes`), its block `sb`. -/
structure SeedsG [Kraken.Labels] (g : Nat → BitVec 64) (t : RawTable Nat Cell) (sb : List Region) : Prop where
  mask : g 62 = BitVec.ofNat 64 t.mask
  growth : g 63 = BitVec.ofNat 64 t.growth
  items : g 64 = BitVec.ofNat 64 t.items
  blk : SeedBlk (g 61) t sb

/-- **The seeds' table at the frame holds `mp`**: `SeedTableAt` at frame 192, its control bytes ghost
61, its ghosts `SeedsG`. -/
structure SeedsAt [Kraken.Labels] (c : Call T) (g : Nat → BitVec 64) (t : RawTable Nat Cell)
    (mp : Nat → Option Cell) (sb : List Region) (d : DataMem) : Prop where
  at' : SeedTableAt d c.seedsA (g 61) t mp
  g : SeedsG g t sb

/-- Segment `cc`'s seeds as `Prediction::args(a)` returns them. -/
abbrev Call.args0 (c : Call T) (cc : Nat) : Nat → Option Cell := seedMap (predArgs c.p (c.ka cc))

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- After `Prediction::args(a)`: the seeds' table `t0` at the frame, its block `sb` live. -/
def PpB (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0, InSeg c g cc (sb ++ cb) (F0 c) d ∧ PredG c g ∧ SpillG c g ∧
    Curs c g cc cb d.dmem ∧ SeedsAt c g t0 (c.args0 cc) sb d.dmem

end

/-! ## The `retain` loops -/

/-- `retain`'s predicate: keep the seeds below `LOW`. -/
def keepSeed (k : Nat) (_ : Cell) : Bool := decide (k < ProverAsm.Model.Segments.low)

/-- `retain`'s step on full bucket `i`. -/
def retainStep (t : RawTable Nat Cell) (i : Nat) : RawTable Nat Cell :=
  if keepSeed (t.key i) (t.val i) then t else t.erase i

/-- **The table after `retain` visited the first `v` full buckets of `t0`.** -/
def retainTo (t0 : RawTable Nat Cell) (v : Nat) : RawTable Nat Cell :=
  (t0.fullList.take v).foldl retainStep t0

/-- **Segment `cc`'s own cells after `retain` visited `v` full buckets of `t0`**: a segment but the
first wrote each visited seed at or above `LOW` to its cell. -/
def retCells (c : Call T) (cc : Nat) (t0 : RawTable Nat Cell) (v : Nat) (k : Nat) : Cell :=
  if cc = 0 then c.s.1.cells k else
    match (t0.fullList.take v).find? (fun i ↦ t0.key i == k && decide (ProverAsm.Model.Segments.low ≤ k)) with
    | some i => t0.val i
    | none => c.s.1.cells k

/-- Group `G`'s full buckets, as hashbrown's `match_full` bitmask: bit `j` for bucket `16 G + j`. -/
def fullBits (t : RawTable Nat Cell) (G : Nat) : Nat :=
  ((List.range 16).map fun j ↦
    if 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j) then 2 ^ j else 0).sum

/-- **hashbrown's full-bucket iterator** over `t0` (control bytes at `ctrl`) after `v` full
buckets, a full bucket left to visit: in group `G`, below bit `j0` done; ghost 77 the group's bitmask from `j0` (its low 16
bits), 75 the next group's control bytes, 76 the group's buckets' end, 72 the full buckets left;
70 and 71 the table's `items` and `growth_left`. -/
structure Iter (t0 : RawTable Nat Cell) (ctrl : BitVec 64) (g : Nat → BitVec 64) (G j0 v : Nat) :
    Prop where
  j0le : j0 ≤ 16
  grp : 16 * G ≤ t0.mask
  more : v < t0.fullList.length
  vis : v = (t0.fullList.filter (· < 16 * G + j0)).length
  bits : (g 77).toNat % 2 ^ 16 = fullBits t0 G >>> j0 <<< j0
  next : g 75 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  base : g 76 = ctrl - BitVec.ofNat 64 (640 * G)
  left : (g 72).toNat = t0.items - v
  items : (g 70).toNat = (retainTo t0 v).items
  growth : (g 71).toNat = (retainTo t0 v).growth

/-- **The table's body in memory**: its control bytes as `cf` says, each full bucket of `t`
holding its entry (`RawTableAtBy` without the header, which the loops keep in registers). -/
structure BodyAt (d : DataMem) (ctrl : BitVec 64) (t : RawTable Nat Cell) (cf : Nat → UInt8) :
    Prop where
  align : ctrl.toNat % 16 = 0
  ctrlBytes : ∀ j < ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (cf j)
  elems : ∀ i ≤ t.mask, t.Full i → Args.seedEntryAt d (bucketAt ctrl 40 i) (t.key i) (t.val i)

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- **Before the first group's load**: as after `Prediction::args`, the table not empty; its body
in memory (`BodyAt`), its header the cut's words. -/
def Pg0 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0, InSeg c g cc (sb ++ cb) (F0 c) d ∧ PredG c g ∧ SpillG c g ∧
    Curs c g cc cb d.dmem ∧ SeedsG g t0 sb ∧ t0.Rep foldHash (c.args0 cc) ∧
    BodyAt d.dmem (g 61) t0 t0.ctrl ∧ t0.items ≠ 0

/-- **In a `retain` loop**, `v` full buckets of the table `t0` visited (`Iter` at group `G`, from
bit `j0`); the table `retainTo t0 v` in memory (control bytes `cf`, which an erase in progress
changes; its header `t0`'s, the loops keep the new one in registers), the own cells `F`. Loop A (`cc ≠ 0`) has the pages: their count
(ghost 73) and pointer (74). -/
structure Rt (c : Call T) (g : Nat → BitVec 64) (cc : Nat) (cb sb : List Region)
    (t0 : RawTable Nat Cell) (G j0 v : Nat) (cf : Nat → UInt8) (F : Nat → Cell)
    (d : MachineData) : Prop where
  seg : InSeg c g cc (sb ++ cb) F d
  pred : PredG c g
  spill : SpillG c g
  curs : Curs c g cc cb d.dmem
  seeds : SeedsG g t0 sb
  rep : t0.Rep foldHash (c.args0 cc)
  iter : Iter t0 (g 61) g G j0 v
  body : BodyAt d.dmem (g 61) (retainTo t0 v) cf
  pages : cc ≠ 0 → g 73 = BitVec.ofNat 64 c.n ∧ g 74 = c.hp.ptr

/-- At a loop's head or its next group (`headA`, `groupA`, `headB`, `groupB`). -/
def Prt (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v) d

/-- At a loop's next group (`groupA`, `groupB`): no full bucket left in the iterator's group (its
bitmask's low 16 bits, ghost 77, zero). -/
def PrG (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Prt c g d ∧ (g 77).toNat % 2 ^ 16 = 0

/-- **The bucket the iterator is at**: bit `j ≥ j0` of group `G` the first full one from `j0`,
bucket `i = 16 G + j`, the `v`-th full bucket; ghost 79 `-5 j`. -/
structure RtCur (t0 : RawTable Nat Cell) (g : Nat → BitVec 64) (G j0 v j : Nat) : Prop where
  ge : j0 ≤ j
  lt : j < 16
  bit : (fullBits t0 G).testBit j = true
  first : ∀ j' , j0 ≤ j' → j' < j → (fullBits t0 G).testBit j' = false
  nth : t0.fullList[v]? = some (16 * G + j)
  g79 : g 79 = 0#64 - BitVec.ofNat 64 (5 * j)

/-- At a bucket (`bucketA`, `bucketB`). -/
def PrB (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v) d ∧
    RtCur t0 g G j0 v j

/-- **Bucket `i`'s seed is at or above `LOW`**: its cell (ghost 81) in page `82`, below the pages'
count. -/
structure RtKey (c : Call T) (t0 : RawTable Nat Cell) (g : Nat → BitVec 64) (i : Nat) : Prop where
  key : g 81 = BitVec.ofNat 64 (t0.key i)
  ge : ProverAsm.Model.Segments.low ≤ t0.key i
  page : g 82 = BitVec.ofNat 64 (t0.key i / pageCells)
  pageLt : t0.key i / pageCells < c.n

/-- Before the page's pointer (`slotA`). -/
def PrS (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v) d ∧
    RtCur t0 g G j0 v j ∧ RtKey c t0 g (16 * G + j)

/-- **Before the seed's copy**: the bucket's end (ghost 84), the page's pointer (85) and the cell's
offset in it (86). -/
structure RtCopy (c : Call T) (t0 : RawTable Nat Cell) (g : Nat → BitVec 64) (ctrl : BitVec 64)
    (i : Nat) : Prop where
  bend : g 84 = ctrl - BitVec.ofNat 64 (40 * i)
  page : g 85 = c.pg (t0.key i / pageCells)
  off : g 86 = BitVec.ofNat 64 (cellBytes * (t0.key i % pageCells))

/-- Before the seed's copy (`copyA`). -/
def PrC (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl (retCells c cc t0 v) d ∧
    RtCur t0 g G j0 v j ∧ RtKey c t0 g (16 * G + j) ∧ RtCopy c t0 g (g 61) (16 * G + j)

/-- **Before `erase(i)`**: the index (ghost 88), `(i - 16) & mask` (89). -/
structure RtErase (t0 : RawTable Nat Cell) (g : Nat → BitVec 64) (i : Nat) : Prop where
  idx : g 88 = BitVec.ofNat 64 i
  before : g 89 = BitVec.ofNat 64 (RawTable.beforeOf t0.mask i)
  drop : keepSeed (t0.key i) (t0.val i) = false

/-- Before `erase`'s group loads (`eraseA`, `eraseB`): the seed written (`retCells` at `v + 1`). -/
def PrE (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl
      (retCells c cc t0 (v + 1)) d ∧
    RtCur t0 g G j0 v j ∧ RtErase t0 g (16 * G + j)

/-- **`erase`'s values**: the control byte it writes (ghost 92's low byte, which the stores
truncate to) and the `growth_left` after (93). -/
structure RtDel (t0 : RawTable Nat Cell) (g : Nat → BitVec 64) (v i : Nat) : Prop where
  byte : (g 92).setWidth 8 = ((retainTo t0 v).eraseCtrl i).toBitVec
  growth : (g 93).toNat = ((retainTo t0 v).erase i).growth

/-- Before bucket `i`'s control byte (`delA`, `delB`). -/
def PrD (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v (retainTo t0 v).ctrl
      (retCells c cc t0 (v + 1)) d ∧
    RtCur t0 g G j0 v j ∧ RtErase t0 g (16 * G + j) ∧ RtDel t0 g v (16 * G + j)

/-- Before its mirror (`mirA`, `mirB`): bucket `i`'s control byte written. -/
def PrM (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 G j0 v j, Rt c g cc cb sb t0 G j0 v
      (Function.update (retainTo t0 v).ctrl (16 * G + j) ((retainTo t0 v).eraseCtrl (16 * G + j)))
      (retCells c cc t0 (v + 1)) d ∧
    RtCur t0 g G j0 v j ∧ RtErase t0 g (16 * G + j) ∧ RtDel t0 g v (16 * G + j)

end

/-- **Loop A's cuts**: a segment but the first (ghost 26, `cc`, not `0`). -/
def LoopA (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P g d ∧ g 26 ≠ 0#64

/-- **Loop B's cuts**: the first segment (ghost 26, `cc`, `0`). -/
def LoopB (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P g d ∧ g 26 = 0#64

/-! ## `Prediction::own` -/

/-- Two `u32` as a word: `lo`, then `hi`. -/
def pack32 (lo hi : Nat) : BitVec 64 := BitVec.ofNat 64 (lo + 2 ^ 32 * hi)

/-- **The cells of segment `cc`'s memory at its start** (`segInit`'s): `retCells` after every full
bucket. -/
abbrev Call.F1 (c : Call T) (cc : Nat) (t0 : RawTable Nat Cell) : Nat → Cell :=
  retCells c cc t0 t0.fullList.length

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- Segment `cc`'s walk's start (`segInit`). -/
abbrev Call.x0 (c : Call T) (cc : Nat) : WalkState T × SegOut :=
  (ProverAsm.Model.Segments.segMachine c.plan).init c.s c.p c.bs cc

/-- **After `Prediction::own(a, b)`**: the seeds' table `retain`ed (its header's `growth_left` and
`items` ghosts 102, 103), the pages' pointer and count (100, 101), `own32`'s four `u32` (104,
105); the own cells holding the segment's start's. -/
def PpO (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0, InSeg c g cc (sb ++ cb) (c.x0 cc).1.1.cells d ∧ PredG c g ∧ SpillG c g ∧
    Curs c g cc cb d.dmem ∧ SeedsG g t0 sb ∧ t0.Rep foldHash (c.args0 cc) ∧
    SeedTableAt d.dmem c.seedsA (g 61) (t0.retain keepSeed)
      (fun k ↦ (c.args0 cc k).filter (keepSeed k)) ∧
    g 102 = BitVec.ofNat 64 (t0.retain keepSeed).growth ∧
    g 103 = BitVec.ofNat 64 (t0.retain keepSeed).items ∧
    g 100 = c.hp.ptr ∧ g 101 = BitVec.ofNat 64 c.n ∧
    g 104 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32])) ∧
    g 105 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]))
      ((own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]))

/-! ## The streams, the counts, `walk::<Segment>` -/

/-- **The segment's words** (`segInitWords`' ghosts): `next` (140, 141), `par_lo` (142). -/
structure SegG (c : Call T) (g : Nat → BitVec 64) (cc : Nat) : Prop where
  next0 : g 140 = BitVec.ofNat 64 (max (fp32 c.p (c.kb cc)) ProverAsm.Model.Segments.low)
  next1 : g 141 = BitVec.ofNat 64 ((fp32 c.p (c.kb cc) + c.p.stride) % 2 ^ 32)
  parLo : g 142 = BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo c.p c.bs)

/-- **The facts past `Prediction::own`**: `PpO`'s but the own cells, the segment's words, the
streams to copy (ghost 128, `n_s`). -/
structure Own1 (c : Call T) (g : Nat → BitVec 64) (cc : Nat) (cb sb : List Region)
    (t0 : RawTable Nat Cell) (d : MachineData) : Prop where
  pred : PredG c g
  spill : SpillG c g
  curs : Curs c g cc cb d.dmem
  seeds0 : SeedsG g t0 sb
  rep : t0.Rep foldHash (c.args0 cc)
  seeds : SeedTableAt d.dmem c.seedsA (g 61) (t0.retain keepSeed)
    (fun k ↦ (c.args0 cc k).filter (keepSeed k))
  growth : g 102 = BitVec.ofNat 64 (t0.retain keepSeed).growth
  items : g 103 = BitVec.ofNat 64 (t0.retain keepSeed).items
  pages : g 100 = c.hp.ptr
  count : g 101 = BitVec.ofNat 64 c.n
  own0 : g 104 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[0]'(by simp [own32]))
    ((own32 c.p (c.ka cc) (c.kb cc))[1]'(by simp [own32]))
  own1 : g 105 = pack32 ((own32 c.p (c.ka cc) (c.kb cc))[2]'(by simp [own32]))
    ((own32 c.p (c.ka cc) (c.kb cc))[3]'(by simp [own32]))
  seg : SegG c g cc
  ns : g 128 = BitVec.ofNat 64 c.ns

/-- After the streams' `malloc` (`40 n_s` bytes): the buffer (ghost 121) handed out, or a null
pointer; the run's streams' pointer (130). -/
def PmS (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 xb, InSeg c g cc (xb ++ sb ++ cb) (c.x0 cc).1.1.cells d ∧
    Own1 c g cc cb sb t0 d ∧ g 130 = c.hs.ptr ∧ 0 < c.ns ∧
    ((g 121 = 0 ∧ xb = []) ∨ (g 121 ≠ 0 ∧ xb = [(g 121, 40 * c.ns)]))

/-- **The copy's first `m` streams**: the run's, their `next` the cursors of `start(a)`; the words
at `0` and `8` (each stream's name) as at the entry. -/
def Copied (c : Call T) (d : DataMem) (b : BitVec 64) (cc m : Nat) : Prop :=
  ∀ i (hi : i < m) (hs : i < c.s.2.1.streams.size),
    StreamAt d (b + BitVec.ofNat 64 (40 * i)) (c.es i)
      { c.s.2.1.streams[i] with next := (curAt c (c.ka cc) i).toNat } ∧
    ∀ o ∈ [0, 8], ∀ v : Nat,
      WordAt c.m0.dmem (c.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v →
      WordAt d (b + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 v

/-- The streams' copy at stream `i` (ghost 131). -/
def PcS (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0, InSeg c g cc ((g 121, 40 * c.ns) :: sb ++ cb) (c.x0 cc).1.1.cells d ∧
    Own1 c g cc cb sb t0 d ∧ g 130 = c.hs.ptr ∧ g 121 ≠ 0 ∧ (g 131).toNat < c.ns ∧
    Copied c d.dmem (g 121) cc (g 131).toNat

/-- **The streams copied**: none (`n_s = 0`, the dangling `8`), or the copy at ghost 134, its block
`sx`. -/
def StreamsDone (c : Call T) (g : Nat → BitVec 64) (cc : Nat) (sx : List Region) (d : DataMem) :
    Prop :=
  (c.ns = 0 ∧ g 134 = 8#64 ∧ sx = []) ∨
    (0 < c.ns ∧ g 134 ≠ 0 ∧ sx = [(g 134, 40 * c.ns)] ∧ Copied c d (g 134) cc c.ns)

/-- `.LBB499_41`, the streams copied. -/
def PcN (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 sx, InSeg c g cc (sx ++ sb ++ cb) (c.x0 cc).1.1.cells d ∧
    Own1 c g cc cb sb t0 d ∧ StreamsDone c g cc sx d.dmem

/-- After the counts' `calloc` (`4 n_c` bytes, `n_c` ghost 129): the buffer (ghost 133) handed
out zeroed, or a null pointer; the prediction's pc spilled (147). -/
def PcC (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 sx xb, InSeg c g cc (xb ++ sx ++ sb ++ cb) (c.x0 cc).1.1.cells d ∧
    Own1 c g cc cb sb t0 d ∧ StreamsDone c g cc sx d.dmem ∧ 0 < c.pcs ∧
    g 129 = BitVec.ofNat 64 c.pcs ∧ g 147 = BitVec.ofNat 64 c.p.pc ∧
    ((g 133 = 0 ∧ xb = []) ∨
      (g 133 ≠ 0 ∧ xb = [(g 133, 4 * c.pcs)] ∧ ∀ i < 4 * c.pcs,
        d.dmem.get? (g 133 + BitVec.ofNat 64 i) = some 0))

/-- **The counts**: none (`n_c = 0`, the dangling `4`), or the zeroed buffer at ghost 148, its
block `xc`. -/
def CountsDone (c : Call T) (g : Nat → BitVec 64) (xc : List Region) (d : DataMem) : Prop :=
  (c.pcs = 0 ∧ g 148 = 4#64 ∧ xc = []) ∨
    (0 < c.pcs ∧ g 148 ≠ 0 ∧ xc = [(g 148, 4 * c.pcs)] ∧
      ∀ i < 4 * c.pcs, d.get? (g 148 + BitVec.ofNat 64 i) = some 0)

/-- **The run's and the stop's words** (`runWords`, `lanesStopWords`): the counts' length (129),
the pc (147, 173), `start(a)`'s frame and `next_free` (170, 171), the stream (172). -/
structure RunG (c : Call T) (g : Nat → BitVec 64) (cc : Nat) : Prop where
  nc : g 129 = BitVec.ofNat 64 c.pcs
  pc : g 147 = BitVec.ofNat 64 c.p.pc
  pc' : g 173 = BitVec.ofNat 64 c.p.pc
  fp : g 170 = BitVec.ofNat 64 (fp32 c.p (c.ka cc))
  nf : g 171 = BitVec.ofNat 64 (nf32 c.p (c.ka cc))
  stream : g 172 = BitVec.ofNat 64 c.p.stream

/-- At `walk::<Segment>`'s call: the segment, the run, the steps and the stop in the frame. -/
def PwC (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb sb t0 sx xc, InSeg c g cc (xc ++ sx ++ sb ++ cb) (c.x0 cc).1.1.cells d ∧
    Own1 c g cc cb sb t0 d ∧ StreamsDone c g cc sx d.dmem ∧ CountsDone c g xc d.dmem ∧
    RunG c g cc

/-- The frame's objects a walk ends with: the Keccak steps' `Vec` (frame 96), the segment (224),
the run (496), the result (784). -/
abbrev Call.lanesF (c : Call T) : BitVec 64 := c.fr.base + 96#64
abbrev Call.segF (c : Call T) : BitVec 64 := c.fr.base + 224#64
abbrev Call.runF (c : Call T) : BitVec 64 := c.fr.base + 496#64
abbrev Call.resF (c : Call T) : BitVec 64 := c.fr.base + 784#64

/-- The error's site's block (ghosts 150, 151), if of capacity not `0`. -/
def errSite (g : Nat → BitVec 64) : List Region :=
  if g 150 = 0 then [] else [(g 151, (g 150).toNat)]

/-- A `Witness` fault's message's block (ghosts 154, 155; the tag 153), if of capacity not `0`. -/
def errMsg (g : Nat → BitVec 64) : List Region :=
  if (g 153).toNat % 2 ^ 32 = 5 ∧ g 154 ≠ 0 then [(g 155, (g 154).toNat)] else []

/-- **The walk's result**: `Ok(b)` (ghost 150 `-1`, 151's low byte `b`) or an error owning `eb`:
its site's block and its message's (`errSite`, `errMsg`). -/
def ResG (g : Nat → BitVec 64)
    (r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut)))
    (y : WalkState T × SegOut) (eb : List Region) : Prop :=
  match r with
  | .ok (b, y') => y = y' ∧ eb = [] ∧ g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
      (g 151).toNat % 256 = (if b then 1 else 0)
  | .error _ => (g 150).toNat < 2 ^ 63 ∧ eb = errSite g ++ errMsg g

/-- **The own cells after the walk**, ending in `y`: `y`'s, whether it returned or failed
(`SegWalkPost`). -/
def cellsOf (y : WalkState T × SegOut) : Option (Nat → Cell) := some y.1.1.cells

/-- **What a walk that returned leaves of the run**, in memory `dw`: its `RowSet` holds the walk's rows, in
the blocks `bo` (`RowsRan`), and its bytecode counts are as many as the caller's run's. -/
def RunKept (c : Call T) (cc : Nat) (bo : List Region) (dw : DataMem) : Prop :=
  RowsRan c.plan (c.p.stop (c.kb cc)) (c.x0 cc) (c.runF + 48#64) bo dw ∧ WordAt dw (c.runF + 40#64) 8 c.pcs

/-- **The walk of segment `cc` ended** in `r`, in memory `dw` (the walk's return): its objects at
the frame holding `y` and owning `bo`, the error's blocks `eb`; the result's ghosts (`ResG`). -/
structure Walked (c : Call T) (g : Nat → BitVec 64) (cc : Nat)
    (r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut)))
    (y : WalkState T × SegOut) (bo eb : List Region) (dw : DataMem) : Prop where
  walk : ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.segMachine c.plan).interp
    (c.p.stop (c.kb cc)) (c.x0 cc) r
  objs : ObjsAt c.K dw c.runF c.segF c.lanesF c.hp.ptr c.E.ga c.n y bo
  res : ResG g r y eb
  disj : ProverAsm.Statement.TranscriptTier.Disjoint (bo ++ eb)
  /-- The kit's read-only data as at the entry: the walk writes none of it. -/
  ro : ∀ p, InRegions c.K.ro p → dw.get? p = c.m0.dmem.get? p
  kept : (∃ v, r = .ok v) → RunKept c cc bo dw

/-- After `walk::<Segment>`: the prediction's ghosts, the cursors' blocks, the walk's end in the
frame's objects. -/
def PpW (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo eb, InSeg c g cc (bo ++ eb ++ cb) (cellsOf y) d ∧ PredG c g ∧
    Curs c g cc cb d.dmem ∧ Walked c g cc r y bo eb d.dmem

/-! ## The output -/

/-- **The cursors' blocks past the walk**: none (`n = 0`), or `start(b)`'s (ghost 42) and
`start(a)`'s (41), whose bytes the output path no longer reads. -/
def CursB (c : Call T) (g : Nat → BitVec 64) (cb : List Region) : Prop :=
  (c.nn = 0 ∧ cb = []) ∨ (0 < c.nn ∧ g 41 ≠ 0 ∧ g 42 ≠ 0 ∧ cb = [(g 42, c.blk), (g 41, c.blk)])

/-- **Past the walk**: `n` (ghost 39, below `2 ^ 60`), which the output path tests, and the
cursors' blocks `cb`. -/
structure PostG (c : Call T) (g : Nat → BitVec 64) (cb : List Region) : Prop where
  n : g 39 = BitVec.ofNat 64 c.nn
  nlt : c.nn < 2 ^ 60
  curs : CursB c g cb

/-- Byte `i` of an out made of the walk's objects: the run's, the segment's, the steps' `Vec`'s. -/
def Call.src (c : Call T) (i : Nat) : BitVec 64 :=
  if i < 288 then c.runF + BitVec.ofNat 64 i
  else if i < 560 then c.segF + BitVec.ofNat 64 (i - 288) else c.lanesF + BitVec.ofNat 64 (i - 560)

/-- **The out's bytes `[lo, hi)` at `o`** are those of the walk's objects in `dw`. -/
def Img (c : Call T) (d dw : DataMem) (o : BitVec 64) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → d.get? (o + BitVec.ofNat 64 i) = dw.get? (c.src i)

/-- The frame's out (frame 888). -/
abbrev Call.outF (c : Call T) : BitVec 64 := c.fr.base + 888#64

/-- **On the output path** of segment `cc`, the walk ended in `dw` as `Walked` says, the segment's
blocks `xb` live; the walk's blocks and the shared reads (`keep`) and the walk's objects in the
frame (`src`) as in `dw`. -/
structure OutAt' (c : Call T) (g : Nat → BitVec 64) (cc : Nat)
    (r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut)))
    (y : WalkState T × SegOut) (bo eb xb : List Region) (dw : DataMem) (d : MachineData) :
    Prop where
  seg : InSeg c g cc xb (cellsOf y) d
  walked : Walked c g cc r y bo eb dw
  keep : ∀ p, InRegions (bo ++ eb) p ∨ c.K.reads p → d.dmem.get? p = dw.get? p
  src : ∀ i < outBytes, d.dmem.get? (c.src i) = dw.get? (c.src i)

/-- `Ok(true)`, abandoned or not (ghost 163). -/
def Aband (g : Nat → BitVec 64) (y : WalkState T × SegOut) : Prop :=
  g 163 = BitVec.ofNat 64 (if y.2.2.1.abandoned then 1 else 0)

/-- The run copied out (`mc1`'s, frame 888). -/
def Pmc1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo dw, OutAt' c g cc r y bo [] (bo ++ cb) dw d ∧ PostG c g cb ∧
    r = .ok (true, y) ∧ Aband g y ∧ Img c d.dmem dw c.outF 0 288

/-- The segment copied out (`mc2`'s, frame 1176). -/
def Pmc2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo dw, OutAt' c g cc r y bo [] (bo ++ cb) dw d ∧ PostG c g cb ∧
    r = .ok (true, y) ∧ Aband g y ∧ Img c d.dmem dw c.outF 0 560

/-- **The out at frame 888 complete** (`someO`, the steps' `Vec` copied): not abandoned. -/
def PsomeO (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo dw, OutAt' c g cc r y bo [] (bo ++ cb) dw d ∧ PostG c g cb ∧
    r = .ok (true, y) ∧ y.2.2.1.abandoned = false ∧ Img c d.dmem dw c.outF 0 584

/-- `Some(out)`'s rest copied (frame 1472), its first word ghost 164. -/
def Pmc3 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo dw, OutAt' c g cc r y bo [] (bo ++ cb) dw d ∧ PostG c g cb ∧
    r = .ok (true, y) ∧ y.2.2.1.abandoned = false ∧
    Img c d.dmem dw (c.fr.base + 1464#64) 8 584 ∧ g 164 = BitVec.ofNat 64 (wordOf dw c.runF 8)

/-- **Segment `cc`'s walk ended in `r`, with no output**: the error's blocks `eb` (`ResG`). -/
structure Gone (c : Call T) (g : Nat → BitVec 64) (cc : Nat)
    (r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut)))
    (y : WalkState T × SegOut) (eb : List Region) : Prop where
  walk : ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.segMachine c.plan).interp
    (c.p.stop (c.kb cc)) (c.x0 cc) r
  res : ResG g r y eb
  none : (ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine c.plan) r).map
    (·.2) = none

/-- **The out dropped** (`dropOk`: an abandoned `Ok(true)`; `dropE`: an error or `Ok(false)`), its
blocks taken back: the error's blocks `eb` and the cursors' left. -/
def Pdrop (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y eb, InSeg c g cc (eb ++ cb) (cellsOf y) d ∧ PostG c g cb ∧ Gone c g cc r y eb

/-- **An abandoned `Ok(true)`'s out dropped** (`dropOk`): no error's blocks. -/
def PdropOk (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y, InSeg c g cc cb (cellsOf y) d ∧ PostG c g cb ∧ Gone c g cc r y []

/-- An error or `Ok(false)`, before its copies (`errO`); after the run's (`mcE1`); after the
segment's (`mcE2`). -/
def PerrO (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo eb dw, OutAt' c g cc r y bo eb (bo ++ eb ++ cb) dw d ∧
    PostG c g cb ∧ (∀ y', r ≠ .ok (true, y'))
def PmcE1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo eb dw, OutAt' c g cc r y bo eb (bo ++ eb ++ cb) dw d ∧
    PostG c g cb ∧ (∀ y', r ≠ .ok (true, y')) ∧ Img c d.dmem dw c.outF 0 288
def PmcE2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo eb dw, OutAt' c g cc r y bo eb (bo ++ eb ++ cb) dw d ∧
    PostG c g cb ∧ (∀ y', r ≠ .ok (true, y')) ∧ Img c d.dmem dw c.outF 0 560

/-- **An error's blocks freed** from the site's (`fE1`, after the site's `String`'s, the message's
left), then the message's (`fE2`). -/
def PfE1 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y, InSeg c g cc (errMsg g ++ cb) (cellsOf y) d ∧ PostG c g cb ∧
    Gone c g cc r y (errSite g ++ errMsg g) ∧ ∃ e, r = .error e
def PfE2 (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y, InSeg c g cc cb (cellsOf y) d ∧ PostG c g cb ∧
    Gone c g cc r y (errSite g ++ errMsg g) ∧ ∃ e, r = .error e

/-- **The output decided** (`fr1`, `free1`, `free2`, `slot`): the tag (ghost 165), the segment's
blocks `xb` the cursors' and, for `Some`, the walk's. For `Some(out)` the rest of the out at frame
1472 and its first word the tag; for `None` the tag `-1`. `cb'` the cursors' blocks not yet
freed. -/
structure Decided (c : Call T) (g : Nat → BitVec 64) (cc : Nat)
    (r : Except ProverAsm.Model.Execute.ExecError (Bool × (WalkState T × SegOut)))
    (y : WalkState T × SegOut) (bo : List Region) (dw : DataMem) (d : MachineData) : Prop where
  walk : ProverAsm.Model.Segments.Walk (ProverAsm.Model.Segments.segMachine c.plan).interp
    (c.p.stop (c.kb cc)) (c.x0 cc) r
  out : match (ProverAsm.Model.Segments.segOut (ProverAsm.Model.Segments.segMachine c.plan)
      r).map (·.2) with
    | none => g 165 = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ bo = []
    | some _ => (∃ b, r = .ok (b, y)) ∧ ObjsAt c.K dw c.runF c.segF c.lanesF c.hp.ptr c.E.ga c.n y bo ∧
        ProverAsm.Statement.TranscriptTier.Disjoint bo ∧ (∀ p, InRegions bo p ∨ c.K.reads p → d.dmem.get? p = dw.get? p) ∧
        (∀ p, InRegions c.K.ro p → dw.get? p = c.m0.dmem.get? p) ∧
        Img c d.dmem dw (c.fr.base + 1464#64) 8 584 ∧ g 165 = BitVec.ofNat 64 (wordOf dw c.runF 8) ∧
        RunKept c cc bo dw

/-- At `fr1` (both cursors' blocks to free), `free1` (`start(a)`'s), `free2` (none), `slot`. -/
def Pdec (cbOf : Nat → BitVec 64 → List Region → List Region) (c : Call T)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc cb r y bo dw, InSeg c g cc (bo ++ cbOf c.nn (g 41) cb) (cellsOf y) d ∧
    PostG c g cb ∧ Decided c g cc r y bo dw d

/-- At `fr1` and `free1`, reached only when `n ≠ 0`: `Pdec`, and `n` not `0`. -/
def PdecN (cbOf : Nat → BitVec 64 → List Region → List Region) (c : Call T)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pdec cbOf c g d ∧ 0 < c.nn

/-- The cursors' blocks left at `fr1` (all), `free1` (`start(a)`'s), `free2` and `slot` (none). -/
def cbAll (_ : Nat) (_ : BitVec 64) (cb : List Region) : List Region := cb
def cbA (nn : Nat) (a : BitVec 64) (_ : List Region) : List Region :=
  if nn = 0 then [] else [(a, 8 * nn)]
def cbNone (_ : Nat) (_ : BitVec 64) (_ : List Region) : List Region := []

/-- **Output `c` written** (`outW`): segment `cc` done, `Between` at `cc + 1`. -/
def PoutW (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cc σ' bl, c.lo ≤ cc ∧ cc < c.hi ∧ Ghosts c g cc ∧ Between c (cc + 1) σ' bl d ∧ d.df = false

end

/-! ## The table of cuts -/

/-- The return's node: every node from it on is the return. -/
abbrev finIdx : Nat := 48

/-- The cuts, by number, in the order of the segment's path: the entry, the head, the cursors' (2
to 7), `Prediction::args`' (8, 9), the `retain` loops' (10, A 11 to 18, B 19 to 24), after
`Prediction::own` (25), the streams and the counts (26 to 29), `walk::<Segment>`'s call (30) and
after it (31), the output's (32 to 46), output `c` written (47), the return (`finIdx`). -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => head
  | 2 => alloc1
  | 3 => vec1
  | 4 => one1
  | 5 => alloc2
  | 6 => vec2
  | 7 => one2
  | 8 => preArgs
  | 9 => postArgs
  | 10 => group0
  | 11 => headA
  | 12 => groupA
  | 13 => bucketA
  | 14 => slotA
  | 15 => copyA
  | 16 => eraseA
  | 17 => delA
  | 18 => mirA
  | 19 => headB
  | 20 => groupB
  | 21 => bucketB
  | 22 => eraseB
  | 23 => delB
  | 24 => mirB
  | 25 => postOwn
  | 26 => mallocS
  | 27 => copyS
  | 28 => cntS
  | 29 => callocC
  | 30 => atW
  | 31 => postWalk
  | 32 => mc1
  | 33 => mc2
  | 34 => someO
  | 35 => mc3
  | 36 => dropOk
  | 37 => errO
  | 38 => mcE1
  | 39 => mcE2
  | 40 => dropE
  | 41 => fE1
  | 42 => fE2
  | 43 => fr1
  | 44 => free1
  | 45 => free2
  | 46 => slot
  | 47 => outW
  | _ => fin

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels]

/-- Each cut's facts. -/
def fact (c : Call T) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c
  | 1 => Ph c
  | 2 => Pa1 c
  | 3 => Pv1 c
  | 4 => Po1 c
  | 5 => Pa2 c
  | 6 => Pv2 c
  | 7 => Po2 c
  | 8 => PpA c
  | 9 => PpB c
  | 10 => Pg0 c
  | 11 => LoopA (Prt c)
  | 12 => LoopA (PrG c)
  | 13 => LoopA (PrB c)
  | 14 => LoopA (PrS c)
  | 15 => LoopA (PrC c)
  | 16 => LoopA (PrE c)
  | 17 => LoopA (PrD c)
  | 18 => LoopA (PrM c)
  | 19 => LoopB (Prt c)
  | 20 => LoopB (PrG c)
  | 21 => LoopB (PrB c)
  | 22 => LoopB (PrE c)
  | 23 => LoopB (PrD c)
  | 24 => LoopB (PrM c)
  | 25 => PpO c
  | 26 => PmS c
  | 27 => PcS c
  | 28 => PcN c
  | 29 => PcC c
  | 30 => PwC c
  | 31 => PpW c
  | 32 => Pmc1 c
  | 33 => Pmc2 c
  | 34 => PsomeO c
  | 35 => Pmc3 c
  | 36 => PdropOk c
  | 40 => Pdrop c
  | 37 => PerrO c
  | 38 => PmcE1 c
  | 39 => PmcE2 c
  | 41 => PfE1 c
  | 42 => PfE2 c
  | 43 => PdecN cbAll c
  | 44 => PdecN cbA c
  | 45 | 46 => Pdec cbNone c
  | 47 => PoutW c
  | _ => Pfin c

end

/-- Every cut's heap part: `Call.H`. -/
def heap (c : Call T) (_ : Nat) : (Nat → BitVec 64) → BitVec 64 → Prop := c.H

/-- A phase's weight. -/
abbrev ph (j : Nat) : Nat := (60 - j) * 2 ^ 150

/-- The `retain` loops' phases: loop A's cuts weigh as its head (11), loop B's as its (19). -/
def phOf (j : Nat) : Nat :=
  if 11 ≤ j ∧ j ≤ 18 then ph 11 else if 19 ≤ j ∧ j ≤ 24 then ph 19 else ph j

/-- Within a phase: the entries left in a cursor loop or the streams' copy; in a `retain` loop the
full buckets left, the step in the cycle (`18 - j` in A, `24 - j` in B), the groups left. -/
def inner (j : Nat) (g : Nat → BitVec 64) : Nat :=
  match j with
  | 3 => 2 ^ 64 - (g 43).toNat
  | 4 => 2 ^ 64 - (g 49).toNat
  | 6 => 2 ^ 64 - (g 53).toNat
  | 7 => 2 ^ 64 - (g 57).toNat
  | 27 => 2 ^ 64 - (g 131).toNat
  | 12 | 20 => (g 72).toNat * 2 ^ 80 + (if j = 12 then 6 else 4) * 2 ^ 68 + (2 ^ 64 - (g 75).toNat)
  | j => if 11 ≤ j ∧ j ≤ 18 then (g 72).toNat * 2 ^ 80 + (18 - j) * 2 ^ 68
    else if 19 ≤ j ∧ j ≤ 24 then (g 72).toNat * 2 ^ 80 + (24 - j) * 2 ^ 68 else 0

/-- **The measure**: the segments left (`hi - c`, ghost 26 `c`), the phase, the step within it;
the entry above all, the return below all. -/
def μ (c : Call T) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if j = 0 then 2 ^ 230 else if finIdx ≤ j then 0 else
    (c.hi - (g 26).toNat) * 2 ^ 160 + phOf j + inner j g

/-- The return `WorkerSpec` asks for, or a stop. -/
def Q [GPowTable T] [SharedGPowTable T] [Kraken.Labels] (ρ : RunCfg) (c : Call T) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    WorkerPost c.K c.rt c.S c.σ c.plan c.s c.p c.bs c.E c.pg c.n c.m0 st.data) ∨ ρ.Stp st

end

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host]

/-- **From cut `j` at `st`**: the return, a stop, or a cut of lower measure. -/
def Goal (k : Nat) (ρ : RunCfg) (c : Call T) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually ρ.tr (fun st' ↦ Q ρ c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize c.Out (heap c j') (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Execute.SegRun.Worker
