module

public import ProverAsm.Runtime.FixupsTable
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.RawVec

/-!
# The executor's state in memory (x86-64)

Where the machine code of `cpu::execute` and `cpu::segments` (`x86v3clmul` prover pin) keeps the
state that the executor's model (`ProverAsm.Model.Execute`) and the segment executor's model
(`ProverAsm.Model.Segments`) name: a `Cell`, memory's cells in their pages (`Mem`'s page table),
`Mem`'s `used`, `counts` and links, a `Run`'s registers, step count, streams and bytecode counts,
and a `Prediction`. The offsets are the pinned assembly's (rustc reorders fields); each is read
off the code that uses it, named in the definition's docstring.

These are representations, not contracts: a contract says which of them hold before and after a
call. `MemAt` covers what `segments::run` reads and writes itself; `walk::<Mem>`'s contract adds
the g-power table (at `48`) and the unwritten reads.

- `Cell` (32 bytes): the word's three lanes at `0`, `8`, `16`, the count (`u32`) at `24`, the state
  (`u8`, `0` unwritten, `1` linked, `2` written) at `28` (`Memory::word`, `Mem::grow`, the merge's
  `m.at(cell).count`, `segments.rs:434`).
- `Mem`: the page table `Vec<Box<[Cell; 65536]>>` at `0` (`Mem::grow`), the links'
  `RawTable<(u32, Vec<u32>)>` at `696` (`unseen_is_empty`'s `items` at `720`), `used` at `736`,
  `counts` (`u32`) at `760` (the merge's `m.counts = max(..)`).
- `Run` (288 bytes): `streams` at `0`, `bytecode_count` at `24`, `rows` at `48`, `steps` at `264`
  (the merge's `run.steps += r.steps`), `pc`, `fp`, `next_free` (`u32`) at `272`, `276`, `280`
  (`start_of`, and `Run::new` in the segment worker).
- `Stream` (40 bytes): the entries' slice at `16` (pointer, null for `None`) and `24` (length),
  `next` at `32` (`Stream::pop`).
- `Prediction` (96 bytes): `at2.cursors` at `0`, `at2.fp`, `at2.next_free` at `24`, `28`, `dcur` at
  `32`, `args` at `56`, `pc`, `stream`, `stride`, `dnf` at `80`, `84`, `88`, `92`
  (`Prediction::own`, and the segment worker's `Run::new` and stop).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Parameters
open ProverAsm.Model.Execute (Cell CellState Mem Run)
open ProverAsm.Model.Segments (RawTable Prediction)

@[expose] public section

/-! ## Cells and pages -/

/-- A cell's bytes. -/
def cellBytes : Nat := 32

/-- A page's cells (`PAGE`, `PAGE_LOG = 16`). -/
def pageCells : Nat := 65536

/-- A cell state's byte (`#[repr(u8)] enum State`). -/
def stateCode : CellState → Nat
  | .unwritten => 0
  | .linked => 1
  | .written => 2

/-- **The 32 bytes at `a` hold cell `c`**: the word's lanes, the count (`u32`), the state's
byte. Bytes `29..32` are padding. -/
structure CellAt (d : DataMem) (a : BitVec 64) (c : Cell) : Prop where
  c0 : WordAt d a 8 c.word.c0.lane.toNat
  c1 : WordAt d (a + 8#64) 8 c.word.c1.lane.toNat
  c2 : WordAt d (a + 16#64) 8 c.word.c2.lane.toNat
  count : WordAt d (a + 24#64) 4 c.count
  state : WordAt d (a + 28#64) 1 (stateCode c.state)

/-- Cell `c`'s address, page `i` at `pg i`. -/
def cellAddr (pg : Nat → BitVec 64) (c : Nat) : BitVec 64 :=
  pg (c / pageCells) + BitVec.ofNat 64 (cellBytes * (c % pageCells))

/-- **The page table at `a` holds `pages` pages, at `pg`, with the cells `cells`**: the table's
`RawVecInner` `h` and length; page `i`'s pointer in the table's slot `i`; every cell of every page
in place. -/
structure PagesAt (d : DataMem) (a : BitVec 64) (h : VecHdr) (pg : Nat → BitVec 64) (pages : Nat)
    (cells : Nat → Cell) : Prop where
  hdr : RawVecAt d a h
  len : WordAt d (a + 16#64) 8 pages
  le : pages ≤ h.cap.toNat
  ptr : ∀ i < pages, WordAt d (h.ptr + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat
  cell : ∀ c < pageCells * pages, CellAt d (cellAddr pg c) (cells c)

/-! ## Tables and links -/

/-- **The header of the `RawTable` at `a`**: its control pointer, `bucket_mask` and `items` (at
`0`, `8`, `24`), and `t`'s control bytes from the control pointer: the `mask + 16` a group load at
a bucket reads (hashbrown's static empty table, of `mask = 0`, has only these 16). -/
structure TableHdrAt {V : Type} (d : DataMem) (a ctrl : BitVec 64) (t : RawTable V) : Prop where
  ptr : WordAt d a 8 ctrl.toNat
  mask : WordAt d (a + 8#64) 8 t.mask
  items : WordAt d (a + 24#64) 8 t.items
  ctrlBytes : ∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)

/-- Bucket `i` of a `RawTable<(u32, Vec<u32>)>`: 32 bytes, `32·(i + 1)` below the control bytes. -/
def linkBucket (ctrl : BitVec 64) (i : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (32 * (i + 1))

/-- **The `RawTable<(u32, Vec<u32>)>` at `a` holds the links `links`**: its header; each full
bucket's key (`u32`, first) and its `Vec<u32>` (at `8`) holding the bucket's value, not empty; and
`t` holds a map whose entries, an absent one read as empty, are `links`. -/
structure LinksAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable (List Nat))
    (links : Nat → List Nat) : Prop where
  hdr : TableHdrAt d a ctrl t
  full : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
    WordAt d (linkBucket ctrl i) 4 (t.key i) ∧ ∃ h : VecHdr,
      VecHdrAt d (linkBucket ctrl i + 8#64) h (t.val i).length ∧
      ∀ j (hj : j < (t.val i).length),
        WordAt d (h.ptr + BitVec.ofNat 64 (4 * j)) 4 (t.val i)[j]
  rep : ∃ mp : Nat → Option (List Nat), t.Rep mp ∧ ∀ k, (mp k).getD [] = links k
  /-- Each full bucket's `Vec` is not empty: `link` pushes onto it, and `spread` erases the bucket. -/
  nonempty : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → t.val i ≠ []

/-! ## Memory -/

/-- **The `Mem` at `a` holds `m`, but for its g-power table and unwritten reads**: the page table
(`h`, the pages at `pg`), the links' table (control bytes at `ctrl`, values `t`), `used` (at
`736`, at most the pages' cells) and `counts` (`u32`, at `760`). -/
structure MemAt {T : Type} (d : DataMem) (a : BitVec 64) (h : VecHdr) (pg : Nat → BitVec 64)
    (ctrl : BitVec 64) (t : RawTable (List Nat)) (m : Mem T) : Prop where
  pages : PagesAt d a h pg m.pages m.cells
  links : LinksAt d (a + 696#64) ctrl t m.links
  used : WordAt d (a + 736#64) 8 m.used
  usedLe : m.used ≤ pageCells * m.pages
  counts : WordAt d (a + 760#64) 4 m.counts

/-! ## A run -/

/-- A `Run`'s bytes. -/
def runBytes : Nat := 288

/-- **The 40 bytes at `a` hold stream `s`**: its entries' slice (`e`: the pointer, null for none,
and the length, the entries' count) and its cursor. The entries' values are `walk`'s contract's. -/
structure StreamAt (d : DataMem) (a : BitVec 64) (e : BitVec 64 × Nat)
    (s : ProverAsm.Model.Execute.Stream) : Prop where
  entries : WordAt d (a + 16#64) 8 e.1.toNat
  len : WordAt d (a + 24#64) 8 e.2
  present : s.entries.isSome = (e.1 != 0)
  size : ∀ es, s.entries = some es → es.size = e.2
  next : WordAt d (a + 32#64) 8 s.next

/-- **The `Run` at `a` holds `r`, but for its rows**: the registers (`u32`), the step count; the
streams' `Vec` (`hs`) and each stream (entries `es i`); the bytecode counts' `Vec<u32>` (`hc`) of
`pcs` counts. -/
structure RunAt (d : DataMem) (a : BitVec 64) (hs : VecHdr) (es : Nat → BitVec 64 × Nat)
    (hc : VecHdr) (pcs : Nat) (r : Run) : Prop where
  pc : WordAt d (a + 272#64) 4 r.pc
  fp : WordAt d (a + 276#64) 4 r.fp
  nextFree : WordAt d (a + 280#64) 4 r.nextFree
  steps : WordAt d (a + 264#64) 8 r.steps
  streams : VecHdrAt d a hs r.streams.size
  stream : ∀ i (hi : i < r.streams.size),
    StreamAt d (hs.ptr + BitVec.ofNat 64 (40 * i)) (es i) r.streams[i]
  counts : VecHdrAt d (a + 24#64) hc pcs
  count : ∀ i < pcs, WordAt d (hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (r.bytecodeCount i)

/-! ## A prediction -/

/-- A `Prediction`'s bytes. -/
def predBytes : Nat := 96

/-- **The `Prediction` at `a` holds `p`, but for its arguments**: iteration 2's cursors (`Vec<usize>`
`hc`), frame and `next_free`; the cursors' steps (`Vec<usize>` `hd`); the loop's pc and stream,
the stride and the heap's step, each a `u32`. The arguments' `Vec` at `56` is `Prediction::args`'s
contract's. -/
structure PredAt {A : Type} (d : DataMem) (a : BitVec 64) (hc hd : VecHdr) (p : Prediction A) :
    Prop where
  cursors : VecHdrAt d a hc p.at2.cursors.length
  cursor : ∀ i (hi : i < p.at2.cursors.length),
    WordAt d (hc.ptr + BitVec.ofNat 64 (8 * i)) 8 p.at2.cursors[i]
  fp : WordAt d (a + 24#64) 4 p.at2.fp
  nextFree : WordAt d (a + 28#64) 4 p.at2.nextFree
  dcurs : VecHdrAt d (a + 32#64) hd p.dcur.length
  dcur : ∀ i (hi : i < p.dcur.length), WordAt d (hd.ptr + BitVec.ofNat 64 (8 * i)) 8 p.dcur[i]
  pc : WordAt d (a + 80#64) 4 p.pc
  stream : WordAt d (a + 84#64) 4 p.stream
  stride : WordAt d (a + 88#64) 4 p.stride
  dnf : WordAt d (a + 92#64) 4 p.dnf

/-- **The `Vec<(u32, Cell, F64)>` of `Prediction::args` holds `args`**: its header at `a` (the
prediction's `+ 56`); element `i`'s 48 bytes hold the cell at `0`, the offset (`u32`) at `32`, the
ratio's lane at `40` (`Prediction::args`'s reads). -/
structure ArgsAt (d : DataMem) (a : BitVec 64) (h : VecHdr)
    (args : List ProverAsm.Model.Segments.Arg) : Prop where
  hdr : VecHdrAt d a h args.length
  cell : ∀ i (hi : i < args.length), CellAt d (h.ptr + BitVec.ofNat 64 (48 * i)) args[i].2.1
  off : ∀ i (hi : i < args.length), WordAt d (h.ptr + BitVec.ofNat 64 (48 * i + 32)) 4 args[i].1
  ratio : ∀ i (hi : i < args.length),
    WordAt d (h.ptr + BitVec.ofNat 64 (48 * i + 40)) 8 args[i].2.2.lane.toNat

/-! ## A segment and its output -/

open ProverAsm.Model.Segments (Segment Over Event SegOut)

/-- **The 32 bytes at `a` hold event `e`** (`enum Event`): the tag (`u32`, `0` `Put`, `1` `Link`, `2`
`Unwritten`) at `0`, the first cell at `4`; `Put`'s word's lanes at `8`, `16`, `24`; `Link`'s
second cell at `8` (the merge's replay, `segments.rs:414`). -/
def EventAt (d : DataMem) (a : BitVec 64) : Event → Prop
  | .put c v => WordAt d a 4 0 ∧ WordAt d (a + 4#64) 4 c ∧ WordAt d (a + 8#64) 8 v.c0.lane.toNat ∧
      WordAt d (a + 16#64) 8 v.c1.lane.toNat ∧ WordAt d (a + 24#64) 8 v.c2.lane.toNat
  | .link a2 a3 => WordAt d a 4 1 ∧ WordAt d (a + 4#64) 4 a2 ∧ WordAt d (a + 8#64) 4 a3
  | .unwritten c => WordAt d a 4 2 ∧ WordAt d (a + 4#64) 4 c

/-- **The `RawTable<(u32, Cell)>` at `a` holds the map `mp`** (the seeds, `Prediction::args`'s
result): 40-byte buckets, the key (`u32`) at `0`, the cell at `8`. -/
structure CellTableAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable Cell)
    (mp : Nat → Option Cell) : Prop where
  hdr : TableHdrAt d a ctrl t
  full : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
    WordAt d (ctrl - BitVec.ofNat 64 (40 * (i + 1))) 4 (t.key i) ∧
      CellAt d (ctrl - BitVec.ofNat 64 (40 * (i + 1)) + 8#64) (t.val i)
  rep : t.Rep mp

/-- **The `RawTable<(u32, Over)>` at `a` holds the overlay `mp`**: 48-byte buckets
(`ProverAsm.Runtime.bucketAt`), the key (`u32`) at `0`, the cell at `8`, `init` and `delta` (`u32`)
at `40` and `44`. -/
structure OverTableAt (d : DataMem) (a ctrl : BitVec 64) (t : RawTable Over)
    (mp : Nat → Option Over) : Prop where
  hdr : TableHdrAt d a ctrl t
  full : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
    WordAt d (bucketAt ctrl i) 4 (t.key i) ∧ CellAt d (bucketAt ctrl i + 8#64) (t.val i).cell ∧
      WordAt d (bucketAt ctrl i + 40#64) 4 (t.val i).init ∧
      WordAt d (bucketAt ctrl i + 44#64) 4 (t.val i).delta
  rep : t.Rep mp

/-- The seeds as a map. -/
def seedMap (seeds : List (Nat × Cell)) (c : Nat) : Option Cell :=
  (seeds.find? (·.1 == c)).map (·.2)

/-- The 272 bytes of a `Segment` at `a` (a segment's output's `+ 288`, the segment worker's
`Segment { .. }`): its tables' control bytes and values (`seeds`, `overlay`, `links`) and its
`Vec`s' headers (`events`, `fixups`, `pending`). -/
structure SegTables where
  events : VecHdr
  fixups : VecHdr
  pending : VecHdr
  seedCtrl : BitVec 64
  seeds : RawTable Cell
  overCtrl : BitVec 64
  over : RawTable Over
  linkCtrl : BitVec 64
  links : RawTable (List Nat)

/-- **A segment's `Vec`s keep their blocks below `2^63` bytes** (`RawVec`'s `isize::MAX` bound,
which `grow_one` asks): the events' (32 bytes an element), the fixups' (12) and the pending
counts' (8). -/
def SegTables.CapsOk (x : SegTables) : Prop :=
  32 * x.events.cap.toNat < 2 ^ 63 ∧ 12 * x.fixups.cap.toNat < 2 ^ 63 ∧
    8 * x.pending.cap.toNat < 2 ^ 63

/-- **The `Segment` at `a` holds `s`, but for its pages, g-power table, cache and pending counts'
values**: `events` (`Vec<Event>`, at `0`), `fixups` (`Vec<Fixup>`, at `24`), `pending`'s header (at
`48`), the seeds (at `88`), the overlay (at `120`), the links (at `152`), `own` (four `u32` at
`224`), `next` (at `240`), `used` (at `248`), `par_lo` (at `256`), `counts` (at `260`),
`abandoned` (a byte at `264`). -/
structure SegAt (d : DataMem) (a : BitVec 64) (x : SegTables) (s : Segment) : Prop where
  events : VecHdrAt d a x.events s.events.size
  event : ∀ i (hi : i < s.events.size),
    EventAt d (x.events.ptr + BitVec.ofNat 64 (32 * i)) s.events[i]
  fixups : VecHdrAt d (a + 24#64) x.fixups s.fixups.size
  fixup : ∀ i (hi : i < s.fixups.size),
    FixupAt d (x.fixups.ptr + BitVec.ofNat 64 (12 * i)) s.fixups[i]
  pending : VecHdrAt d (a + 48#64) x.pending s.pending.size
  seeds : CellTableAt d (a + 88#64) x.seedCtrl x.seeds (seedMap s.seeds)
  overlay : OverTableAt d (a + 120#64) x.overCtrl x.over s.overlay
  links : LinksAt d (a + 152#64) x.linkCtrl x.links s.links
  own : WordAt d (a + 224#64) 4 s.own.1.1 ∧ WordAt d (a + 228#64) 4 s.own.1.2 ∧
    WordAt d (a + 232#64) 4 s.own.2.1 ∧ WordAt d (a + 236#64) 4 s.own.2.2
  next : WordAt d (a + 240#64) 4 s.next.1 ∧ WordAt d (a + 244#64) 4 s.next.2
  used : WordAt d (a + 248#64) 8 s.used
  parLo : WordAt d (a + 256#64) 4 s.parLo
  counts : WordAt d (a + 260#64) 4 s.counts
  abandoned : WordAt d (a + 264#64) 1 (if s.abandoned then 1 else 0)

/-- A segment's output's bytes (`(Run, Segment, Vec<Lanes>)`). -/
def outBytes : Nat := 584

/-- The headers and tables of a segment's output: its run's streams' and counts' `Vec`s, the
streams' entries, the counts' number, its segment's tables, its Keccak steps' `Vec`. -/
structure OutHdrs where
  streams : VecHdr
  entries : Nat → BitVec 64 × Nat
  counts : VecHdr
  pcs : Nat
  seg : SegTables
  lanes : VecHdr

/-- **The output at `o` holds `g`**: the run at `0` (`RunAt`, rows aside), the segment at `288`
(`SegAt`), the Keccak steps' header at `560` (`Vec<[u64; 25]>`, 200-byte elements; their values
are `finish`'s). -/
structure OutAt (d : DataMem) (o : BitVec 64) (x : OutHdrs) (g : SegOut) : Prop where
  run : RunAt d o x.streams x.entries x.counts x.pcs g.1
  seg : SegAt d (o + 288#64) x.seg g.2.1
  lanes : VecHdrAt d (o + 560#64) x.lanes g.2.2.size

end

end ProverX64V3Clmul.Execute.SegRun
