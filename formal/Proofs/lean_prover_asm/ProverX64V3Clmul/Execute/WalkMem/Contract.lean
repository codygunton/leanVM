module

public import ProverX64V3Clmul.Execute.WalkMem.WalkIn
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.ErrIs
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.GPow
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverAsm.Model.Segments.SerialInv
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverAsm.Runtime.HashTable
public import ProverX64V3Clmul.Execute.WalkMem.RowCounts
public import ProverAsm.Model.Execute.Plan
public import ProverX64V3Clmul.Execute.WalkMem.InsMatch

/-!
# `walk::<Mem>`'s contract (x86-64)

`execute::walk::<Mem>` (`execute.rs:938`), ingested as `ProverX64V3Clmul.Execute.ExecuteMem`, is
the serial run's interpreter loop. `execute_once` (`execute.rs:820`) calls it once, with
`Stop::Never`. Its arguments: RDI the result (`Result<bool, ExecError>`, `walkResBytes`), RSI the
plan, RDX the `Mem`, RCX the `Run`, R8 the Keccak steps' `Vec<Lanes>`, R9 the `Stop`.

Its model is `ProverAsm.Model.Execute.walk`, the loop that `executeOnce` runs, over the
`GPow` model the hints' contracts use (`Hints.GPowAt`); the rows it pushes are `walkEmits`.

- `Mem` in memory: `SegRun.MemAt` (the page table, the links, `used`, `counts`), the g-power table
  at `48` (`GPowAt`, 648 bytes) and the unwritten reads' `Vec<u32>` at `24` (`MemReadsAt`), its
  blocks named by `MemHdrs` (`MemFullAt`).
- `Run`: `SegRun.RunAt` (registers, step count, streams, bytecode counts), its profile `None`
  (`-1` at `240`: `execute_once` runs without `DBG_PROF`), its `RowSet` at `48` (`RowSetAt`: the
  six `Rows<_>`' chunks, which an error frees).
- What it keeps abstract is a `MemWalkKit`: the plan (`Shared`, which gives its layout `PlanAt`),
  the streams' entries (`Entries`), and the rows' and the Keccak steps' contents (`Held`). Its laws
  are frame laws: each holds where memory agrees on what it reads.
- The jump tables (`JtAt`) and the module's constants (`HintsConsts`, `bounded_dlog`'s `TABLE`)
  are read-only data the precondition gives.

The postcondition bounds what the runtime comes to own by the live blocks it had: the walk frees
blocks (a grown `Vec`'s old one, a link list, on an error the run's taken parts), never a caller's
object.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan Stop ExecError walk walkEmits PlanWF)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (MemAt RunAt runBytes walkResBytes ErrAt ErrIs cellBytes pageCells
  linkBucket)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (RawTable)

@[expose] public section

/-- A `Mem`'s bytes. -/
def memBytes : Nat := 768

/-- `walk::<Mem>`'s frame below the entry's RSP: six pushes, 2632 bytes of locals and its calls'
return slot. -/
abbrev walkFrame : Nat := 2688

/-- A page's bytes. -/
abbrev pageBytes : Nat := cellBytes * pageCells

/-- **The `Stop` at `a` is `stop`** (`enum Stop`, a `u32` tag at `0`): `Never` `0`, `First` `1`,
`At` `2` with its pc and stream (`u32` at `4`, `8`) and its pops (at `16`). The walk's prologue
reads all 24 bytes whatever the tag. -/
def StopAtE (d : DataMem) (a : BitVec 64) : Stop → Prop
  | .never => WordAt d a 4 0 ∧ Mapped d a 24
  | .first => WordAt d a 4 1 ∧ Mapped d a 24
  | .at pc stream pops => WordAt d a 4 2 ∧ WordAt d (a + 4#64) 4 pc ∧
      WordAt d (a + 8#64) 4 stream ∧ WordAt d (a + 16#64) 8 pops

/-- **The unwritten reads at `a`**: the `Vec<u32>` `h` of the cells read before written. -/
def MemReadsAt (d : DataMem) (a : BitVec 64) (h : VecHdr) (rs : Array Nat) : Prop :=
  VecHdrAt d a h rs.size ∧ ∀ i (hi : i < rs.size), WordAt d (h.ptr + BitVec.ofNat 64 (4 * i)) 4 rs[i]

/-! ## The `Mem`'s blocks -/

/-- A `Mem`'s headers: the page table's `Vec` and the pages, the links' table (control bytes, the
raw table, the blocks of its `Vec<u32>`s), the unwritten reads' `Vec`, the g-power table's. -/
structure MemHdrs where
  pt : VecHdr
  pg : Nat → BitVec 64
  ctrl : BitVec 64
  t : RawTable (List Nat)
  lv : List Region
  rd : VecHdr
  gh : GPowHdr

/-- The `n` pages at `pg`. -/
def pageRegs (pg : Nat → BitVec 64) (n : Nat) : List Region :=
  (List.range n).map fun i ↦ (pg i, pageBytes)

/-- **The blocks a `Mem` `x` owns**: the page table's, the pages, the links' table and its
`Vec<u32>`s, the unwritten reads', the g-power table's. -/
def MemHdrs.blocks (h : MemHdrs) (x : Mem GPow) : List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ ProverAsm.Runtime.HashTable.block 32 h.ctrl h.t.mask ++
    h.lv ++ h.rd.block 4 ++ h.gh.blocks x.g

/-- **The `Mem` at `a` holds `x`, in the blocks `h`**: `MemAt` (pages, links, `used`, `counts`),
the g-power table at `48` (`GPowAt`, its invariant), the unwritten reads at `24`; and what the
callees need of it: the cells past the pages unwritten (a new page is zeroed); every link to a cell
below `used` (`linksLt`: `Mem::link` covers both ends first; `Mem::spread` stacks only such cells);
the links' table as hashbrown's generic table (`GenTableAt`: `growth_left`, the control bytes
16-aligned); the page table's and each link `Vec`'s block below `2^63` bytes; the links' `Vec`
blocks exactly `h.lv`, one per full bucket. `linksLt` bounds no linked cell: while the segments'
outputs merge, an own cell of one not yet merged may be linked past `used`, its links still in the
segment's map (`segments.rs:400` raises `used` before it moves them). -/
structure MemFullAt (d : DataMem) (a : BitVec 64) (h : MemHdrs) (x : Mem GPow) : Prop where
  mem : MemAt d a h.pt h.pg h.ctrl h.t x
  gpow : GPowAt d (a + 48#64) h.gh x.g
  inv : x.g.Inv
  reads : MemReadsAt d (a + 24#64) h.rd x.unwrittenReads
  fresh : ∀ c, pageCells * x.pages ≤ c → x.cells c = ProverAsm.Model.Execute.Cell.unwritten
  linksLt : ∀ c, ∀ p ∈ x.links c, p < x.used
  linksGen : SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
    ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d (a + 696#64) h.ctrl h.t
  ptCap : 8 * h.pt.cap.toNat < 2 ^ 63
  linkVecs : ∃ lvh : Nat → VecHdr, h.lv = linkBlocks h.t lvh ∧
    ∀ i ≤ h.t.mask, (h.t.ctrl i).toNat < 0x80 →
      VecHdrAt d (linkBucket h.ctrl i + 8#64) (lvh i) (h.t.val i).length ∧
        4 * (lvh i).cap.toNat < 2 ^ 63
  /-- The page table's buffer is not at address `0` and is 8-byte aligned (`Vec::new`'s dangling `8`, or `Mem::grow`'s). -/
  ptForm : h.pt.ptr ≠ 0 ∧ h.pt.ptr.toNat % 8 = 0

/-- **The buffers of the bytecode counts and of the Keccak steps lie as the build reads them**: not at address `0`; the counts
(`u32`s) 4-byte aligned, the steps (`u64`s) 8-byte aligned (the allocator's, or `Vec::new`'s dangling pointer). -/
def VecsForm (hc hk : VecHdr) : Prop :=
  (hc.ptr ≠ 0 ∧ hc.ptr.toNat % 4 = 0) ∧ hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0

/-! ## The kit -/

/-- **What `walk::<Mem>`'s representation keeps abstract**, with its frame laws:

- `Shared d pl plan prog ph`: the plan at `pl` is `plan`, its program `prog`, its layout `ph`,
  reading only `reads`; it gives the layout (`PlanAt`, each hint's and op's fields `hintFields`,
  `opFields`) and the program's sites (`SitesAt`, which `ExecError::new` reads); each hint's 40
  bytes and stream index, what its fields point to (`hintRefs`), each op's 48, each `at` entry's 4
  and each list's first 28 (its hints' pointer and length, first stream, mark), and the
  program's ops' pointer and length (its words `8` and `16`), are among `reads`; the program
  is shorter than `MAX_INDEX - 2` (`shared_size`: a `pc + 2` the walk's `g_grow` and the `Pc`
  operand's `GPow::note` take is an index the table covers, as the model's `walk` assumes);
- `Entries d e st`: the entries' slice `e` of a stream holds `st`'s entries, reading only `reads`
  and not the cursor;
- `Held d rw la es ks hb`: the `RowSet` at `rw` holds the rows of the steps `es`, the `Vec<Lanes>`
  at `la` the Keccak steps `ks`, in the blocks `hb`; it reads only the `RowSet`'s 192 bytes, the
  `Vec`'s 24 and `hb`, and moves with the `RowSet`'s bytes (`walk` takes the rows into its frame and
  puts them back); Keccak lanes appended (`LanesAppended`) extend it with the `RowSet`'s bytes
  and the other blocks kept (`held_lanes_append`), and steps' rows appended (`RowsAppended`, each row's
  counts from the steps before it) with the `Vec`'s bytes and the other blocks kept, where the
  `RowSet`'s bytes and its blocks are apart before and after (`held_append`). A step pushes one row and
  at most one lane state (`held_rows`, `held_lanes`, `WalkMem/RowsAppend.lean`); `segments::finish`
  appends a dispatch's (`RowSet::append`). -/
structure MemWalkKit where
  Shared : DataMem → BitVec 64 → Plan → LeanIsaProgram → PlanHdr → Prop
  Entries : DataMem → BitVec 64 × Nat → ProverAsm.Model.Execute.Stream → Prop
  reads : BitVec 64 → Prop
  shared_frame : ∀ d d' pl plan prog ph, Shared d pl plan prog ph →
    (∀ p, reads p → d'.get? p = d.get? p) → Shared d' pl plan prog ph
  shared_plan : ∀ d pl plan prog ph, Shared d pl plan prog ph → PlanAt hintFields opFields d pl ph plan
  shared_sites : ∀ d pl plan prog ph, Shared d pl plan prog ph → SegWalk.SitesAt d ph.program
  /-- The program's sites' bytes (`sitesFoot`), the program's read-only data, are among `reads`, as
  `SegWalkPre.sites` puts them among `walk::<Segment>`'s; `ExecError::new` reads them. -/
  shared_sitesReads : ∀ d pl plan prog ph, Shared d pl plan prog ph →
    ∀ q, SegWalk.sitesFoot d ph.program q → reads q
  shared_hints : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ pc l, plan.lists pc = some l →
    ∀ i < l.hints.length, NoWrap (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i)) 40 ∧
      ∀ j < 40, reads (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j)
  shared_sids : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ pc l, plan.lists pc = some l →
    ∀ i < l.hints.length,
      NoWrap (ph.streams + BitVec.ofNat 64 (4 * (ph.lfirst (ph.atv pc - 1) + i))) 4 ∧ ∀ j < 4,
        reads (ph.streams + BitVec.ofNat 64 (4 * (ph.lfirst (ph.atv pc - 1) + i)) + BitVec.ofNat 64 j)
  shared_refs : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ pc l, plan.lists pc = some l →
    ∀ i (hi : i < l.hints.length) p,
      hintRefs d (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i)) l.hints[i].1 p → reads p
  shared_ops : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ i < plan.prog.size,
    NoWrap (ph.ops + BitVec.ofNat 64 (48 * i)) 48 ∧
      ∀ j < 48, reads (ph.ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 j)
  shared_at : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ pc < plan.prog.size,
    NoWrap (ph.atp + BitVec.ofNat 64 (4 * pc)) 4 ∧
      ∀ j < 4, reads (ph.atp + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 j)
  shared_lists : ∀ d pl plan prog ph, Shared d pl plan prog ph → ∀ i < ph.nLists,
    NoWrap (ph.lists + BitVec.ofNat 64 (32 * i)) 28 ∧
      ∀ j < 28, reads (ph.lists + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j)
  shared_prog : ∀ d pl plan prog ph, Shared d pl plan prog ph →
    NoWrap (ph.program + 8#64) 16 ∧ ∀ j < 16, reads (ph.program + 8#64 + BitVec.ofNat 64 j)
  shared_size : ∀ d pl plan prog ph, Shared d pl plan prog ph →
    plan.prog.size + 2 < ProverAsm.Model.Hints.maxIndex
  /-- The plan's words `8` to `80` (the slices' pointers and lengths, the program), which the
  prologue reads, are among `reads` and do not wrap. -/
  shared_hdr : ∀ d pl plan prog ph, Shared d pl plan prog ph →
    NoWrap (pl + 8#64) 72 ∧ ∀ j < 72, reads (pl + 8#64 + BitVec.ofNat 64 j)
  entries_frame : ∀ d d' e st, Entries d e st → (∀ p, reads p → d'.get? p = d.get? p) →
    Entries d' e st
  entries_next : ∀ d e st k, Entries d e st → Entries d e { st with next := k }
  /-- A stream's entry `j` is a `Vec<F192>` at `24 j` into the entries' slice, as `Stream::pop`
  reads it. -/
  entries_vec : ∀ d e st es, Entries d e st → st.entries = some es → ∀ j (hj : j < es.size),
    SegWalk.EntryVecAt reads d (e.1 + BitVec.ofNat 64 (24 * j)) es[j]
  Held : DataMem → BitVec 64 → BitVec 64 → List ProverAsm.Model.Trace.Emit →
    Array KeccakState → List Region → Prop
  held_move : ∀ d d' rw rw' la es ks hb, Held d rw la es ks hb →
    (∀ i < 192, d'.get? (rw' + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i)) →
    (∀ p, InRange la 24 p ∨ InRegions hb p → d'.get? p = d.get? p) → Held d' rw' la es ks hb
  held_lanes_append : ∀ d d' rw la es ks new rb hk hk', Held d rw la es ks (rb ++ hk.block lanesBytes) →
    LanesAppended d d' la hk hk' ks new →
    (∀ i < 192, d'.get? (rw + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i)) →
    (∀ p, InRegions rb p → d'.get? p = d.get? p) →
    Held d' rw la es (ks ++ new) (rb ++ hk'.block lanesBytes)
  held_append : ∀ d d' rw la es es' ks rh rh' hb, Held d rw la es ks (rowSetBlocks rh ++ hb) →
    RowsAppended d d' rw rh rh' es es' → Disjoint ((rw, 192) :: rowSetBlocks rh) →
    Disjoint ((rw, 192) :: rowSetBlocks rh') →
    (∀ p, InRange la 24 p ∨ InRegions hb p → d'.get? p = d.get? p) →
    Held d' rw la (es ++ es') ks (rowSetBlocks rh' ++ hb)

/-- **The objects at `ma`, `ra`, `la` hold the walk's state `x`**, owning the blocks `bl`: the `Mem`
(`MemFullAt`, blocks `hm`), the `Run` (`RunAt`, its streams' entries `Entries` and names on the
shared reads, `SegWalk.StreamNameIn`, its profile `None`, the `RowSet` at `48` of the shape `rh`),
the `Vec<Lanes>` (`hk`), the steps `es` (`Held`); the rows' chunks and the counts' and the steps' buffers as the build reads them (`RowSetForm`, `VecsForm`); `bl` the `Mem`'s, the streams', the bytecode
counts', the rows' and the `Vec`'s blocks. -/
structure ObjsAt (K : MemWalkKit) (d : DataMem) (ma ra la : BitVec 64)
    (x : Mem GPow × Run × Array KeccakState) (es : List ProverAsm.Model.Trace.Emit)
    (bl : List Region) : Prop where
  objs : ∃ (hm : MemHdrs) (hs : VecHdr) (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat)
      (rh : List RowsHdr) (hk : VecHdr),
    MemFullAt d ma hm x.1 ∧ RunAt d ra hs ent hc pcs x.2.1 ∧
    (∀ i (hi : i < x.2.1.streams.size), K.Entries d (ent i) x.2.1.streams[i] ∧
      SegWalk.StreamNameIn K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i))) ∧
    WordAt d (ra + 240#64) 8 (2 ^ 64 - 1) ∧ RowSetAt d (ra + 48#64) rh ∧
    VecHdrAt d la hk x.2.2.size ∧
    K.Held d (ra + 48#64) la es x.2.2 (rowSetBlocks rh ++ hk.block lanesBytes) ∧
    bl = hm.blocks x.1 ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes ∧
    RowSetForm rh ∧ VecsForm hc hk

/-- **The objects' streams' names**: stream `i`'s `&str` on the shared reads, for the streams' `Vec`
`hs` at the `Run`. -/
theorem ObjsAt.names {K : MemWalkKit} {d : DataMem} {ma ra la : BitVec 64}
    {x : Mem GPow × Run × Array KeccakState} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (h : ObjsAt K d ma ra la x es bl) {hs : VecHdr} {len : Nat}
    (hv : VecHdrAt d ra hs len) :
    ∀ i < x.2.1.streams.size,
      SegWalk.StreamNameIn K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i)) := by
  obtain ⟨_, hs', _, _, _, _, _, -, hR, hE, -⟩ := h
  have e : hs.ptr = hs'.ptr := BitVec.eq_of_toNat_eq (hv.2.1.2.symm.trans hR.streams.2.1.2)
  intro i hi
  rw [e]
  exact (hE i hi).2

/-- **The `Run` at `ra` with its parts taken**: empty streams and bytecode counts (`Vec`s of
capacity `0`, dangling pointers `8` and `4`), an empty `RowSet`, the profile `None`: what the walk
leaves there while it runs, and after an error. -/
def RunTaken (d : DataMem) (ra : BitVec 64) : Prop :=
  VecHdrAt d ra ⟨0, 8⟩ 0 ∧ VecHdrAt d (ra + 24#64) ⟨0, 4⟩ 0 ∧
    RowSetAt d (ra + 48#64) (List.replicate 6 ⟨⟨0, 8⟩, []⟩) ∧
    (∀ j < 6, WordAt d (ra + BitVec.ofNat 64 (72 + 32 * j)) 8 0) ∧
    WordAt d (ra + 240#64) 8 (2 ^ 64 - 1)

/-! ## The jump tables -/

/-- The jump tables' labels, in the ingested code: the hints' (`.LJTI484_0`, 16 entries), the
`Alloc*` hints' (`.LJTI484_1`, 4) and the ops' (`.LJTI484_2`, 6). -/
def jtLabel : Nat → Label
  | 0 => ".LJTI484_0"
  | 1 => ".LJTI484_1"
  | _ => ".LJTI484_2"

/-- The tables' sizes. -/
def jtSize : Nat → Nat
  | 0 => 16
  | 1 => 4
  | _ => 6

/-- The targets, directive indices of `ExecuteMem.code`: table `t`'s entry `j` jumps to
`jtTarget t j` (`.LBB484_50`, `.LBB484_28`…, as `.LJTI484_<t>` lists them). -/
def jtTarget : Nat → Nat → Nat
  | 0, j => [374, 270, 270, 270, 270, 779, 928, 628, 1086, 484, 1055, 343, 446, 893, 312, 534].getD j 0
  | 1, j => [278, 2450, 517, 597].getD j 0
  | _, j => [3290, 3290, 3490, 3387, 3590, 3497].getD j 0

/-- **The jump tables in `d`**, the code placed at `k`: table `t`'s entry `j`, the `i32` at its
label plus `4 j`, is its target's offset from the table; each table data memory not wrapping
around. -/
def JtAt [Host] (d : DataMem) (k : Nat) : Prop :=
  ∀ t < 3, Mapped d (addrOf (jtLabel t)) (4 * jtSize t) ∧ NoWrap (addrOf (jtLabel t)) (4 * jtSize t) ∧
    ∀ j < jtSize t, ∃ v : BitVec 32, WordAt d (addrOf (jtLabel t) + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
      addrOf (jtLabel t) + v.signExtend 64 = (Host.addrOf (k + jtTarget t j)).toBitVec

/-- The hints' names' tables (`m.hint(Some(..))`'s string slices, by the hint's tag): the lengths'
bytes and the pointers' `i32` offsets. -/
def hintNamesLabel : Label :=
  ".Lswitch.table._RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB2_3MemEB6_"

def hintNamesRelLabel : Label :=
  ".Lswitch.table._RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB2_3MemEB6_.717.rel"

/-- The inlined `F64` product's lookups in the walk: `.LCPI484_1` (`G_SPILL`'s 16 bytes,
`Field.Inv.spillBytes`) and `.LCPI484_0`. -/
def lcpi0Label : Label := ".LCPI484_0"

def lcpi1Label : Label := ".LCPI484_1"

/-- `.LCPI484_0`'s bytes. -/
def lcpi0Bytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- `Mem::link`'s constant pool, `.LCPI505_0` (`.zero 8; .quad -1`), its `vmovdqa` of the links'
`growth_left` and `items`. -/
def memLinkPoolLabel : Label := ".LCPI505_0"

/-- The constant pools `Mem::link` and the links' `reserve_rehash` it calls read. -/
def memLinkPools : List (Label × List UInt8) :=
  [(memLinkPoolLabel, SegWalk.poolBytes),
    (ProverAsm.Runtime.HashTable.linksPoolLabel,
      List.replicate 16 ProverAsm.Runtime.HashTable.ctrlDeleted)]

/-- The read-only data the walk reads besides the plan: the jump tables, the hints' names' tables,
the product's lookups, `Mem::link`'s pools (`memLinkPools`), the Keccak handler's tables
(`keccakRoLabels`). -/
def roData [Kraken.Labels] : List Region :=
  (List.range 3).map (fun t ↦ (addrOf (jtLabel t), 4 * jtSize t)) ++
    [(addrOf hintNamesLabel, 16), (addrOf hintNamesRelLabel, 64), (addrOf lcpi0Label, 16),
      (addrOf lcpi1Label, 16), (addrOf memLinkPoolLabel, 16),
      (addrOf ProverAsm.Runtime.HashTable.linksPoolLabel, 16)] ++ keccakRoLabels.map fun q ↦ (addrOf q.1, q.2)

/-- **The walk's own read-only data's bytes**: the product's lookups (16-aligned), the Keccak
handler's tables and `Mem::link`'s pools. -/
def WalkConsts [Kraken.Labels] (d : DataMem) : Prop :=
  BytesAt d (addrOf lcpi1Label) Field.Inv.spillBytes ∧ (addrOf lcpi1Label).toNat % 16 = 0 ∧
    BytesAt d (addrOf lcpi0Label) lcpi0Bytes ∧ (addrOf lcpi0Label).toNat % 16 = 0 ∧ KeccakConsts d ∧
    ProverAsm.Runtime.HashTable.PoolsAt d memLinkPools

/-- **The links' table's static empty group**, where the table is empty (`mask = 0`, its control
pointer at `696`): hashbrown's 16 `EMPTY` bytes, read-only data the runtime does not own, apart from
its GOT slots and from the regions `rs`; the pointer is the group's label. -/
def EmptyGroupOk [Kraken.Labels] (σ : RtState) (d : DataMem) (ma : BitVec 64) (rs : List Region) :
    Prop :=
  ∀ ctrl : BitVec 64, WordAt d (ma + 696#64) 8 ctrl.toNat → WordAt d (ma + 704#64) 8 0 →
    NoWrap ctrl 16 ∧ BytesAt d ctrl (List.replicate 16 0xFF) ∧ NotOwned σ [(ctrl, 16)] ∧
    (GotApart ctrl 16 ∧ ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧ ∀ r ∈ rs, Apart ctrl 16 r.1 r.2

/-- **The access counts in range**: no cell's count passes `counts`, which is at most `30` a step
(a step counts at most 30 accesses), and no pc ran more often than the steps: with
`steps ≤ MAX_STEPS` every count fits the code's `u32`. -/
def CountsIn (x : Mem GPow) (r : Run) : Prop :=
  x.CountsLe ∧ x.counts ≤ 30 * r.steps ∧ ∀ i, r.bytecodeCount i ≤ r.steps

/-- **What the loop carries of the model's `Mem`**: the access counts in range (`CountsIn`), and
nothing past `used` (`Mem.Clean`: every cell at or past `used` unwritten, so its word `0`, as
`KECCAK`'s row reads it). An op handler proves `CountsIn`; `Clean` follows from the model's op
(`runOp_clean`). -/
def CountsOk (x : Mem GPow) (r : Run) : Prop := CountsIn x r ∧ x.Clean

/-- The module's read-only constants the hints' callees read: each lookup's 16 bytes, `FROBENIUS`'
6144, the closure's vtable word, `Once::call`'s GOT slot (`errnoSlot`). -/
def constRegs [Kraken.Labels] : List Region :=
  lookupLabels.map (fun l ↦ (addrOf l, 16)) ++
    [(addrOf Field.Inv.frobLabel, 6144), (addrOf vtableLabel + 32#64, 8), (errnoSlot, 8)]

/-- The regions a walk from `m` writes: the result, its objects and their blocks. -/
def WalkW (m : MachineData) (bl : List Region) (p : BitVec 64) : Prop :=
  InRegions ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl) p

/-- **`walk::<Mem>`'s precondition**, the runtime at `σ` with `S` bytes of stack for its callees:
RDI the result's bytes, RSI the plan (`Shared`, program `prog`, its hints `PlanWF`), RDX, RCX, R8 the objects
(`ObjsAt`, owning the live blocks `bl`), R9 the stop; the module's constants (as the hints' callees
ask them), `bounded_dlog`'s table (`tb` its blocks once built), the jump tables; what the walk writes (`WalkW`) is data
memory apart from the stack, the runtime's memory, its GOT slots, the shared reads, the read-only
data, `TABLE` and its blocks and the other live blocks, the objects and blocks pairwise apart. -/
structure WalkMemPre [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (x : Mem GPow × Run × Array KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region) (tb : Option GPowHdr)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + walkFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  stop : StopAtE m.dmem (reg m .r9) stop
  shared : ∃ ph, K.Shared m.dmem (reg m .rsi) plan prog ph ∧
    WordAt m.dmem (reg m .rdx + 728#64) 8 ph.program.toNat
  planWF : PlanWF plan
  ins : InsMatch plan prog
  readsOk : ∀ p, K.reads p → (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧
    ¬ scratchRet m (S + walkFrame) p ∧ ¬ TableMem tb p
  counts : CountsOk x.1 x.2.1
  empty : EmptyGroupOk σ m.dmem (reg m .rdx) ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes),
    (reg m .rcx, runBytes), (reg m .r8, 24), (rspOf m - BitVec.ofNat 64 (S + walkFrame),
      S + walkFrame + 8)] ++ bl) ∧ ∀ ctrl : BitVec 64, WordAt m.dmem (reg m .rdx + 696#64) 8 ctrl.toNat →
    WordAt m.dmem (reg m .rdx + 704#64) 8 0 → OffTable tb [(ctrl, 16)]
  objs : ObjsAt K m.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) x es bl
  live : BlocksLive σ m.dmem bl
  disj : Disjoint ([(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes),
    (reg m .r8, 24)] ++ bl)
  res : Mapped m.dmem (reg m .rdi) walkResBytes
  jt : ∀ k, Placed ExecuteMem.code k → JtAt m.dmem k
  wconsts : WalkConsts m.dmem
  roTable : OffTable tb roData
  constsTable : OffTable tb constRegs
  ro : ∀ r ∈ roData, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) ∧
    ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)
  /-- The stop's 24 bytes: data memory, not wrapping, none of what the walk writes or its stack. -/
  stopOk : Mapped m.dmem (reg m .r9) 24 ∧ NoWrap (reg m .r9) 24 ∧
    ∀ p, InRange (reg m .r9) 24 p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + walkFrame) p
  /-- The `Mem`'s, the `Run`'s and the `Vec<Lanes>`' bytes are data memory. -/
  objsMapped : Mapped m.dmem (reg m .rdx) memBytes ∧ Mapped m.dmem (reg m .rcx) runBytes ∧
    Mapped m.dmem (reg m .r8) 24
  /-- The bytecode counts (the `Run`'s `Vec` at `24`, its length at `40`), one per op. -/
  countsLen : WordAt m.dmem (reg m .rcx + 40#64) 8 plan.prog.size
  /-- The run has the plan's streams, so that the plan's marks and hints' stream numbers
  (`PlanWF.streams`) are in range. -/
  streamsLen : plan.streams.size ≤ x.2.1.streams.size
  /-- `fp` below `MAX_CELLS`: with `K.shared_size`, `g_grow(max(pc + 2, fp))` is below `MAX_INDEX`. -/
  fpLt : x.2.1.fp < ProverAsm.Model.Execute.maxCells
  /-- The blocks are not empty. -/
  pos : ∀ b ∈ bl, 0 < b.2
  consts : HintsConsts σ m (S + walkFrame) ∧ VtableAt m.dmem ∧ VtableOffStack σ m (S + walkFrame) ∧
    ConstsOffTable
  /-- The cells' access counts and the pcs' execution counts are the steps `es`' (`esCnt`, `esBc`):
  the rows' counts `Held`'s pushes take. -/
  cnts : x.1.cnt = esCnt es ∧ x.2.1.bytecodeCount = esBc es
  table : DlogTableAt σ m.dmem tb ∧ TableOffStack m (S + walkFrame) ∧
    TableBlocksOffStack tb m (S + walkFrame)
  wOk : ∀ p, WalkW m bl p → ¬ σ.own p ∧ ¬ scratchRet m (S + walkFrame) p ∧ ¬ K.reads p ∧
    (∀ b ∈ σ.live, b ∉ bl → ¬ InRange b.1 b.2 p) ∧ ¬ TableMem tb p ∧
    (∀ r ∈ roData, ¬ InRange r.1 r.2 p) ∧ (∀ l ∈ lookupLabels, ¬ InRange (addrOf l) 16 p) ∧
    ¬ InRange (addrOf Field.Inv.frobLabel) 6144 p ∧ ¬ InRange (addrOf vtableLabel + 32#64) 8 p ∧ ¬ InRange errnoSlot 8 p
  wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ WalkW m bl (gotAddr l + BitVec.ofNat 64 i)
  /-- The strings `ExecError::new` reads (`ErrConstsAt`): off `TABLE`, none of what the walk writes
  or the shared reads. -/
  errConsts : ErrConstsAt σ m (S + walkFrame) ∧ OffTable tb errConstRegions ∧
    ∀ p, InRegions errConstRegions p → ¬ WalkW m bl p ∧ ¬ K.reads p

/-- **An empty links' table was empty before, at the same static group**: the `Mem` at `ma`, from memory
`d` to `d'`; so what the caller knows of the group (`EmptyGroupOk`) still concerns it after. -/
def LinksKept (ma : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ ctrl : BitVec 64, WordAt d' (ma + 696#64) 8 ctrl.toNat → WordAt d' (ma + 704#64) 8 0 →
    WordAt d (ma + 696#64) 8 ctrl.toNat ∧ WordAt d (ma + 704#64) 8 0

/-- **The `Mem` at `ma` keeps its program pointer** (at `728`) from memory `d` to `d'`. -/
def ProgKept (ma : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ v, WordAt d (ma + 728#64) 8 v → WordAt d' (ma + 728#64) 8 v

/-- **`walk::<Mem>`'s return**, all but the hole: the model's `walk` from `x` to `stop` ends in `r`; the runtime
goes to `σ'`, memory changing only in what the walk writes and `TABLE`'s memory, all of it but the
runtime's own and `bl` still mapped, and it comes to
own only blocks of `bl` (the ones the walk freed); the live blocks `bl` swapped for `bl'` and the
error's `eb`, each new one handed out (or `TABLE`'s, which a hint may build: `TABLE` goes from its
state `tb` at the entry to `tb'`, its new blocks `tn`, none empty, as a next call's precondition
asks); the returned blocks pairwise apart. On `Ok(b)` (`-1`, then
`b`) the objects hold the state `y` the model ends in, with the steps `walkEmits` appended, owning
`bl'`, the links' table empty only if it was, at the same group (`LinksKept`), the program pointer
kept (`ProgKept`), the bytecode counts as many as the program's ops, the counts in range
(`CountsOk`) and the steps'; on an error (`ErrAt`, owning `eb`; the
model's, `ErrIs`) the walk has freed the run's taken parts (`RunTaken`), the links' table is empty
only if it was, at the same group (`LinksKept`), and `bl'` are the blocks of the `Mem` and of the `Vec<Lanes>`, which the caller drops. -/
def WalkMemRet [Kraken.Labels] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (x : Mem GPow × Run × Array KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region)
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (bl' eb tn : List Region) (tb' : Option GPowHdr),
    RtPostRel rt (S + walkFrame) σ σ' (fun p ↦ WalkW m bl p ∨ TableMem tb' p) (InRegions bl) m m' ∧ m'.df = false ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p) ∧
    LiveSwap σ σ' bl (bl' ++ eb ++ tn) ∧ Disjoint (bl' ++ eb ++ tn) ∧
    (∀ b ∈ bl' ++ eb ++ tn, b ∈ bl ∨ Handed (S + walkFrame) σ σ' (InRegions bl) m m' b.1 b.2) ∧
    (∀ tb, DlogTableAt σ m.dmem tb → DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
      tn = tableNew tb tb' ∧ ∀ hb, tb' = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    (match (walk plan stop x.2.2 x.1 x.2.1 : Except ExecError (Bool × Mem GPow × Run × Array KeccakState)) with
      | .ok (b, m1, r1, ks1) => eb = [] ∧
          ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) (m1, r1, ks1)
            (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1) bl' ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧
          WordAt m'.dmem (reg m .rdi + 8#64) 1 (if b then 1 else 0) ∧
          LinksKept (reg m .rdx) m.dmem m'.dmem ∧ ProgKept (reg m .rdx) m.dmem m'.dmem ∧
          WordAt m'.dmem (reg m .rcx + 40#64) 8 plan.prog.size ∧ CountsOk m1 r1 ∧
          m1.cnt = esCnt (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1) ∧
          r1.bytecodeCount = esBc (es ++ walkEmits plan prog stop x.2.2 x.1 x.2.1)
      | .error e => ErrAt m'.dmem (reg m .rdi) eb ∧ ErrIs m'.dmem (reg m .rdi) e ∧
          RunTaken m'.dmem (reg m .rcx) ∧ LinksKept (reg m .rdx) m.dmem m'.dmem ∧
          ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
            MemFullAt m'.dmem (reg m .rdx) hm y ∧ VecHdrAt m'.dmem (reg m .r8) hk n ∧
            bl' = hm.blocks y ++ hk.block lanesBytes)

/-- **`walk::<Mem>`'s postcondition**: its return (`WalkMemRet`), the hole left alone (`HoleKept`). -/
def WalkMemPost [Kraken.Labels] (K : MemWalkKit) (rt : Runtime) (S : Nat) (σ : RtState)
    (plan : Plan) (prog : LeanIsaProgram) (x : Mem GPow × Run × Array KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (stop : Stop) (bl : List Region)
    (m m' : MachineData) : Prop :=
  WalkMemRet K rt S σ plan prog x es stop bl m m' ∧ HoleKept m m'

/-- **The contract of `walk::<Mem>` without the hole**, at its entry: what the loop's proof gives at
one runtime `rt`; its stops are failed allocations, or any stop where the model's walk fails. `HolePost.lean` has `WalkMemSpec` from it at the runtimes `rt.holed H`. -/
def WalkMemRetSpec [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    ProverX64V3Clmul.Runtime.SpecOrFail (Kraken.label! ExecuteMem.entryLabel)
      (WalkMemPre K rt S σ plan prog x es stop bl tb) (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e)
      (WalkMemRet K rt S σ plan prog x es stop bl)

/-- **The contract of `walk::<Mem>`**, at its entry. -/
def WalkMemSpec [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    ProverX64V3Clmul.Runtime.SpecOrFail (Kraken.label! ExecuteMem.entryLabel)
      (WalkMemPre K rt S σ plan prog x es stop bl tb) (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e)
      (WalkMemPost K rt S σ plan prog x es stop bl)

end

end ProverX64V3Clmul.Execute.WalkMem
