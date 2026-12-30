module

public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Model.Execute.Emit
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.Plan

/-!
# What `walk::<Mem>`'s representation keeps abstract (x86-64)

`MemWalkKit`: the plan, the streams' entries and the rows in memory, with their frame laws.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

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

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- `walk::<Mem>`'s frame below the entry's RSP: six pushes, 2632 bytes of locals and its calls'
return slot. -/
abbrev walkFrame : Nat := 2688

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

end

end ProverX64V3Clmul.Execute.WalkMem
