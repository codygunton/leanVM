module

public import ProverX64V3Clmul.Execute.WalkMem.BareKit

/-!
# The walk's kit at fixed shared reads

`walk::<Mem>` and `segments::run` take a `MemWalkKit`: what the plan, the streams' entries and the
rows are in memory, with their frame laws. `fixedKit R H` is the kit whose shared reads are `R`:

- `Shared`: the plan's facts (`PlanShared`: the layout, the sites, the reads each lies in) in every
  memory that agrees on `R`, so its frame law holds by construction;
- `Entries`: a stream's entries' `Vec<F192>`s (`EntryVecAt` on `R`), likewise;
- `Held`: the rows' and the Keccak steps' contents, from `H` (`HeldLaws`), which reads none of `R`.

`execute_once` instantiates it with the bytes of `ExecOnce.eoReads`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Plan)

@[expose] public section

/-- **The rows' and the Keccak steps' half of a walk's kit**: `MemWalkKit.Held` with its laws. -/
structure HeldLaws where
  Held : DataMem → BitVec 64 → BitVec 64 → List ProverAsm.Model.Trace.Emit →
    Array KeccakState → List Region → Prop
  move : ∀ d d' rw rw' la es ks hb, Held d rw la es ks hb →
    (∀ i < 192, d'.get? (rw' + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i)) →
    (∀ p, InRange la 24 p ∨ InRegions hb p → d'.get? p = d.get? p) → Held d' rw' la es ks hb
  lanes : ∀ d d' rw la es ks new rb hk hk', Held d rw la es ks (rb ++ hk.block lanesBytes) →
    LanesAppended d d' la hk hk' ks new →
    (∀ i < 192, d'.get? (rw + BitVec.ofNat 64 i) = d.get? (rw + BitVec.ofNat 64 i)) →
    (∀ p, InRegions rb p → d'.get? p = d.get? p) →
    Held d' rw la es (ks ++ new) (rb ++ hk'.block lanesBytes)
  rows : ∀ d d' rw la es es' ks rh rh' hb, Held d rw la es ks (rowSetBlocks rh ++ hb) →
    RowsAppended d d' rw rh rh' es es' → Disjoint ((rw, 192) :: rowSetBlocks rh) →
    Disjoint ((rw, 192) :: rowSetBlocks rh') →
    (∀ p, InRange la 24 p ∨ InRegions hb p → d'.get? p = d.get? p) →
    Held d' rw la (es ++ es') ks (rowSetBlocks rh' ++ hb)

/-- **The plan at `pl` is `plan`**, its layout `ph`, every byte the walk reads of it among `R`
(`MemWalkKit.Shared`'s laws, at one memory). -/
structure PlanShared (R : BitVec 64 → Prop) (d : DataMem) (pl : BitVec 64) (plan : Plan)
    (ph : PlanHdr) : Prop where
  layout : PlanAt hintFields opFields d pl ph plan
  sites : SegWalk.SitesAt d ph.program
  sitesReads : ∀ q, SegWalk.sitesFoot d ph.program q → R q
  bare : BareAt d ph.program
  hints : ∀ pc l, plan.lists pc = some l →
    ∀ i < l.hints.length, NoWrap (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i)) 40 ∧
      ∀ j < 40, R (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j)
  sids : ∀ pc l, plan.lists pc = some l → ∀ i < l.hints.length,
    NoWrap (ph.streams + BitVec.ofNat 64 (4 * (ph.lfirst (ph.atv pc - 1) + i))) 4 ∧ ∀ j < 4,
      R (ph.streams + BitVec.ofNat 64 (4 * (ph.lfirst (ph.atv pc - 1) + i)) + BitVec.ofNat 64 j)
  refs : ∀ pc l, plan.lists pc = some l → ∀ i (hi : i < l.hints.length) p,
    hintRefs d (ph.lhp (ph.atv pc - 1) + BitVec.ofNat 64 (40 * i)) l.hints[i].1 p → R p
  ops : ∀ i < plan.prog.size, NoWrap (ph.ops + BitVec.ofNat 64 (48 * i)) 48 ∧
    ∀ j < 48, R (ph.ops + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 j)
  ats : ∀ pc < plan.prog.size, NoWrap (ph.atp + BitVec.ofNat 64 (4 * pc)) 4 ∧
    ∀ j < 4, R (ph.atp + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 j)
  lists : ∀ i < ph.nLists, NoWrap (ph.lists + BitVec.ofNat 64 (32 * i)) 28 ∧
    ∀ j < 28, R (ph.lists + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j)
  prog : NoWrap (ph.program + 8#64) 16 ∧ ∀ j < 16, R (ph.program + 8#64 + BitVec.ofNat 64 j)
  size : plan.prog.size + 2 < ProverAsm.Model.Hints.maxIndex
  hdr : NoWrap (pl + 8#64) 72 ∧ ∀ j < 72, R (pl + 8#64 + BitVec.ofNat 64 j)

/-- **The walk's kit whose shared reads are `R`**, its rows' half `H`. -/
def fixedKit (R : BitVec 64 → Prop) (H : HeldLaws) : MemWalkKit where
  Shared d pl plan _ ph := ∀ d' : DataMem, (∀ p, R p → d'.get? p = d.get? p) →
    PlanShared R d' pl plan ph
  Entries d e st := ∀ d' : DataMem, (∀ p, R p → d'.get? p = d.get? p) →
    ∀ es, st.entries = some es → ∀ j (hj : j < es.size),
      SegWalk.EntryVecAt R d' (e.1 + BitVec.ofNat 64 (24 * j)) es[j]
  reads := R
  shared_frame _ _ _ _ _ _ h hag d'' hag' := h d'' fun p hp ↦ (hag' p hp).trans (hag p hp)
  shared_plan d _ _ _ _ h := (h d fun _ _ ↦ rfl).layout
  shared_sites d _ _ _ _ h := (h d fun _ _ ↦ rfl).sites
  shared_sitesReads d _ _ _ _ h := (h d fun _ _ ↦ rfl).sitesReads
  shared_hints d _ _ _ _ h := (h d fun _ _ ↦ rfl).hints
  shared_sids d _ _ _ _ h := (h d fun _ _ ↦ rfl).sids
  shared_refs d _ _ _ _ h := (h d fun _ _ ↦ rfl).refs
  shared_ops d _ _ _ _ h := (h d fun _ _ ↦ rfl).ops
  shared_at d _ _ _ _ h := (h d fun _ _ ↦ rfl).ats
  shared_lists d _ _ _ _ h := (h d fun _ _ ↦ rfl).lists
  shared_prog d _ _ _ _ h := (h d fun _ _ ↦ rfl).prog
  shared_size d _ _ _ _ h := (h d fun _ _ ↦ rfl).size
  shared_hdr d _ _ _ _ h := (h d fun _ _ ↦ rfl).hdr
  entries_frame _ _ _ _ h hag d'' hag' := h d'' fun p hp ↦ (hag' p hp).trans (hag p hp)
  entries_next _ _ _ _ h := h
  entries_vec d _ _ es h he := h d (fun _ _ ↦ rfl) es he
  Held := H.Held
  held_move := H.move
  held_lanes_append := H.lanes
  held_append := H.rows

/-- **Its plans are of programs without functions and lines.** -/
theorem fixedKit_bare (R : BitVec 64 → Prop) (H : HeldLaws) : BareKit (fixedKit R H) := fun d _ _ _ _ h ↦ (h d fun _ _ ↦ rfl).bare

theorem fixedKit_reads (R : BitVec 64 → Prop) (H : HeldLaws) : (fixedKit R H).reads = R := rfl

end

end ProverX64V3Clmul.Execute.WalkMem
