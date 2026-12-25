module

public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.FinishSite

/-!
# The pool's and the thread's facts at a dispatch, from the pool's readiness

A dispatch inlined in `segments::run` (the segments' and `finish`'s) takes the dispatching thread's
facts (`PubPre`), the workers' scratches (`TlsScratch`), the statics, `IN_TASK` and `WORKER_ID` off
the runtime's state (`OffRt`) and, with two threads or more, the pool (`PoolPre`) with its memory
off the runtime's state. This module derives them from the pool's readiness (`PoolReady`, which
`cpu::prove`'s environment holds), `IN_TASK`'s clear byte, the runtime owning none of the bytes a
dispatch reads, and the runtime's live blocks apart (`LiveApart`, `RtPre`'s), given three groups of
facts that none of these states, each a hypothesis here:

- `TlsLayout`: the static layout. `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT` do not wrap around;
  `IN_TASK` is none of their bytes and none of `WORKER_ID`'s; the statics, `IN_TASK` and `WORKER_ID`
  are no byte of a GOT slot and of no worker's `SCRATCH` cell. These are facts about addresses
  alone (the labels', the blocks of thread-local storage `tbs`, `SCRATCH`'s `@DTPOFF` `off`): one
  hypothesis holds for the whole run. Owner: the linked host (F2).
- `OffLive`: the statics, `IN_TASK`, `WORKER_ID` and the `SCRATCH` cells are in no live heap block
  (they are the image's `.bss` and the threads' static TLS blocks, never blocks the allocator
  hands out). A fact of the state `σ`.
- `LinesOffPool`, with two threads or more: no worker's scratch lines are the `Pool`, the workers'
  array or a started worker's thread block. A fact of the state.

`PoolReady` fixes the TLS identities: `IN_TASK` at `sc.tbs 0 + IN_TASK@DTPOFF`, `WORKER_ID` at
`cell = sc.tbs 0 + WORKER_ID@DTPOFF`. Two states with the same blocks `sc.tbs` (the dispatch's and
`finish`'s in one run of `segments::run`) have the same `it` and `cell`; only the lines change.

- `pubPre_of_ready`: `PubPre`.
- `statM_of_ready`: the statics are data memory.
- `statOff_of_ready`, `itOff_of_ready`, `cellOff_of_ready`: the statics, `IN_TASK` and `WORKER_ID`
  off the runtime's state. With these and `TlsScratch` (`PoolReady`'s) the one-thread site is done.
- `poolOff_of_ready`: for two threads or more, the pool's memory off the runtime's state; `PoolPre`
  is `PoolReady`'s.

`DrainSpecRaceFree` is not derived: each site keeps it, and the separations of the pool's memory
from the site's own stack, vtable slot and job bytes, as its own hypotheses.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **The dispatcher's static layout**, with `T` threads, `IN_TASK` at `it`, `WORKER_ID` at `cell`,
the workers' blocks of thread-local storage `tbs` and `SCRATCH`'s `@DTPOFF` `off`: the statics do
not wrap around; `IN_TASK` is no static's byte and not `WORKER_ID`'s; and no byte of the statics,
`IN_TASK` or `WORKER_ID` is a GOT slot's or a worker's `SCRATCH` cell's.

An explicit premise bundle; owner: the linked host (F2, the held linked-host obligation). No theorem
on the pinned layout states it, and none is planned before F2. Facts about addresses alone, so one
bundle holds for a whole run. Several are already hypotheses of existing contracts, in these same
shapes:

- `topoNw`, `poolNw`, `panicNw`: `GrindPre` (`TranscriptTier/Grind`), `SharedApart`
  (`Commit/X64`), and `TopologyInitSpec`'s `NoWrap (addrOf topologyLabel) 24`.
- `topoGot`: `TopologyInitSpec`'s `GotApart (addrOf topologyLabel) 24`. `poolGot`: `PoolInitSpec`'s
  `GotApart (addrOf poolLabel) 16`. `itGot`: `GrindPre`'s `GotApart (tb + addrOf inTaskDtpoffLabel) 1`.
- Stated nowhere else: `panicGot`, `cellGot`, `itStatics`, `itCell`, `cells`, `finSlots`.

`finSlots`: the `call` slots of `finish`'s two jobs' vtables (`fixVt`, `cntVt`, `.rodata`) are not
`IN_TASK`'s byte and hold no byte of a worker's `SCRATCH` cell (`PoolSiteSlots`).

`PoolReady` already gives `cell = sc.tbs 0 + addrOf workerIdDtpoffLabel` and `NoWrap cell 8`. The
per-byte form the producers use (`TlsLayout.got`) follows from the shape of `Statics`.
`TlsLayout.of_layout` (`ProverAsm.Witness.PoolSiteLayout`) shows the bundle holds on the synthetic
labels `labelsB`. -/
structure TlsLayout (T : Nat) (it cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) : Prop where
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  itStatics : ¬ Statics it
  itCell : ¬ InRange cell 8 it
  topoGot : GotApart (addrOf topologyLabel) topoBytes
  poolGot : GotApart (addrOf poolLabel) poolStaticBytes
  panicGot : GotApart (addrOf globalPanicCountLabel) 8
  itGot : GotApart it 1
  cellGot : GotApart cell 8
  cells : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q →
    ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q
  finSlots : ∀ q, InRange (addrOf fixVt + BitVec.ofNat 64 vtableCall) 8 q ∨
      InRange (addrOf cntVt + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ InRange it 1 q ∧ ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q

/-- A byte of `n` bytes from `a` that hold no byte of a GOT slot holds none. -/
theorem gotApart_one {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) :
    GotApart q 1 := fun l hl i hi hr ↦ h l hl i hi (by rw [eq_of_inRange_one hr]; exact hq)

/-- **No byte of the statics, `IN_TASK` or `WORKER_ID` is a GOT slot's**: `Statics` is
`TOPOLOGY`'s, `POOL`'s and `GLOBAL_PANIC_COUNT`'s bytes. -/
theorem TlsLayout.got {T : Nat} {it cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
    (h : TlsLayout T it cell tbs off) : ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q → GotApart q 1 := by
  rintro q ((hq | hq | hq) | hq | hq)
  · exact gotApart_one h.topoGot hq
  · exact gotApart_one h.poolGot hq
  · exact gotApart_one h.panicGot hq
  · exact gotApart_one h.itGot hq
  · exact gotApart_one h.cellGot hq

/-- **The thread's fixed bytes in no live heap block**: the statics, `IN_TASK` at `it`, `WORKER_ID`
at `cell` and the `T` workers' `SCRATCH` cells. -/
def OffLive (σ : RtState) (T : Nat) (it cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) : Prop :=
  ∀ q, Statics q ∨ InRange it 1 q ∨ InRange cell 8 q ∨
      (∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q) →
    ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q

/-- **No worker's lines are one of the pool's blocks** (`PoolLive`'s), in memory `d`: the `Pool` at
`p`, the workers' array at `wp`, a started worker's thread block. -/
def LinesOffPool (p wp : BitVec 64) (T : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ i < T, 0 < (lines i).2 → lineBlock (lines i) ≠ (p, poolBytes) ∧
    lineBlock (lines i) ≠ (wp, workerBytes * T) ∧
    ∀ j < T, WordAt d (onceAddr wp j) 4 0 → lineBlock (lines i) ≠ (threadOf d wp j, threadBytes)

end

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}

/-! ## Bytes off the runtime's state -/

/-- A static is a byte a dispatch reads. -/
theorem Statics.dispatchReads {q : BitVec 64} (hq : Statics q) : DispatchReads pool wp T cell d q := by
  rcases hq with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

omit [Kraken.Labels] in
/-- **A byte in no live block is in no worker's lines**: a line of a byte or more is live
(`TlsScratch`). -/
theorem not_line_of_offLive {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    (htls : TlsScratch σ T tbs off lines d) {q : BitVec 64} (hq : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    {i : Nat} (hi : i < T) : ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun hl ↦ by
  rcases Nat.eq_zero_or_pos (lines i).2 with h0 | hpos
  · unfold InRange at hl
    simp [lineBlock, h0] at hl
  · exact hq _ ((htls i hi).2.1 hpos) hl

/-- **A byte off the runtime's state**: not the runtime's, no GOT slot's, in no worker's `SCRATCH`
cell and in no worker's lines. -/
theorem OffRt.of_parts {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    {q : BitVec 64} (hown : ¬ σ.own q) (hgot : GotApart q 1)
    (hcell : ∀ i < T, ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q)
    (hline : ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) :
    OffRt σ T tbs off lines q :=
  ⟨hown, hgot, fun i hi hs ↦ by
    rcases hs with hs | hs
    exacts [hcell i hi hs, hline i hi hs]⟩

/-! ## The one-thread facts -/

/-- **The dispatching thread's facts** (`PubPre`) at `IN_TASK`'s byte `sc.tbs 0 + IN_TASK@DTPOFF`,
from the pool's readiness, the clear byte, the runtime not owning it and the static layout. -/
theorem pubPre_of_ready (h : PoolReady σ T pool wp cell sc d) {w0 : Nat} (hw0 : WordAt d cell 8 w0)
    (hlt : w0 < T) (hit : WordAt d (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)
    (hown : ¬ σ.own (sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (hL : TlsLayout T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell sc.tbs sc.off) :
    PubPre T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell w0 σ d :=
  { topo := h.1.1, inTask := hit, cellW := hw0, w0 := hlt, topoNw := hL.topoNw, poolNw := hL.poolNw,
    panicNw := hL.panicNw, itStatics := hL.itStatics, itCell := hL.itCell, itOwn := hown,
    itGot := hL.got _ (.inr (.inl (inRange_self (by decide)))) }

/-- **The statics are data memory** where the pool is ready, on any number of threads: `TOPOLOGY`
(`TopologyAt`), `POOL` and `GLOBAL_PANIC_COUNT` (`NoPanic`). -/
theorem statM_of_ready (h : PoolReady σ T pool wp cell sc d) : ∀ q, Statics q → (d.get? q).isSome := by
  obtain ⟨ht, -, -, -, -, -, -, hpm, hnp⟩ := h.1
  rintro q (hq | hq | hq)
  · have := TopologyAt.mapped ht _ hq
    rwa [eq_add_off] at this
  · have := hpm _ hq
    rwa [eq_add_off] at this
  · have := hnp.1 _ hq
    rwa [eq_add_off] at this

/-- **The statics are off the runtime's state**: the runtime owns no byte a dispatch reads. -/
theorem statOff_of_ready {it : BitVec 64} (htls : TlsScratch σ T sc.tbs sc.off sc.lines d)
    (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange it 1 q → ¬ σ.own q)
    (hL : TlsLayout T it cell sc.tbs sc.off) (hlv : OffLive σ T it cell sc.tbs sc.off) :
    ∀ q, Statics q → OffRt σ T sc.tbs sc.off sc.lines q := fun q hq ↦
  OffRt.of_parts (hrd q (.inl hq.dispatchReads)) (hL.got q (.inl hq)) (hL.cells q (.inl hq))
    fun _ hi ↦ not_line_of_offLive htls (hlv q (.inl hq)) hi

/-- **`IN_TASK` is off the runtime's state.** -/
theorem itOff_of_ready {it : BitVec 64} (htls : TlsScratch σ T sc.tbs sc.off sc.lines d)
    (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange it 1 q → ¬ σ.own q)
    (hL : TlsLayout T it cell sc.tbs sc.off) (hlv : OffLive σ T it cell sc.tbs sc.off) :
    OffRt σ T sc.tbs sc.off sc.lines it :=
  have hi : InRange it 1 it := inRange_self (by decide)
  OffRt.of_parts (hrd it (.inr hi)) (hL.got it (.inr (.inl hi))) (hL.cells it (.inr (.inl hi)))
    fun _ hj ↦ not_line_of_offLive htls (hlv it (.inr (.inl hi))) hj

/-- **`WORKER_ID`'s 8 bytes are off the runtime's state.** -/
theorem cellOff_of_ready {it : BitVec 64} (htls : TlsScratch σ T sc.tbs sc.off sc.lines d)
    (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange it 1 q → ¬ σ.own q)
    (hL : TlsLayout T it cell sc.tbs sc.off) (hlv : OffLive σ T it cell sc.tbs sc.off) :
    ∀ i < 8, OffRt σ T sc.tbs sc.off sc.lines (cell + BitVec.ofNat 64 i) := fun i hi ↦
  have hc : InRange cell 8 (cell + BitVec.ofNat 64 i) := inRange_add (by decide) hi
  OffRt.of_parts (hrd _ (.inl (.inr (.inr (.inr (.inl hc)))))) (hL.got _ (.inr (.inr hc)))
    (hL.cells _ (.inr (.inr hc))) fun _ hj ↦ not_line_of_offLive htls (hlv _ (.inr (.inr (.inl hc)))) hj

/-! ## Two threads or more: the pool -/

/-- **The pool's memory is off the runtime's state**: the runtime owns none of it and it is no GOT
slot's (`PoolPre`); it is in the pool's live blocks (`PoolLive`), so in no `SCRATCH` cell (`OffLive`)
and, the lines being other live blocks (`LinesOffPool`), in no worker's lines (`LiveApart`). -/
theorem poolOff_of_ready {it : BitVec 64} (hla : LiveApart σ d) (h : PoolReady σ T pool wp cell sc d)
    (hlv : OffLive σ T it cell sc.tbs sc.off) (hlp : LinesOffPool pool wp T sc.lines d) :
    ∀ q, PoolMem pool wp T d q → OffRt σ T sc.tbs sc.off sc.lines q := by
  intro q hq
  have hpp := h.1.2.1 hq.1
  have hL := h.1.2.2.2.2.2.2.1 hq.1
  have hpl := hL.1
  have hwl := hL.2.1
  have htl := hL.2.2
  have hin : ∃ b ∈ σ.live, InRange b.1 b.2 q := by
    rcases hq with ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩
    · exact ⟨_, hpl, hq⟩
    · exact ⟨_, hwl, hq⟩
    · exact ⟨_, (htl i hi ho).1, inRange_parker hq⟩
  refine OffRt.of_parts (hpp.own q hq) (fun l hl k hk hr ↦ ?_) (fun i hi hc ↦ ?_) (fun i hi hl ↦ ?_)
  · rw [← eq_of_inRange_one hr] at hq
    exact hpp.got l hl k hk hq
  · obtain ⟨b, hb, hqb⟩ := hin
    exact hlv q (.inr (.inr (.inr ⟨i, hi, hc⟩))) b hb hqb
  · rcases Nat.eq_zero_or_pos (sc.lines i).2 with h0 | hpos
    · unfold InRange at hl
      simp [lineBlock, h0] at hl
    · obtain ⟨h1, h2, h3⟩ := hlp i hi hpos
      exact poolMem_apart_of_live hla hL ((h.1.2.2.2.1 i hi).2.1 hpos) h1 h2 h3 hl hq

end

end

end ProverX64V3Clmul.Runtime
