module

public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.LoopEntry
public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Segments.Ready

/-!
# `segments::run`'s segments' dispatch (x86-64): what it keeps for the merge

The merge (`Top.Merge`, from `MergeHead 0`) needs facts of `Launch` that `Ran` does not carry:

- `MergeKeep`: the callees' environment, the prediction and its blocks, the bounds, the g-power
  table taken into the frame, the call's blocks and objects pairwise apart; and **the outputs'
  block is none of the prediction's, the bounds' and the table's blocks**, an allocation-order fact
  (`dispatch` allocates the outputs last, `segments.rs:300`; part (b) produces it);
- `ObjsHeld` of `yp`, the state the segments start from, whose pages are `pg` (`PgIs`).

`LaunchKeep` holds both. A dispatch (`LaunchEff`) writes only the segments' outputs and own cells
(`WorkerW`), the runtime's memory, the call's stack below the frame, `TABLE`'s memory and bytes `Wp`
of the pool, and hands out blocks `nb`. After it (`LaunchKeep.step`):

- `MergeKeep` holds with the blocks `own ++ nb`;
- the objects hold `yp` with any cells that memory's pages hold (`ObjsCells`): the segments write
  their own cells in place, so memory holds the state after the segments' runs once each run's
  cells are read off `SegRan` (`Merge.HeadIn`);
- a cell no segment owns is `yp`'s (`CellsRest`).

`RanKeep` adds the freshness of the outputs' own blocks: **no block of any output is the outputs'
block** (each was handed out while the outputs' block was live). It gives `StreamsOff` for every
output, at `MergeHead 0` and at every later merge head.

The constant data the environment reads (`ConstRead`) is data memory at the entry, neither the
runtime's nor written by the call (`constRead_entry`, from `SegRunPre`), so in no block of the
call (`Sofar.lv_not_constRead`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)
open ProverX64V3Clmul.Execute.SegRun (WorkerW Slots OwnCells slot outBytes cellAddr cellBytes
  pageCells CellAt PredAt ArgsAt SegRan SegRanFix cellsApart_of_pages)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-! ## The predicates -/

/-- **The outputs' block**: `segs` outputs from `ob`. -/
abbrev outBlock [Kraken.Labels] (c : Ctx) (n : Nat) (ob : BitVec 64) : Region :=
  (ob, outBytes * segmentCount n c.threads)

/-- **What the merge needs beside the objects and the outputs**, in memory `d` (the module doc). -/
structure MergeKeep [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) :
    Prop where
  env : RunEnv c σ tb d ∧ ArgsEnv c σ d
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  /-- The outputs' block is one of the function's. -/
  out : outBlock c n ob ∈ own
  /-- The prediction, in the function's blocks, none the outputs'. -/
  pred : ∃ hc hd ha, PredAt d (c.R + 328#64) hc hd p ∧ ArgsAt d (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    ∀ x ∈ hc.block 8 ++ hd.block 8 ++ ha.block 48, x ≠ outBlock c n ob
  /-- The bounds, in a block of the function's that is not the outputs'. -/
  bounds : ∃ bp : BitVec 64, WordAt d (c.R + 112#64) 8 bp.toNat ∧
    WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ≠ outBlock c n ob
  segs : WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)
  /-- The outputs' `Vec` (`map_collect`'s): its capacity and pointer. -/
  outVec : WordAt d (c.R + 528#64) 8 (segmentCount n c.threads) ∧
    WordAt d (c.R + 536#64) 8 ob.toNat
  /-- The g-power table taken into the frame, its blocks the function's, none the outputs'. -/
  table : ∃ hg, GPowAt d (c.R + 1744#64) hg yp.1.g ∧ hg.blocks yp.1.g ⊆ own ∧
    ∀ x ∈ hg.blocks yp.1.g, x ≠ outBlock c n ob
  /-- The constant pools and `Prediction::args`' data off `TABLE`, which a dispatch may write. -/
  roTable : ∀ q, (∃ r ∈ runRoData, InRange (addrOf r.1) r.2.length q) ∨ ArgsFoot q →
    ¬ TableMem tb q
  disj : Disjoint (bl ++ own)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own) ∧ Mapped d (c.R - 8#64) 2456 ∧ Mapped d c.ma memBytes ∧
    Mapped d c.ra runBytes

/-- **The `Mem`'s `pages` pages are at `pg`**: the words of the page table (its pointer the `Mem`'s
word at `8`). -/
def PgIs [Kraken.Labels] (c : Ctx) (d : DataMem) (pages : Nat) (pg : Nat → BitVec 64) : Prop :=
  ∀ pt : BitVec 64, WordAt d (c.ma + 8#64) 8 pt.toNat →
    ∀ i < pages, WordAt d (pt + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat

/-- **What `Launch` gives the dispatch to keep**: the merge's facts, the objects holding `yp`, its
pages at `pg`. Producer: part (b) (`Prep`: `Ready`'s facts and the allocations' order). -/
structure LaunchKeep [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (es : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  keep : MergeKeep c yp p n ob bl own σ tb d
  objs : ObjsHeld c σ tb d yp es bl
  pages : PgIs c d yp.1.pages pg
  /-- The function's blocks by name, no output's yet; the outputs' block `ob`'s. -/
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf d ∧ h.ob = ob ∧
    h.cap = segmentCount n c.threads

/-- `y` with the cells `f`. -/
abbrev withCells (y : WalkState GPow) (f : Nat → Cell) : WalkState GPow :=
  ({ y.1 with cells := f }, y.2)

/-- **The objects hold `yp` with the cells the pages hold**: with any cells `f` that memory's pages
(at `pg`) hold, unwritten past them. -/
def ObjsCells [Host] (c : Ctx) (yp : WalkState GPow) (pg : Nat → BitVec 64)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState) (tb : Option GPowHdr)
    (d : DataMem) : Prop :=
  ∀ f : Nat → Cell, (∀ k < pageCells * yp.1.pages, CellAt d (cellAddr pg k) (f k)) →
    (∀ k, pageCells * yp.1.pages ≤ k → f k = Cell.unwritten) →
    ObjsHeld c σ tb d (withCells yp f) es bl

/-- **The cells no segment owns are `yp`'s.** -/
def CellsRest [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (pg : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ k < pageCells * yp.1.pages, (∀ j < segmentCount n c.threads,
      ¬ p.Owns ((Pass.bs n c.threads).getD j 0) ((Pass.bs n c.threads).getD (j + 1) 0) k) →
    CellAt d (cellAddr pg k) (yp.1.cells k)

/-- **The segments' results at `Ran`** (`Ran.ran`'s body, its witnesses named): the outputs at `ob`,
the pages at `pg`, output `j`'s blocks `obl j`. -/
def RanSegs [Kraken.Labels] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region) (own : List Region)
    (d : DataMem) : Prop :=
  (ob, outBytes * segmentCount n c.threads) ∈ own ∧ (∀ j < segmentCount n c.threads, obl j ⊆ own) ∧
    ob.toNat + outBytes * segmentCount n c.threads < 2 ^ 64 ∧
    (∀ j < segmentCount n c.threads, ∀ b ∈ obl j, b.1.toNat + b.2 < 2 ^ 64) ∧
    ∀ j < segmentCount n c.threads,
      SegRan c.KS c.plan yp p (Pass.bs n c.threads) j ob pg (obl j) d ∧
        SegRanFix c.KS c.plan yp p (Pass.bs n c.threads) j ob (obl j) d

/-- **What the merge needs at `Ran`**, beside `Ran`: `MergeKeep`, the objects up to the cells the
pages hold, the cells no segment owns; and no block of any output is the outputs' block. -/
structure RanKeep [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region)
    (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) : Prop where
  keep : MergeKeep c yp p n ob bl own σ tb d
  objs : ObjsCells c yp pg es bl σ tb d
  rest : CellsRest c yp p n pg d
  /-- `yp`'s cells past its pages are unwritten. -/
  past : ∀ k, pageCells * yp.1.pages ≤ k → yp.1.cells k = Cell.unwritten
  /-- The outputs' block is none of any output's blocks: `StreamsOff` for every output. -/
  fresh : ∀ j < segmentCount n c.threads, ∀ x ∈ obl j, x ≠ outBlock c n ob
  /-- The outputs' blocks are pairwise apart, within an output and between two (`WorkerPost`,
  `ValP`). -/
  apart : Disjoint (outsBlocks obl (segmentCount n c.threads))
  /-- The segment workers' kit's data is in no output's blocks: the dispatch handed them out. -/
  kitOff : ∀ j < segmentCount n c.threads, ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q →
    ¬ InRegions (obl j) q
  /-- The g-power table's blocks are none of any output's: they were live before the dispatch. -/
  tableOff : ∃ hg, GPowAt d (c.R + 1744#64) hg yp.1.g ∧ hg.blocks yp.1.g ⊆ own ∧
    ∀ j < segmentCount n c.threads, ∀ x ∈ obl j, x ∉ hg.blocks yp.1.g
  /-- The function's blocks by name and the outputs' own. -/
  held : ∃ h buf, OwnHeld c yp own (fun b ↦ ∃ j < segmentCount n c.threads, b ∈ obl j) h buf d ∧
    h.ob = ob ∧ h.cap = segmentCount n c.threads

/-- **`Ran` with what the merge needs** (`RanKeep`), at the same outputs, pages and blocks, and RBX
the outputs' bytes, which the merge's setup reads. -/
def RanKept [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop :=
  Ran c s t yp p n es' bl own σ tb st ∧ ∃ (ob : BitVec 64) (pg : Nat → BitVec 64)
    (obl : Nat → List Region),
      reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) ∧
      RanSegs c yp p n ob pg obl own st.data.dmem ∧
      RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem

/-- **What a dispatch of the segment worker did**, from memory `d` (the runtime at `σ`, `TABLE` at
`tb`) to `d'` (`σ'`, `tb'`): memory kept mapped, changed only in the runtime's memory, the call's
stack, the outputs and the segments' own cells (`WorkerW`), `TABLE`'s memory, the pool's bytes `Wp`
and unmapped bytes; the frame kept but the dispatch lock's slot (`R + 16`); the runtime given
nothing; the live blocks kept, a new one of the runtime's or unmapped bytes; the new blocks `nb` for
the call; `TABLE` kept or built. -/
structure LaunchEff [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (ob : BitVec 64) (pg : Nat → BitVec 64) (bl own nb : List Region) (Wp : BitVec 64 → Prop)
    (σ : RtState) (tb : Option GPowHdr) (d : DataMem) (σ' : RtState) (tb' : Option GPowHdr)
    (d' : DataMem) : Prop where
  kept : Kept d d'
  same : SameOutside d d' fun q ↦ σ.own q ∨ scratch c.m0 (c.S + segRunFrame) q ∨
    WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q ∨
    TableMem tb' q ∨ Wp q ∨ (d.get? q).isNone
  frame : ∀ o < 2448, (o < 16 ∨ 24 ≤ o) →
    d'.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone
  live : ∀ x ∈ σ.live, x ∈ σ'.live
  fresh : ∀ x ∈ σ'.live, x ∉ σ.live →
    0 < x.2 ∧ ∀ q, InRange x.1 x.2 q → σ.own q ∨ (d.get? q).isNone
  apart : LiveApart σ' d'
  nb : (∀ b ∈ nb, b ∈ σ'.live ∧ b ∉ σ.live) ∧ nb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  step : TableStep tb tb'
  table : DlogTableAt σ' d' tb'
  tableNew : ∀ b ∈ tableNew tb tb', b ∉ σ.live

/-- **The constant data the callees' environment reads**: the plan's shared reads, the walk's
read-only data, the hints' constants, the vtable's word, the error strings, the constant pools,
`Prediction::args`' data. -/
def ConstRead [Host] (c : Ctx) (p : BitVec 64) : Prop :=
  c.K.reads p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨ ConstByte p ∨
    InRange (addrOf vtableLabel + 32#64) 8 p ∨ InRegions errConstRegions p ∨
    (∃ q ∈ runRoData, InRange (addrOf q.1) q.2.length p) ∨ ArgsFoot p

/-- **The pool's bytes `Wp` are none of the ones the merge reads**: none of the constant data, of
the objects and the call's blocks, or of the links' static empty group. -/
def PoolOff [Host] (c : Ctx) (lv : List Region) (d : DataMem) (Wp : BitVec 64 → Prop) :
    Prop :=
  ∀ q, Wp q → ¬ ConstRead c q ∧ ¬ InRegions (objRegions c ++ lv) q ∧
    ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 →
      ¬ InRange ctrl 16 q

end

public section

/-! ## The constant data -/

section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

/-- **The constant data at the entry** (`SegRunPre`): data memory, neither the runtime's nor
written by the call. -/
theorem constRead_entry
    (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {p : BitVec 64} (hp : ConstRead c p) :
    ¬ c.σ0.own p ∧ (c.m0.dmem.get? p).isSome ∧ ¬ WalkMem.WalkW c.m0 c.bl0 p := by
  have seg : ∀ r ∈ segRunRoRegions, InRange r.1 r.2 p →
      ¬ c.σ0.own p ∧ (c.m0.dmem.get? p).isSome ∧ ¬ WalkMem.WalkW c.m0 c.bl0 p := fun r hr hin ↦ by
    obtain ⟨hm, -, -, hi⟩ := h.segRo.2.1 r hr
    obtain ⟨i, hi', rfl⟩ := InRange.exists hin
    exact ⟨(hi i hi').2.1, hm i hi', (hi i hi').2.2.1⟩
  rcases hp with hp | ⟨r, hr, hin⟩ | (⟨l, hl, hin⟩ | hin) | hin | hp | ⟨q, hq, hin⟩ | hp
  · obtain ⟨h1, h2, -, -⟩ := h.readsOk p hp
    exact ⟨h2, h1, fun hw ↦ (h.wOk p hw).2.2.1 hp⟩
  · obtain ⟨hm, -, -, hno⟩ := h.ro r hr
    have hw : ¬ WalkMem.WalkW c.m0 c.bl0 p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.1 r hr hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨hno i hi, hm i hi, hw⟩
  · obtain ⟨hb, -, hca⟩ := h.consts.1.1 l hl
    have hw : ¬ WalkMem.WalkW c.m0 c.bl0 p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.1 l hl hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    refine ⟨hca.2.2 i hi, ?_, hw⟩
    rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]
    rfl
  · have hw : ¬ WalkMem.WalkW c.m0 c.bl0 p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.1 hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨h.consts.1.2.2.2.2 i hi, frob_mapped h.consts.1.2.1.1 hi, hw⟩
  · have hw : ¬ WalkMem.WalkW c.m0 c.bl0 p := fun hw ↦ (h.wOk p hw).2.2.2.2.2.2.2.2.1 hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨h.consts.2.2.1.2.2 i hi, h.consts.2.1.1.1 i hi, hw⟩
  · have hw : ¬ WalkMem.WalkW c.m0 c.bl0 p := (h.errConsts.2.2 p hp).1
    obtain ⟨r, hr, hin⟩ := hp
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact ⟨(h.errConsts.1.2 r hr).2.2 i hi, errBytesAt_mapped h.errConsts.1.1 hr i hi, hw⟩
  · have hreg : InRegions (ProverAsm.Statement.tableRegions runRoData) p :=
      ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, hin⟩
    refine ⟨h.runRo.2.1 p hreg, ?_, (h.runRo.2.2 p hreg).1⟩
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hb : c.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i) = _ := (h.runRo.1 q hq).1.1 i hi
    rw [hb]
    rfl
  · rcases hp with hin | ⟨q, hq, hin⟩
    · exact seg (addrOf emptyTableLabel, 32)
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) hin
    · rw [argsConsts_len q hq] at hin
      exact seg (addrOf q.1, 16) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨q, hq, rfl⟩))) hin

/-- **A block of the call holds no byte of the constant data.** -/
theorem Sofar.lv_not_constRead (h : Sofar c σ lv tb d)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {b : Region} (hb : b ∈ lv) {p : BitVec 64} (hp : ConstRead c p) : ¬ InRange b.1 b.2 p := by
  obtain ⟨h1, h2, h3⟩ := constRead_entry hpre hp
  exact h.lv_not_entry hb h1 (fun ⟨r, hr, hin⟩ ↦ h3 ⟨r, List.mem_append_right _ hr, hin⟩) h2

/-- What the callees' environment reads: constant data, `TABLE`'s memory or the `Mem`'s plan
word. -/
theorem RunFoot.cases {p : BitVec 64} (hp : RunFoot c tb p) :
    ConstRead c p ∨ TableMem tb p ∨ InRange (c.ma + 728#64) 8 p := by
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
  · exact .inl (.inl hp)
  · exact .inr (.inl hp)
  · exact .inr (.inr hp)
  · exact .inl (.inr (.inl hp))
  · exact .inl (.inr (.inr (.inl hp)))
  · exact .inl (.inr (.inr (.inr (.inl hp))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl hp)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl hp))))))

/-! ## `TABLE` built by a call -/

omit [Host] in
/-- **A good byte of `TABLE`'s memory after a call that may build it** was `TABLE`'s before: a block
it built held no good byte. -/
theorem tableMem_old [Kraken.Labels] (hstep : TableStep tb tb')
    (hnew : ∀ b ∈ tableNew tb tb', ∀ q, InRange b.1 b.2 q → ¬ Good σ d q) {q : BitVec 64}
    (hg : Good σ d q) (h : TableMem tb' q) : TableMem tb q := by
  rcases h with h | ⟨g, e, x, hx, hin⟩
  · exact .inl h
  by_cases hs : tb.isSome
  · exact .inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩
  · exact absurd hg (hnew x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) q hin)

omit [Host] in
/-- **Regions of good bytes off `TABLE` stay off it** across a call that may build it. -/
theorem OffTable.built [Kraken.Labels] {rs : List Region} (h : OffTable tb rs)
    (hstep : TableStep tb tb')
    (hnew : ∀ b ∈ tableNew tb tb', 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → ¬ Good σ d q)
    (hpos : ∀ r ∈ rs, 0 < r.2) (hg : ∀ r ∈ rs, ∀ q, InRange r.1 r.2 q → Good σ d q) :
    OffTable tb' rs := fun r hr ↦ by
  refine ⟨(h r hr).1, fun g e b hb ↦ ?_⟩
  by_cases hs : tb.isSome
  · exact (h r hr).2 g ((hstep hs).symm.trans e) b hb
  · obtain ⟨hp, hn⟩ := hnew b (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hb)
    exact apart_of_inRange (hpos r hr) hp fun q h1 h2 ↦ hn q h2 (hg r hr q h1)

omit [Host] in
theorem roData_pos [Kraken.Labels] : ∀ r ∈ roData, 0 < r.2 := by
  intro r hr
  simp only [roData, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩
  · rcases t with _ | _ | t <;> simp [jtSize]
  all_goals first
    | exact keccakRoLabels_pos q hq
    | exact Nat.succ_pos _

omit [Host] in
theorem constRegs_pos [Kraken.Labels] : ∀ r ∈ constRegs, 0 < r.2 := by
  intro r hr
  simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨l, -, rfl⟩ | rfl | rfl <;> exact Nat.succ_pos _

omit [Host] in
theorem errConstRegions_pos [Kraken.Labels] : ∀ r ∈ errConstRegions, 0 < r.2 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  simp only [errConsts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 5 exact Nat.succ_pos _
  · show 0 < ProverAsm.Runtime.fmtDigits.length
    rw [ProverAsm.Runtime.fmtDigits_length]
    exact Nat.succ_pos _
  · show 0 < ProverAsm.Runtime.strWriteVtBytes.length
    rw [ProverAsm.Runtime.strWriteVtBytes_length]
    exact Nat.succ_pos _

/-- **The callees' environment across a dispatch that may build `TABLE`**: the runtime stepped,
memory kept mapped and the same on the constant data and the `Mem`'s plan word, `TABLE` now `tb'`
(held, its blocks off the stack), its new blocks of no good byte. -/
theorem RunEnv.built (hL : Layout c) (hso : Sofar c σ lv tb d) (h : RunEnv c σ tb d)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone) (hlive : ∀ x ∈ σ.live, x ∈ σ'.live)
    (hk : Kept d d') (hag : ∀ p, ConstRead c p ∨ InRange (c.ma + 728#64) 8 p → d'.get? p = d.get? p)
    (hstep : TableStep tb tb') (htab : DlogTableAt σ' d' tb')
    (hnew : ∀ b ∈ tableNew tb tb', 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → ¬ Good σ d q)
    (hstk : TableBlocksOffStack tb' (c.virt d') (c.S + segRunFrame)) : RunEnv c σ' tb' d' := by
  have hg : ∀ p, RunFoot c tb p → Good σ d p := fun p hp ↦ (RunFoot.safe hL hso h hp).1
  have nown : ∀ p, Good σ d p → ¬ σ'.own p := fun p hp ho ↦
    (hown p ho).elim hp.1 (isSome_isNone hp.2)
  have notT : ∀ p, Good σ d p → ¬ TableMem tb p → ¬ TableMem tb' p := fun p hgp hn ht ↦
    hn (tableMem_old hstep (fun b hb ↦ (hnew b hb).2) hgp ht)
  have ag : ∀ p, ConstRead c p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  have h1 := h.swap hown hlive
  obtain ⟨ph, hsh, hw⟩ := h1.shared
  refine ⟨⟨ph, c.K.shared_frame _ _ _ _ _ _ hsh fun p hp ↦ ag p (.inl hp),
      WordAt.of_agree hw fun i hi ↦ hag _ (.inr (inRange_off0 hi))⟩,
    fun p hp ↦ ?_, fun k hpl ↦ jtAt_of_agree (h1.jt k hpl) hk fun p hp ↦ ag p (.inr (.inl hp)),
    walkConsts_of_agree h1.wconsts fun p hp ↦ ag p (.inr (.inl hp)),
    OffTable.built h.roTable hstep hnew roData_pos fun r hr q hq ↦
      hg q (.inr (.inr (.inr (.inl ⟨r, hr, hq⟩)))),
    OffTable.built h.constsTable hstep hnew constRegs_pos fun r hr q hq ↦ ?_,
    fun r hr ↦ (h1.ro r hr).kept hk,
    ⟨hintsConsts_agree h1.consts.1 hk fun p hp ↦ ag p (.inr (.inr (.inl hp))),
      ⟨WordAt.of_agree h1.consts.2.1.1 fun i hi ↦
        ag _ (.inr (.inr (.inr (.inl (inRange_off0 hi))))), h1.consts.2.1.2⟩,
      h1.consts.2.2.1, h1.consts.2.2.2⟩,
    ⟨htab, h1.table.2.1, hstk⟩,
    ⟨⟨errBytesAt_of_agree h1.errConsts.1.1 fun p hp ↦
      ag p (.inr (.inr (.inr (.inr (.inl hp))))), h1.errConsts.1.2⟩,
      OffTable.built h.errConsts.2 hstep hnew errConstRegions_pos fun r hr q hq ↦
        hg q (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, hq⟩)))))))⟩,
    fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.readsOk p hp
    exact ⟨hk _ a1, nown p ⟨a2, a1⟩, a3, notT p ⟨a2, a1⟩ a4⟩
  · -- the hints' constants and the vtable's word
    simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨l, hl, rfl⟩ | rfl | rfl
    · exact hg q (.inr (.inr (.inr (.inr (.inl (.inl ⟨l, hl, hq⟩))))))
    · exact hg q (.inr (.inr (.inr (.inr (.inl (.inr hq))))))
    · exact hg q (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · obtain ⟨ha, hb, hal⟩ := h1.runRo q hq
    exact ⟨ha.kept hk, BytesAt.of_agree hb fun i hi ↦
      ag _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨q, hq, inRange_off0 hi⟩)))))), hal⟩
  · obtain ⟨a1, a2, a3⟩ := h1.kitSafe p hp
    exact ⟨hk _ a1, a2, a3⟩

end

section
variable [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr}

/-- **A byte of a region off `TABLE`** is none of `TABLE`'s memory. -/
theorem OffTable.notMem {rs : List Region} (h : OffTable tb rs) (ht : DlogTableAt σ d tb)
    {r : Region} (hr : r ∈ rs) (hn : NoWrap r.1 r.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ TableMem tb q := by
  rintro (h1 | ⟨g, rfl, b, hb, h1⟩)
  · exact not_inRange_both (h r hr).1 hn ht.2.1 hq h1
  · exact not_inRange_both ((h r hr).2 g rfl b hb) hn ((tableBlocks_live ht) b hb).2.2 hq h1

end

/-! ## The `Mem` with other cells -/

section
variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb tb' : Option GPowHdr}

/-- **The `Mem` held with the cells its pages hold**: memory kept mapped and the same on the
`Mem`'s footprint but its pages, whose cells are `f`; `TABLE` now `tb'`, held and off the `Mem`'s
regions. -/
theorem MemHeld.cells (H : MemHeld σ d ma hm x tb) (hk : Kept d d')
    (hag : ∀ p, memFoot ma hm x p → ¬ InRegions (pageRegs hm.pg x.pages) p →
      d'.get? p = d.get? p)
    {f : Nat → Cell} (hcells : ∀ k < pageCells * x.pages, CellAt d' (cellAddr hm.pg k) (f k))
    (hfresh : ∀ k, pageCells * x.pages ≤ k → f k = Cell.unwritten)
    (htab : DlogTableAt σ d' tb') (hoff : OffTable tb' (memRegions ma hm x))
    (hemp : hm.t.mask = 0 → OffTable tb' [(hm.ctrl, 16)]) :
    MemHeld σ d' ma hm { x with cells := f } tb' := by
  have hDj : Disjoint ((ma, memBytes) :: hm.blocks x) := by
    have := H.disj
    unfold memRegions at this
    exact this
  have pageB : ∀ {q}, q ∈ pageRegs hm.pg x.pages → q ∈ hm.blocks x := fun hq ↦
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq)
  -- the links' static empty group, when the table is empty
  have hEmpty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ GotApart hm.ctrl 16 ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages,
      Apart hm.ctrl 16 q.1 q.2 := fun h0 q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hEmpty h0).2.2.2.2 _ List.mem_cons_self
    · exact (hEmpty h0).2.2.2.2 q (List.mem_cons_of_mem _ (pageB hq))
  have hagM : AgreeAt d d' ma memBytes := AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨_, List.mem_cons_self, hp⟩) fun ⟨q, hq, hin⟩ ↦
      not_inRange_both (pages_apart hDj hq List.mem_cons_self)
        (hDj.1 q (List.mem_cons_of_mem _ (pageB hq))) (hDj.1 _ List.mem_cons_self) hin hp
  have hcnt : WordAt d' (ma + 760#64) 4 x.counts :=
    SegWalk.wAgreeLit 760 H.full.mem.counts hagM (by decide)
  have hfull : MemFullAt d' ma hm { x with cells := f } :=
    H.full.agree_cells hDj (fun h0 ↦ ⟨(hEmpty h0).1, (hEmpty h0).2.1⟩) hEp
      (fun p h1 h2 _ ↦ hag p h1 h2) hcells hfresh hcnt
  refine {
    full := hfull
    mapped := fun i hi ↦ hk _ (H.mapped i hi)
    live := fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi), (H.live b hb).2.2⟩
    table := htab
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := hoff
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := H.liveOff
    empty := ⟨fun ctrl hc h0 ↦ ?_, hemp⟩ }
  -- the empty group: the header's words are the `Mem`'s, so the group is `hm`'s
  have hc' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
    SegWalk.wAgreeLit 696 hc (fun i hi ↦ (hagM i hi).symm) (by decide)
  have h0' : WordAt d (ma + 704#64) 8 0 :=
    SegWalk.wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
  obtain ⟨hw1, hw2⟩ := links_words H.full
  have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
  have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc')).symm
  subst hctrl
  obtain ⟨hnw, hby, hno, hgot, hap⟩ := hEmpty hmask
  refine ⟨hnw, SegWalk.BytesAt.agree hby (AgreeAt.of_inRange fun p hp ↦
    hag p (.inr ⟨hmask, by simpa using hp⟩) fun ⟨q, hq, hin⟩ ↦ ?_), hno, hgot, hap⟩
  exact not_inRange_both (hEp hmask q (List.mem_cons_of_mem _ hq)) hnw
    (hDj.1 q (List.mem_cons_of_mem _ (pageB hq))) (by simpa using hp) hin

end

/-! ## A dispatch's bytes -/

section
variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own nb : List Region}
  {Wp : BitVec 64 → Prop} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- **The constant data is safe.** -/
theorem ConstRead.safe {lv : List Region} (hL : Layout c) (hso : Sofar c σ lv tb d)
    (henv : RunEnv c σ tb d) (hargs : ArgsEnv c σ d) {q : BitVec 64} (hq : ConstRead c q) :
    Safe c σ d q := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq
  · exact RunFoot.safe hL hso henv (.inl hq)
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inl hq))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inl hq)))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  · exact RunFoot.safe hL hso henv (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  · exact ArgsFoot.safe hargs hq

/-- **The constant data is none of `TABLE`'s memory** (`hro`: the constant pools and
`Prediction::args`' data, `MergeKeep.roTable`). -/
theorem ConstRead.notTable (henv : RunEnv c σ tb d)
    (hro : ∀ q, (∃ r ∈ runRoData, InRange (addrOf r.1) r.2.length q) ∨ ArgsFoot q →
      ¬ TableMem tb q) {q : BitVec 64} (hq : ConstRead c q) : ¬ TableMem tb q := by
  have ht := henv.table.1
  have mem : ∀ l ∈ lookupLabels, (addrOf l, 16) ∈ constRegs := fun l hl ↦
    List.mem_append_left _ (List.mem_map_of_mem hl)
  rcases hq with hq | ⟨r, hr, hq⟩ | (⟨l, hl, hq⟩ | hq) | hq | ⟨r, hr, hq⟩ | hq | hq
  · exact (henv.readsOk q hq).2.2.2
  · exact OffTable.notMem henv.roTable ht hr (henv.ro r hr).2.1 hq
  · exact OffTable.notMem henv.constsTable ht (mem l hl) (henv.consts.1.1 l hl).2.2.1 hq
  · exact OffTable.notMem henv.constsTable (r := (addrOf Field.Inv.frobLabel, 6144)) ht
      (List.mem_append_right _ List.mem_cons_self) henv.consts.1.2.2.1 hq
  · exact OffTable.notMem henv.constsTable (r := (addrOf vtableLabel + 32#64, 8)) ht
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) henv.consts.2.2.1.1 hq
  · exact OffTable.notMem henv.errConsts.2 ht hr (henv.errConsts.1.2 r hr).1 hq
  · exact hro q (.inl hq)
  · exact hro q (.inr hq)

/-- **The pages are the ones `pg` names.** -/
theorem pg_eq {hm : MemHdrs} {x : Mem GPow} (hM : MemFullAt d c.ma hm x)
    (hpg : PgIs c d x.pages pg) : ∀ i < x.pages, pg i = hm.pg i := fun i hi ↦
  BitVec.eq_of_toNat_eq ((hpg hm.pt.ptr hM.mem.pages.hdr.2 i hi).2.symm.trans
    (hM.mem.pages.ptr i hi).2)

omit [Host] in
theorem pageRegs_congr {pg pg' : Nat → BitVec 64} {m : Nat} (h : ∀ i < m, pg i = pg' i) :
    pageRegs pg m = pageRegs pg' m := by
  unfold pageRegs
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

omit [Host] in
/-- A cell's address in pages that agree. -/
theorem cellAddr_congr {pg pg' : Nat → BitVec 64} {m k : Nat} (h : ∀ i < m, pg i = pg' i)
    (hk : k < pageCells * m) : cellAddr pg k = cellAddr pg' k := by
  unfold SegRun.cellAddr
  rw [h _ (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk)]

/-- **The pages are blocks of the objects'.** -/
theorem ObjsHeld.pages_in (h : ObjsHeld c σ tb d yp es bl) (hpg : PgIs c d yp.1.pages pg) :
    ∀ q ∈ pageRegs pg yp.1.pages, q ∈ bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, -, -, -, -, -, -, hbl, -⟩ := h
  intro q hq
  rw [pageRegs_congr (m := yp.1.pages) (pg' := hm.pg) (pg_eq (x := gless yp.1) hM.full hpg)] at hq
  have : q ∈ hm.blocks (gless yp.1) :=
    (hm.blocks_perm (gless yp.1)).mem_iff.mpr (List.mem_append_left _ hq)
  rw [hbl]
  simp [this]

/-- **What the segments write** is the outputs' block or a page's, `pg`'s pages not wrapping. -/
theorem worker_in {m : Nat} (hnw : ∀ i < m, NoWrap (pg i) pageBytes) {q : BitVec 64}
    (h : WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg m q) :
    InRange (outBlock c n ob).1 (outBlock c n ob).2 q ∨ InRegions (pageRegs pg m) q := by
  rcases h with ⟨j, -, hj, hin⟩ | ⟨j, -, -, k, hk, -, hin⟩
  · left
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    have hle : outBytes * (j + 1) ≤ outBytes * segmentCount n c.threads :=
      Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add, Nat.mul_one] at hle
    unfold SegRun.slot
    exact inRange_off (show outBytes * j + i < outBytes * segmentCount n c.threads by omega)
  · refine .inr ⟨_, page_mem hk, cell_in_page (hnw _ ?_) hin⟩
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact hk

omit [Host] in
/-- Segment `j` owns the cells the model says (`Prediction.Owns`). -/
theorem segOwn_iff {s : WalkState GPow} {bs : List Nat} {j k : Nat} :
    SegRun.segOwn (SegRun.seg0 s p bs j) k = true ↔
      p.Owns (bs.getD j 0) (bs.getD (j + 1) 0) k := by
  simp only [SegRun.segOwn, SegRun.seg0, ProverAsm.Model.Segments.segInit,
    ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    Prediction.Owns]

/-- **The table's new blocks hold no good byte.** -/
theorem LaunchEff.built (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d') :
    ∀ b ∈ Hints.tableNew tb tb', 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → ¬ Good σ d q := fun b hb ↦ by
  obtain ⟨g, e, hx⟩ := mem_tableNew hb
  obtain ⟨hp, hq⟩ := E.fresh b (table_live E.table e hx) (E.tableNew b hb)
  exact ⟨hp, fun q hin hg ↦ (hq q hin).elim hg.1 (isSome_isNone hg.2)⟩

/-- **A safe byte the dispatch does not write** is kept. -/
theorem LaunchEff.safe_same (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    {q : BitVec 64} (hs : Safe c σ d q) (ht : ¬ TableMem tb q) (hp : ¬ Wp q)
    (hw : ¬ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q) :
    d'.get? q = d.get? q :=
  E.same q fun h ↦ by
    rcases h with h | h | h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch h)
    · exact hw h
    · exact ht (tableMem_old E.step (fun b hb ↦ (E.built b hb).2) hs.1 h)
    · exact hp h
    · exact isSome_isNone hs.1.2 h

/-- **What a dispatch keeps**, beside the frame: the function's blocks but the outputs', the
objects' blocks but the pages, the objects, the constant data and the links' static empty group. -/
structure LaunchAgree (c : Ctx) (yp : WalkState GPow) (n : Nat) (ob : BitVec 64)
    (pg : Nat → BitVec 64) (bl own : List Region) (d d' : DataMem) : Prop where
  own : ∀ x ∈ own, x ≠ outBlock c n ob → ∀ q, InRange x.1 x.2 q → d'.get? q = d.get? q
  bl : ∀ x ∈ bl, ∀ q, InRange x.1 x.2 q → ¬ InRegions (pageRegs pg yp.1.pages) q →
    d'.get? q = d.get? q
  objs : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q
  consts : ∀ q, ConstRead c q → d'.get? q = d.get? q
  group : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat →
    WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q

theorem LaunchKeep.agree (hL : Layout c)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hso : Sofar c σ (bl ++ own) tb d) (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (hP : PoolOff c (bl ++ own) d Wp) : LaunchAgree c yp n ob pg bl own d d' := by
  obtain ⟨Dbl, Down, Dx⟩ := LoopEntry.disjoint_append_iff.mp hK.keep.disj
  obtain ⟨D5b, -, X5⟩ := LoopEntry.disjoint_append_iff.mp hK.keep.objs.1
  obtain ⟨D5, -, X5b⟩ := LoopEntry.disjoint_append_iff.mp D5b
  have hpgs := hK.objs.pages_in hK.pages
  have hpnw : ∀ i < yp.1.pages, NoWrap (pg i) pageBytes := fun i hi ↦
    Dbl.1 _ (hpgs _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hlv : ∀ x ∈ bl ++ own, x ∈ σ.live := fun x hx ↦ hso.live_of_lv hx
  have off : ∀ q, ¬ InRange (outBlock c n ob).1 (outBlock c n ob).2 q →
      ¬ InRegions (pageRegs pg yp.1.pages) q →
      ¬ WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q :=
    fun q h1 h2 h ↦ (worker_in hpnw h).elim h1 h2
  have obj5 : ∀ r ∈ objRegions c, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes),
      (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] := fun r hr ↦ List.mem_cons_of_mem _ hr
  refine ⟨fun x hx hne q hq ↦ ?_, fun x hx q hq hnp ↦ ?_, fun r hr q hq ↦ ?_, fun q hq ↦ ?_,
    fun ctrl h1 h2 q hq ↦ ?_⟩
  · -- a block of the function's
    have hx' := List.mem_append_right bl hx
    refine E.safe_same (hso.live_safe (hlv x hx') hq)
      (hso.wOk q (.inr ⟨x, List.mem_append_right _ hx', hq⟩)).2.1
      (fun hw ↦ (hP q hw).2.1 ⟨x, List.mem_append_right _ hx', hq⟩) (off q ?_ ?_)
    · exact fun h ↦ not_inRange_both (apart_of_ne Down.2 hx hK.keep.out hne) (Down.1 x hx)
        (Down.1 _ hK.keep.out) hq h
    · rintro ⟨y, hy, h⟩
      exact not_inRange_both (Dx y (hpgs y hy) x hx) (Dbl.1 y (hpgs y hy)) (Down.1 x hx) h hq
  · -- a block of the objects', off the pages
    have hx' := List.mem_append_left own hx
    refine E.safe_same (hso.live_safe (hlv x hx') hq)
      (hso.wOk q (.inr ⟨x, List.mem_append_right _ hx', hq⟩)).2.1
      (fun hw ↦ (hP q hw).2.1 ⟨x, List.mem_append_right _ hx', hq⟩) (off q ?_ hnp)
    exact fun h ↦ not_inRange_both (Dx x hx _ hK.keep.out) (Dbl.1 x hx) (Down.1 _ hK.keep.out) hq h
  · -- an object
    refine E.safe_same (hso.obj_safe hL hr hq)
      (hso.wOk q (.inr ⟨r, List.mem_append_left _ hr, hq⟩)).2.1
      (fun hw ↦ (hP q hw).2.1 ⟨r, List.mem_append_left _ hr, hq⟩) (off q ?_ ?_)
    · exact fun h ↦ not_inRange_both (X5 r (List.mem_append_left _ (obj5 r hr)) _ hK.keep.out)
        (D5.1 r (obj5 r hr)) (Down.1 _ hK.keep.out) hq h
    · rintro ⟨y, hy, h⟩
      exact not_inRange_both (X5b r (obj5 r hr) y (hpgs y hy)) (D5.1 r (obj5 r hr))
        (Dbl.1 y (hpgs y hy)) hq h
  · -- the constant data
    refine E.safe_same (hq.safe hL hso hK.keep.env.1 hK.keep.env.2)
      (hq.notTable hK.keep.env.1 hK.keep.roTable) (fun hw ↦ (hP q hw).1 hq) (off q ?_ ?_)
    · exact hso.lv_not_constRead hpre (List.mem_append_right _ hK.keep.out) hq
    · rintro ⟨y, hy, h⟩
      exact hso.lv_not_constRead hpre (List.mem_append_left _ (hpgs y hy)) hq h
  · -- the links' static empty group
    obtain ⟨hm, -, -, -, -, -, -, hM, -, -, -, -, -, -, -, hEG⟩ := id hK.objs
    obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
    obtain ⟨hw1, hw2⟩ := links_words hM.full
    have hmask : hm.t.mask = 0 := wordAt_eq hw2 h2
    have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 h1)).symm
    have hlv' : ∀ x ∈ bl ++ own, ¬ InRange x.1 x.2 q := fun x hx hin ↦
      not_inRange_both (a5 x (List.mem_append_left _ (List.mem_cons_of_mem _ (hlv x hx)))) a1
        (hK.keep.disj.1 x hx) hq hin
    refine E.safe_same (ObjsFoot.safe hL hso hK.keep.env.1 hK.objs
      (fun r hr ↦ hlv r (List.mem_append_left _ hr))
      (.inr (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1, h2, hq⟩))))))) ?_
      (fun hw ↦ (hP q hw).2.2 ctrl h1 h2 hq) (off q ?_ ?_)
    · rw [hctrl] at hq a1
      exact OffTable.notMem (hM.empty.2 hmask) hK.keep.env.1.table.1 List.mem_cons_self a1 hq
    · exact hlv' _ (List.mem_append_right _ hK.keep.out)
    · rintro ⟨y, hy, h⟩
      exact hlv' y (List.mem_append_left _ (hpgs y hy)) h

end

/-! ## The segments' cells -/

/-- **A cell a segment owns is in the pages** `m.reserve(reach)` left (`segments.rs:246`): the
predicted frames lie below the heap at the loop's start, the predicted heaps up to `reach`. -/
theorem Pass.owns_lt [Kraken.Labels] {c : Ctx} {s t v yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} (hp : Pass c s t p n v)
    (hyp : yp = (ProverAsm.Model.Segments.execDriver c.plan).prepare v
      (ProverAsm.Model.Segments.reach p n)) {j : Nat} (hj : j < segmentCount n c.threads) {k : Nat}
    (h : p.Owns ((Pass.bs n c.threads).getD j 0) ((Pass.bs n c.threads).getD (j + 1) 0) k) :
    k < pageCells * yp.1.pages := by
  obtain ⟨u, _, hsu, -, hat2, hq, -⟩ := ProverAsm.Model.Segments.prep_ready hp.prep
  obtain ⟨-, hres, -, -⟩ := ProverAsm.Model.Segments.qualifies_eq_true.mp hq
  have hres' : ProverAsm.Model.Segments.Reserved p n t.2.1.nextFree := hres
  have hnf : t.2.1.nextFree ≤ p.at2.nextFree := by
    rw [hat2]
    exact ProverAsm.Model.Segments.Reaches.nextFree_le (ProverAsm.Model.Execute.arms GPow) hsu
  have hn : 5 < n := (ProverAsm.Model.Segments.prep_segs hp.prep).2
  have hb : (Pass.bs n c.threads).getD (j + 1) 0 =
      ProverAsm.Model.Segments.bound n (segmentCount n c.threads) (j + 1) :=
    ProverAsm.Model.Segments.bounds_getD hj
  have hle := ProverAsm.Model.Segments.bound_le_last (n := n) (j := j + 1)
    (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) hn hj
  rw [hb] at h
  generalize ProverAsm.Model.Segments.bound n (segmentCount n c.threads) (j + 1) = b at h hle
  have hf := ProverAsm.Model.Segments.Prediction.start_fp_le hres' (by omega) (k := b) (by omega)
  have hr := ProverAsm.Model.Segments.Prediction.start_nextFree_le_reach p (n := n) (k := b)
    (by omega)
  have hrn : p.at2.nextFree ≤ ProverAsm.Model.Segments.reach p n := Nat.le_add_right _ _
  have hpg : ProverAsm.Model.Segments.reach p n / 65536 + 1 ≤ yp.1.pages := by
    subst hyp
    exact Nat.le_max_right _ _
  have hlow : ProverAsm.Model.Segments.low = 65536 := rfl
  unfold Prediction.Owns at h
  unfold pageCells
  rw [hlow] at h
  omega

section
variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {d : DataMem}

/-- A cell of the pages lies in a block of the objects'. -/
theorem LaunchKeep.cell_in (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) {k : Nat}
    (hk : k < pageCells * yp.1.pages) {q : BitVec 64} (hq : InRange (cellAddr pg k) 32 q) :
    InRegions (bl ++ own) q := by
  have hy := hK.objs.pages_in hK.pages _ (page_mem (pg := pg) hk)
  exact ⟨_, List.mem_append_left _ hy, cell_in_page
    (hK.keep.disj.1 _ (List.mem_append_left _ hy)) hq⟩

/-- **What the segments write lies in the call's blocks.** -/
theorem LaunchKeep.workerW_in (hK : LaunchKeep c yp p n ob pg es bl own σ tb d) {q : BitVec 64}
    (h : WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg yp.1.pages q) :
    InRegions (bl ++ own) q := by
  have hpgs := hK.objs.pages_in hK.pages
  rcases worker_in (fun i hi ↦ hK.keep.disj.1 _ (List.mem_append_left _
    (hpgs _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))) h with h | ⟨y, hy, h⟩
  · exact ⟨_, List.mem_append_right _ hK.keep.out, h⟩
  · exact ⟨y, List.mem_append_left _ (hpgs y hy), h⟩

end

/-- The source of a byte handed out, nothing given: the runtime's or unmapped. -/
theorem handed_src [Kraken.Labels] {S m : Nat} {σ σ' : RtState} {a : BitVec 64} {m0 m1 : MachineData}
    (h : Handed S σ σ' (fun _ ↦ False) m0 m1 a m) {q : BitVec 64} (hq : InRange a m q) :
    σ.own q ∨ (m0.dmem.get? q).isNone := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hq
  exact (h.2.2 i hi).1.elim .inl fun h ↦ h.elim .inr False.elim

/-! ## What a dispatch keeps -/

section
variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own nb : List Region}
  {Wp : BitVec 64 → Prop} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- **The objects after a dispatch**: they hold `yp` with the cells the pages hold. -/
theorem LaunchKeep.objsCells (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb d)
    (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (A : LaunchAgree c yp n ob pg bl own d d') : ObjsCells c yp pg es bl σ' tb' d' := by
  intro f hf hfr
  -- the runtime stepped, memory fixed
  have hS : Step c σ d σ' d := ⟨fun _ h ↦ h, fun _ _ ↦ rfl, E.own, E.live, E.fresh⟩
  have hlv : ∀ x ∈ bl, x ∈ σ.live := fun x hx ↦ hso.live_of_lv (List.mem_append_left _ hx)
  have hgO : ∀ q, ObjsFoot c tb d bl q → Good σ d q := fun q hq ↦
    (ObjsFoot.safe hL hso hK.keep.env.1 hK.objs hlv hq).1
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk', hM, hR, hE, h240, hRS, hV, hH, hbl, hEG⟩ :=
    hK.objs.swap hS
  have hpge := pg_eq (x := gless yp.1) hM.full hK.pages
  have hpr : pageRegs pg yp.1.pages = pageRegs hm.pg yp.1.pages := pageRegs_congr hpge
  have hbD : Disjoint bl := (LoopEntry.disjoint_append_iff.mp hK.keep.disj).1
  have pageB : ∀ {q}, q ∈ pageRegs hm.pg yp.1.pages → q ∈ hm.blocks (gless yp.1) := fun hq ↦
    (hm.blocks_perm (gless yp.1)).mem_iff.mpr (List.mem_append_left _ hq)
  have hmb : ∀ x ∈ hm.blocks (gless yp.1), x ∈ bl := fun x hx ↦ by rw [hbl]; simp [hx]
  -- the objects' blocks but the `Mem`'s, apart from the pages
  have hrest : ∀ L : List Region, (∀ r ∈ L, r ∈ hs.block 40 ++ (hc.block 4 ++
      (rowSetBlocks rh ++ hk'.block lanesBytes))) → ∀ q, InRegions L q → d'.get? q = d.get? q := by
    intro L hL' q ⟨r, hr, hin⟩
    have hr' := hL' r hr
    have hb2 : bl = hm.blocks (gless yp.1) ++ (hs.block 40 ++ (hc.block 4 ++
        (rowSetBlocks rh ++ hk'.block lanesBytes))) := by rw [hbl]; simp only [List.append_assoc]
    have hrb : r ∈ bl := by rw [hb2]; exact List.mem_append_right _ hr'
    refine A.bl r hrb q hin fun ⟨y, hy, h⟩ ↦ ?_
    rw [hpr] at hy
    have hD2 := hbD.2
    rw [hb2] at hD2
    exact not_inRange_both ((List.pairwise_append.mp hD2).2.2 y (pageB hy) r hr')
      (hbD.1 y (hmb y (pageB hy))) (hbD.1 r hrb) h hin
  have hra : ∀ o i, o + i < 288 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    A.objs (c.ra, runBytes) (by simp [objRegions]) _ (inRange_off h)
  have hma : ∀ o i, o + i < 768 → d'.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    A.objs (c.ma, memBytes) (by simp [objRegions]) _ (inRange_off h)
  have hbT := E.built
  refine ⟨hm, hs, ent, hc, pcs, rh, hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbl, ?_⟩
  · -- the `Mem`
    have hgM : ∀ q, memFoot c.ma hm (gless yp.1) q → Good σ d q := by
      rintro q (⟨r, hr, hin⟩ | ⟨hz, hin⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hgO q (.inl hin)
        · exact hgO q (.inr (.inr (.inr (.inl ⟨r, hmb r hr, hin⟩))))
      · obtain ⟨hl1, hl2⟩ := links_words hM.full
        rw [hz] at hl2
        exact hgO q (.inr (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, hl1, hl2, hin⟩))))))
    refine MemHeld.cells hM (x := gless yp.1) (f := f) E.kept (fun q hq hnp ↦ ?_) (fun k hk ↦ ?_) hfr
      E.table (OffTable.built hM.offTable E.step hbT (fun r hr ↦ ?_) fun r hr q hq ↦ hgM q (.inl ⟨r, hr, hq⟩))
      fun hz ↦ OffTable.built (hM.empty.2 hz) E.step hbT (fun r hr ↦ ?_) fun r hr q hq ↦ ?_
    · rcases hq with ⟨r, hr, hin⟩ | ⟨hz, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact A.objs (c.ma, memBytes) (by simp [objRegions]) q hin
        · exact A.bl r (hmb r hr) q hin fun h ↦ hnp (by rw [hpr] at h; exact h)
      · obtain ⟨hl1, hl2⟩ := links_words hM.full
        rw [hz] at hl2
        exact A.group hm.ctrl hl1 hl2 q hin
    · rw [← cellAddr_congr hpge hk]
      exact hf k hk
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.succ_pos _
      · exact hM.pos r hr
    · rw [List.mem_singleton] at hr
      subst hr
      exact Nat.succ_pos _
    · rw [List.mem_singleton] at hr
      subst hr
      exact hgM q (.inr ⟨hz, hq⟩)
  · -- the `Run`
    refine hR.agree (AgreeAt.of_inRange fun q hq ↦ A.objs (c.ra, runBytes) (by simp [objRegions]) q hq)
      (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
    · exact hrest (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj)
    · exact hrest (hc.block 4) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨c.K.entries_frame d d' _ _ (hE i hi).1 fun q hq ↦ A.consts q (.inl hq),
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦
        hrest (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · -- the profile's `None`
    exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk ↦ ?_
    obtain ⟨m, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hrest ((rh[j]'hj).outer.block 24) (fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk)
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · -- the steps' `Vec`
    exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange fun q hq ↦
      A.objs (c.la, 24) (by simp [objRegions]) q hq)
  · -- the steps
    refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun q hq ↦ ?_
    rcases hq with hq | hq
    · exact A.objs (c.la, 24) (by simp [objRegions]) q hq
    · exact hrest _ (fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) q hq
  · -- the links' static empty group
    intro ctrl h1 h2
    have h1' : WordAt d (c.ma + 696#64) 8 ctrl.toNat :=
      WordAt.of_agree h1 fun i hi ↦ (hma 696 i (by omega)).symm
    have h2' : WordAt d (c.ma + 704#64) 8 0 :=
      WordAt.of_agree h2 fun i hi ↦ (hma 704 i (by omega)).symm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, a3, a4, a5⟩
    rw [A.group ctrl h1' h2' _ (inRange_off0 (by simpa using hi))]
    exact a2 i hi

/-- **The cells no segment owns stay `yp`'s.** -/
theorem LaunchKeep.cellsRest (hso : Sofar c σ (bl ++ own) tb d)
    (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (hP : PoolOff c (bl ++ own) d Wp) : CellsRest c yp p n pg d' := by
  intro k hk hno
  obtain ⟨Dbl, Down, Dx⟩ := LoopEntry.disjoint_append_iff.mp hK.keep.disj
  have hpgs := hK.objs.pages_in hK.pages
  have hpin : ∀ i < yp.1.pages, (pg i, pageBytes) ∈ bl := fun i hi ↦
    hpgs _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hpnw : ∀ i < yp.1.pages, NoWrap (pg i) pageBytes := fun i hi ↦ Dbl.1 _ (hpin i hi)
  obtain ⟨hm, -, -, -, -, -, -, hM, -, -, -, -, -, -, -, -⟩ := hK.objs
  have hpge := pg_eq (x := gless yp.1) hM.full hK.pages
  -- the pages are pairwise apart, at two indices
  have hpap : ∀ i < yp.1.pages, ∀ j < yp.1.pages, i ≠ j →
      Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells) := by
    have hD : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
        (pageRegs hm.pg yp.1.pages) := by
      have h1 : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2) (hm.blocks (gless yp.1)) :=
        (List.pairwise_cons.mp hM.disj.2).2
      have h2 := (hm.blocks_perm (gless yp.1)).pairwise h1 fun hab ↦ apart_symm hab
      exact (List.pairwise_append.mp h2).1
    unfold pageRegs at hD
    rw [List.pairwise_map, List.pairwise_iff_getElem] at hD
    have lt : ∀ i j, i < j → j < yp.1.pages →
        Apart (pg i) (cellBytes * pageCells) (pg j) (cellBytes * pageCells) := fun i j h hj ↦ by
      have := hD i j (by simp; omega) (by simpa using hj) h
      simp only [List.getElem_range] at this
      rw [hpge i (by show i < yp.1.pages; omega), hpge j hj]
      exact this
    intro i hi j hj hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact lt i j h hj
    · exact apart_symm (lt j i h hi)
  have hkp : k / pageCells < yp.1.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
  have hy : (pg (k / pageCells), pageBytes) ∈ bl := hpin _ hkp
  have hc0 : CellAt d (cellAddr pg k) (yp.1.cells k) := by
    rw [cellAddr_congr hpge hk]
    exact hM.full.mem.pages.cell k hk
  refine SegWalk.CellAt.agree hc0 (AgreeAt.of_inRange fun q hq ↦ ?_)
  have hqp : InRange (pg (k / pageCells)) pageBytes q := cell_in_page (hpnw _ hkp) hq
  have hx' := List.mem_append_left own hy
  refine E.safe_same (hso.live_safe (hso.live_of_lv hx') hqp)
    (hso.wOk q (.inr ⟨_, List.mem_append_right _ hx', hqp⟩)).2.1
    (fun hw ↦ (hP q hw).2.1 ⟨_, List.mem_append_right _ hx', hqp⟩) ?_
  rintro (⟨j, h1, hj, hin⟩ | ⟨j, -, hj, k', hk', ho, hin⟩)
  · -- an output's slot: the outputs' block
    have hs : WorkerW yp p (Pass.bs n c.threads) ob 0 (segmentCount n c.threads) pg 0 q :=
      .inl ⟨j, h1, hj, hin⟩
    rcases worker_in (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hs with h | ⟨y, hy', -⟩
    · exact not_inRange_both (Dx _ hy _ hK.keep.out) (Dbl.1 _ hy) (Down.1 _ hK.keep.out) hqp h
    · simp [pageRegs] at hy'
  · -- another cell
    have hne : k' ≠ k := fun e ↦ hno j hj (e ▸ segOwn_iff.mp ho)
    have hap := cellsApart_of_pages hpnw hpap hk' hk hne
    have hnwc : ∀ m < pageCells * yp.1.pages, NoWrap (cellAddr pg m) cellBytes := fun m hm' ↦ by
      have hmp : m / pageCells < yp.1.pages := by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hm'
      have h1 := hpnw _ hmp
      have hmod := Nat.mod_lt m (show 0 < pageCells by decide)
      unfold NoWrap pageBytes at h1
      unfold NoWrap SegRun.cellAddr
      unfold cellBytes pageCells at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 32 * (m % 65536) < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact not_inRange_both hap (hnwc k' hk') (hnwc k hk) hin hq

/-- **The g-power table in the frame stays** across a dispatch. -/
theorem LaunchKeep.tableAt (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (A : LaunchAgree c yp n ob pg bl own d d') :
    ∃ hg, GPowAt d' (c.R + 1744#64) hg yp.1.g ∧ hg.blocks yp.1.g ⊆ own ∧
      ∀ x ∈ hg.blocks yp.1.g, x ≠ outBlock c n ob := by
  obtain ⟨hg, hgA, hgs, hne⟩ := hK.keep.table
  refine ⟨hg, hgA.of_agree fun q hq ↦ ?_, hgs, hne⟩
  rcases hq with hq | ⟨r, hr, hin⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    have hi' : i < 648 := hi
    rw [show c.R + 1744#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (1744 + i) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
    exact E.frame _ (by omega) (by omega)
  · exact A.own r (hgs hr) (hne r hr) q hin

/-- **What the merge needs after a dispatch**, the call's blocks now `own ++ nb`. -/
theorem LaunchKeep.mergeKeep (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb d)
    (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (A : LaunchAgree c yp n ob pg bl own d d')
    (hstk : TableBlocksOffStack tb' (c.virt d') (c.S + segRunFrame)) :
    MergeKeep c yp p n ob bl (own ++ nb) σ' tb' d' := by
  have hG := hK.keep
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → (o + k ≤ 16 ∨ 24 ≤ o) →
      AgreeAt d d' (c.R + BitVec.ofNat 64 o) k := fun hon hav i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact E.frame _ (by omega) (by omega)
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 16 ∨ 24 ≤ o) → WordAt d' (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    WordAt.of_agree hw (fa hon hav)
  have inOwn : ∀ L : List Region, L ⊆ own → (∀ x ∈ L, x ≠ outBlock c n ob) →
      ∀ q, InRegions L q → d'.get? q = d.get? q := fun L hL' hne q ⟨r, hr, hin⟩ ↦
    A.own r (hL' hr) (hne r hr) q hin
  have hsub : own ⊆ own ++ nb := fun _ h ↦ List.mem_append_left _ h
  -- the new blocks: apart from good bytes and from each other
  have hbad : ∀ x ∈ nb, ∀ r : Region, 0 < r.2 → (∀ q, InRange r.1 r.2 q → Good σ d q) →
      Apart r.1 r.2 x.1 x.2 := fun x hx r hr hg ↦ by
    obtain ⟨hl, hn⟩ := E.nb.1 x hx
    obtain ⟨hp, hb⟩ := E.fresh x hl hn
    exact apart_of_inRange hr hp fun q h1 h2 ↦ (hb q h2).elim (hg q h1).1 (isSome_isNone (hg q h1).2)
  have hDn : Disjoint nb := ⟨fun x hx ↦ (E.apart.2.2 x (E.nb.1 x hx).1).2.1, E.nb.2⟩
  have hXn : ∀ r ∈ bl ++ own, ∀ x ∈ nb, Apart r.1 r.2 x.1 x.2 := fun r hr x hx ↦ by
    have hrl := hso.live_of_lv hr
    exact apart_of_ne E.apart.2.1 (E.live r hrl) (E.nb.1 x hx).1 fun e ↦
      (E.nb.1 x hx).2 (e ▸ hrl)
  obtain ⟨hdj, hm1, hm2, hm3⟩ := hG.objs
  have roGood : ∀ q, (∃ r ∈ runRoData, InRange (addrOf r.1) r.2.length q) ∨ ArgsFoot q →
      Good σ d q := by
    rintro q (h | h)
    · exact (RunFoot.safe hL hso hG.env.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))).1
    · exact (ArgsFoot.safe hG.env.2 h).1
  refine ⟨⟨hG.env.1.built hL hso E.own E.live E.kept (fun q hq ↦ hq.elim (A.consts q) fun h ↦ ?_)
      E.step E.table E.built hstk, (hG.env.2.swap E.own).agree E.kept fun q hq ↦
        A.consts q (.inr (.inr (.inr (.inr (.inr (.inr hq))))))⟩, hG.fit, hsub hG.out, ?_, ?_,
    fw hG.segs (by decide) (by decide),
    ⟨fw hG.outVec.1 (by decide) (by decide), fw hG.outVec.2 (by decide) (by decide)⟩, ?_,
    fun q hq ht ↦ hG.roTable q hq
      (tableMem_old E.step (fun b hb ↦ (E.built b hb).2) (roGood q hq) ht), ?_, ?_, ?_, ?_, ?_⟩
  · -- the `Mem`'s plan word
    obtain ⟨i, hi, rfl⟩ := InRange.exists h
    exact A.objs (c.ma, memBytes) (by simp [objRegions]) _ (inRange_off (by show 728 + i < 768; omega))
  · -- the prediction
    obtain ⟨hc, hd, ha, hp, hA, hcs, hds, has, hne⟩ := hG.pred
    refine ⟨hc, hd, ha, hp.agree (fa (by decide) (by decide)) (fun i hi k hk ↦ ?_)
      (fun i hi k hk ↦ ?_), hA.agree (fa (by decide) (by decide)) (fun i hi k hk ↦ ?_),
      List.Subset.trans hcs hsub, List.Subset.trans hds hsub, List.Subset.trans has hsub, hne⟩
    · exact inOwn _ hcs (fun x hx ↦ hne x (by simp [hx])) _ (vec_elem_in hp.cursors hi hk)
    · exact inOwn _ hds (fun x hx ↦ hne x (by simp [hx])) _ (vec_elem_in hp.dcurs hi hk)
    · exact inOwn _ has (fun x hx ↦ hne x (by simp [hx])) _ (vec_elem_in hA.hdr hi hk)
  · -- the bounds
    obtain ⟨bp, h112, h80, hbs, hbo, hne⟩ := hG.bounds
    exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
      fun i hi ↦ WordAt.of_agree (hbs i hi) fun k hk ↦
        A.own _ hbo hne _ (inRange_off (by show 8 * i + k < _; omega)), hsub hbo, hne⟩
  · -- the g-power table
    obtain ⟨hg, hgA, hgs, hne⟩ := hK.tableAt E A
    exact ⟨hg, hgA, List.Subset.trans hgs hsub, hne⟩
  · rw [← List.append_assoc]
    exact LoopEntry.disjoint_append_iff.mpr ⟨hG.disj, hDn, hXn⟩
  · rw [← List.append_assoc]
    refine LoopEntry.disjoint_append_iff.mpr ⟨hdj, hDn, fun r hr x hx ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    swap
    · exact hXn r (List.mem_append_right _ hr) x hx
    rcases List.mem_append.mp hr with hr | hr
    swap
    · exact hXn r (List.mem_append_left _ hr) x hx
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hbad x hx _ (Nat.succ_pos _) fun q hq ↦ hso.stack_good (hso.frame_stack hq)
    · refine hbad x hx r ?_ fun q hq ↦ (hso.obj_safe hL (r := r) hr hq).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  · exact fun i hi ↦ E.kept _ (hm1 i hi)
  · exact fun i hi ↦ E.kept _ (hm2 i hi)
  · exact fun i hi ↦ E.kept _ (hm3 i hi)

/-- **A dispatch keeps the merge's facts**: from `LaunchKeep` at `Launch` and the dispatch's effect,
`RanKeep` at `Ran` for outputs owning blocks `obl j`, which are the new ones, pairwise apart. -/
theorem LaunchKeep.ran (hL : Layout c)
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hso : Sofar c σ (bl ++ own) tb d) (hK : LaunchKeep c yp p n ob pg es bl own σ tb d)
    (E : LaunchEff c yp p n ob pg bl own nb Wp σ tb d σ' tb' d')
    (hP : PoolOff c (bl ++ own) d Wp) (hso' : Sofar c σ' (bl ++ own ++ nb) tb' d')
    {obl : Nat → List Region} (hobl : ∀ j < segmentCount n c.threads, ∀ x ∈ obl j, x ∈ nb)
    (hnb : ∀ x ∈ nb, ∃ j < segmentCount n c.threads, x ∈ obl j)
    (hOd : Disjoint (outsBlocks obl (segmentCount n c.threads))) :
    RanKeep c yp p n ob pg obl es bl (own ++ nb) σ' tb' d' := by
  have A := hK.agree hL hpre hso E hP
  obtain ⟨hg, hgA, hgs, -⟩ := hK.tableAt E A
  refine ⟨hK.mergeKeep hL hso E A fun g e b hb ↦ hso'.stackLive b (table_live E.table e hb),
    hK.objsCells hL hso E A, hK.cellsRest hso E hP, ?_,
    fun j hj x hx e ↦ (E.nb.1 x (hobl j hj x hx)).2 ?_, hOd, fun j hj q hq ⟨x, hx, hin⟩ ↦ ?_,
    ⟨hg, hgA, List.Subset.trans hgs fun _ h ↦ List.mem_append_left _ h, fun j hj x hx h ↦
      (E.nb.1 x (hobl j hj x hx)).2 (hso.live_of_lv (List.mem_append_right _ (hgs h)))⟩, ?_⟩
  · obtain ⟨hm, -, -, -, -, -, -, hM, -⟩ := hK.objs
    exact hM.full.fresh
  · rw [e]
    exact hso.live_of_lv (List.mem_append_right _ hK.keep.out)
  · obtain ⟨hl, hn⟩ := E.nb.1 x (hobl j hj x hx)
    obtain ⟨h1, h2, -⟩ := hK.keep.env.1.kitSafe q hq
    exact ((E.fresh x hl hn).2 q hin).elim h2 (isSome_isNone h1)
  · obtain ⟨h, buf, hH, e1, e2⟩ := hK.held
    refine ⟨h, buf, (hH.agree (fun r hr i hi ↦ ?_) (fun i hi ↦ A.objs (c.ra, runBytes)
      (by simp [objRegions]) _ (countsLen_in hi)) fun q ⟨r, hr, hin⟩ ↦ ?_).sub (fun b ↦ ?_)
      fun b ⟨j, hj, hb⟩ hin ↦ (E.nb.1 b (hobl j hj b hb)).2
        (hso.live_of_lv (List.mem_append_right _ ((hH.mem b).mpr (.inl hin)))), e1, e2⟩
    · have h1 := heldW_le r hr
      have h2 := (by decide : ∀ r ∈ heldW, r.1 + r.2 ≤ 16 ∨ 24 ≤ r.1) r hr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact E.frame _ (by omega) (by omega)
    · refine A.own r (hH.table_sub hr) (fun e ↦ hH.table_ne r hr (e.trans ?_)) q hin
      rw [e1, e2]
    · rw [List.mem_append, hH.mem b, or_false]
      exact or_congr_right ⟨hnb b, fun ⟨j, hj, hb⟩ ↦ hobl j hj b hb⟩

end

#guard_axioms LaunchKeep.ran

end

end ProverX64V3Clmul.Execute.SegRun.Top
