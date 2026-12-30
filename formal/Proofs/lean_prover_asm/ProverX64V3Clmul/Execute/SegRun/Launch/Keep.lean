module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverAsm.Model.Execute.Arms
public import ProverAsm.Model.Segments.Ready
public import ProverX64V3Clmul.Execute.LoopEntry
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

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

open ProverX64V3Clmul.Execute.SegRun (slot outBytes cellAddr cellBytes pageCells CellAt PredAt
  ArgsAt SegRan SegRanFix)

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
        SegRanFix c.plan yp p (Pass.bs n c.threads) j ob (obl j) d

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

/-- **The constant data the callees' environment reads**: the plan's shared reads, the walk's
read-only data, the hints' constants, the vtable's word, the error strings, the constant pools,
`Prediction::args`' data. -/
def ConstRead [Host] (c : Ctx) (p : BitVec 64) : Prop :=
  c.K.reads p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨ ConstByte p ∨
    InRange (addrOf vtableLabel + 32#64) 8 p ∨ InRegions errConstRegions p ∨
    (∃ q ∈ runRoData, InRange (addrOf q.1) q.2.length p) ∨ ArgsFoot p

end

public section

/-! ## The constant data -/

section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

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
  rcases hr with ⟨l, -, rfl⟩ | rfl | rfl | rfl <;> exact Nat.succ_pos _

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

end

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr}

end

/-! ## The `Mem` with other cells -/

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb tb' : Option GPowHdr}

end

/-! ## A dispatch's bytes -/

section

variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own nb : List Region}
  {Wp : BitVec 64 → Prop} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}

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

end

/-! ## What a dispatch keeps -/

section

variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {ob : BitVec 64}
  {pg : Nat → BitVec 64} {es : List ProverAsm.Model.Trace.Emit} {bl own nb : List Region}
  {Wp : BitVec 64 → Prop} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}

end

end

end ProverX64V3Clmul.Execute.SegRun.Top
