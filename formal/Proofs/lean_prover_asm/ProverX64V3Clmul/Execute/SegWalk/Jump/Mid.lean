module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): the state between its pieces

The handler's pieces meet at their entry cuts:

| piece | from | precondition | to | postcondition |
|---|---|---|---|---|
| `cells` (`CellsSpec`) | 4782 | `OpPre` | 4830 / 9593, 9660, 10464 | `CellsDone` / `OutOfMemory` |
| `reads` (`ReadsSpec`) | 4830 | `CellsDone` | 4868 / 10053 | `RowPre` at `readsE`'s machine / its fault |
| `row` (`RowSpec`) | 4868 | `RowPre` | 5153 | `Tail` at `row(4)`'s machine |
| `tail` (`TailSpec`) | 5153 | `Tail` | 9534 / 9580 | `OpNext` at `branchE`'s machine / its fault |
| `taken` (`TakenSpec`) | 5155 | `Tail`, `c ≠ 0` | 9534 / 9580 | `OpNext` at `takenE`'s machine / its fault |

`Mid` (as `Xor`/`Mul`'s `Arith.Mid`, for `Jump`'s writes): RSP `R`, the direction flag clear, the
frame's bytes outside `fw` as at the entry (`OpEnd`); the segment's machine at `s` stepped from the
entry (`SegStep`), the rows' tables in place (`RowsAt`), the machine on its segment (`SegOn`,
`FrameOk`), the frame's words the pieces reload. After the row's push the rows' tables have
changed: `After` has the step with the rows' blocks (`OpStep`, as `OpNext`'s) and the new tables,
`Tail` adds the words the branch reads.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells Fault Plan Run)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff ArithFrame)

@[expose] public section

/-- **The frame's words the handler reads beside `OpPre`'s**, at the entry and kept (outside
`fw`): `Xor`/`Mul`'s (`ArithFrame`: the pending counts' `RawVec` at `176`, the fixups' at `488`,
the program at `88`), and the segment's cache (`496(%rsp)`, the segment's `192`), which
`g_log_below`'s insert takes. -/
def JumpFrame (c : OpCtx) : Prop :=
  ArithFrame c ∧ WordAt c.m0.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat

/-- The cells the op at `c.q` names: `fp + oc`, `fp + od`, `fp + of`. -/
def cellsOf (c : OpCtx) : List Nat :=
  [c.fp + opWord c 4 4, c.fp + opWord c 8 4, c.fp + opWord c 12 4]

/-- The counts the op's three reads return. -/
def cntsOf (c : OpCtx) : List Nat :=
  ProverAsm.Model.Trace.readCountsN (cellsOf c) (ProverAsm.Model.Segments.segCnt c.s)

/-- **The fields of the row the op pushes.** -/
def rowFs (c : OpCtx) : List (Nat × Nat × Nat) := drowFields c.pc c.fp (cntsOf c) c.cnt

/-- The three reads on a machine: `c`, `d`, `f` in `K` and the machine after, or the first
fault. -/
def readsE (s : SegMem GPow) (ac ad af : Nat) : Except Fault ((K × K × K) × SegMem GPow) :=
  (readK s ac).bind fun p1 ↦ (readK p1.2 ad).bind fun p2 ↦ (readK p2.2 af).bind fun p3 ↦
    .ok ((p1.1, p2.1, p3.1), p3.2)

/-- **`jumpRun` split at the reads.** -/
theorem jumpRun_reads (plan : Plan) (ks : Array KeccakState) (r : Run) (ac ad af : Nat)
    (s : SegMem GPow) :
    jumpRun plan ks r ac ad af s = (readsE s ac ad af).bind fun p ↦
      branchE plan ks r p.1.1 p.1.2.1 p.1.2.2 (p.2.row 4) := by
  rw [jumpRun_eq, readsE]
  simp only [ProverAsm.Model.Execute.Except.bind_assoc', ProverAsm.Model.Execute.Except.ok_bind']

/-- **Between the handler's pieces before the row**, at `m`, the segment's machine at `s`: the
handler's end so far (`OpEnd`); the machine stepped from the entry (`SegStep`), the rows' tables
in place, the machine on its segment at `m` (`SegOn`, `FrameOk`), the lookups apart from `TABLE`,
the rows' blocks apart from the machine (`RowsOff`); RSP's alignment, the segment's pointer at
`0(%rsp)`, `JumpFrame`'s words, `fp` at `124(%rsp)`. -/
structure Mid [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb'
  /-- The handler's entry, for chaining a piece's step (`SegStep.trans`). -/
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  pendW : WordAt m.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
  fixW : WordAt m.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat
  progW : WordAt m.dmem (c.R + 88#64) 8 c.prog
  cacheW : WordAt m.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat
  fpW : WordAt m.dmem (c.R + 124#64) 4 c.fp

/-- **At the row's entry** (directive 4868, after the third read): the words `c`, `d`, `f` at
`24(%rsp)`, `160(%rsp)`, `32(%rsp)`, their counts at `64(%rsp)`, `112(%rsp)`, `144(%rsp)`, three
counts pending (`nbump = 3`). -/
structure RowPre [Kraken.Labels] (c : OpCtx) (cv d f : K) (s : SegMem GPow) (m : MachineData) :
    Prop extends Mid c s m where
  cW : WordAt m.dmem (c.R + 24#64) 8 cv.lane.toNat
  dW : WordAt m.dmem (c.R + 160#64) 8 d.lane.toNat
  fW : WordAt m.dmem (c.R + 32#64) 8 f.lane.toNat
  nbump : s.seg.nbump = 3
  k0W : WordAt m.dmem (c.R + 64#64) 4 ((cntsOf c).getD 0 0)
  k1W : WordAt m.dmem (c.R + 112#64) 4 ((cntsOf c).getD 1 0)
  k2W : WordAt m.dmem (c.R + 144#64) 4 ((cntsOf c).getD 2 0)

/-- **The rows' blocks `rs` apart from the segment's machine** in the tables `h`, `s`'s g-power
table and `TABLE` `tb`, and from the callees' stack (`RowsOff` of other tables). -/
structure RowsOffR [Kraken.Labels] (c : OpCtx) (rs : Nat → RowTable) (h : SegHdrs)
    (s : SegMem GPow) (tb : Option GPowHdr) : Prop where
  seg : ∀ b ∈ rowBlocks rs, ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h c.gh s.mem.g,
    Apart b.1 b.2 r.1 r.2
  empty : ∀ b ∈ rowBlocks rs, ∀ e ∈ emptyCtrls h, Apart b.1 b.2 e 16
  table : OffTable tb (rowBlocks rs)
  stack : ∀ b ∈ rowBlocks rs, Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)

/-- **After the row's push**, at `m`, the segment's machine at `s`: the handler's end so far; the
machine and the rows stepped from the entry (`OpStep`, the rows' new tables `rs'` in place, one row
pushed: `RowNew`, its fields `rowFs`), the
machine on its segment at `m`, its frame apart, the rows apart; the frame's words the copies of
`g_log_below` read. `Tail` at 5153, and after each logarithm. -/
structure After [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb' rs', OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      c.W (rowBlocks c.rs) σ' h' s tb' (rowBlocks rs') c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg rs' ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOffR c rs' h' s tb' ∧
    RowNew c.m0.dmem m.dmem c.rs rs' 4 (rowFs c)
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  own : s.seg.own = c.s.seg.own
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  progW : WordAt m.dmem (c.R + 88#64) 8 c.prog
  cacheW : WordAt m.dmem (c.R + 496#64) 8 (c.sa + 192#64).toNat

/-- **At the row's end** (directive 5153), at `m`, the segment's machine at `s`: `After`; `fp` at
`124(%rsp)`, EBP the pc, `c`, `d`, `f` in the frame. -/
structure Tail [Kraken.Labels] (c : OpCtx) (cv d f : K) (s : SegMem GPow) (m : MachineData) :
    Prop extends After c s m where
  fpW : WordAt m.dmem (c.R + 124#64) 4 c.fp
  rbp : (reg m .rbp).toNat % 2 ^ 32 = c.pc
  cW : WordAt m.dmem (c.R + 24#64) 8 cv.lane.toNat
  dW : WordAt m.dmem (c.R + 160#64) 8 d.lane.toNat
  fW : WordAt m.dmem (c.R + 32#64) 8 f.lane.toNat

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
