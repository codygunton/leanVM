module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Model
public import ProverAsm.Model.Segments.SegEmits

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): the state between its pieces

The handler's pieces (`pieceAt`, `Arith/Contract.lean`) meet at their entry cuts. Between them
(`Mid`): RSP `R`, the direction flag clear, the frame's bytes outside `fw` as at the entry
(`OpEnd`); the segment's machine at `s` stepped from the entry (`SegStep`), the rows' tables in
place (`RowsAt`), the machine on its segment (`SegOn`, `FrameOk`); the cell `ac` (`96(%rsp)`, `48`) and the
op's tag (`112`), as `.LBB520_821` stores them. `reads` also has `aa` (`32`) and `ab` (`24`).

The model's part of `arithRun` after the back-solve (`readsOut`, `arithVal`): `read a`, `read b`,
`put_counted(c, a ⊕ b)`, `row`. The code stores counts as `u32` and `nbump` as a `u8`, so a
piece's precondition bounds them (`CountsFit`).

The pieces' preconditions, each the previous piece's postcondition:

| entry | precondition |
|---|---|
| `reads` (8895) | `ReadsPre`: `Mid`, `aa`, `ab` at `32`, `24` and in R12D, EBP, R10 the segment, `nbump = 0`, `CountsFit 3` |
| `put` (9167) | `PutPre`: `Mid`, the value in XMM1 (lanes 0, 1) and R14 (lane 2), RSI `ac`, `nbump = 2`, `CountsFit 1` |
| `row` (9257) | `RowPre`: `Mid`, RBX `ac + 1`, `nbump = 2`, `CountsFit 1` |
| back edge (9534) | `Spec`'s: `OpNext` to `rowOut` |
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The rows' blocks apart from the segment's machine** in the tables `h`, `s`'s g-power table
and `TABLE` `tb`: its regions, its empty tables' static groups, `TABLE` and its blocks, the
callees' stack (`OpPre`'s `rowsSeg`, `rowsEmpty`, `rowsTable`, `rowsStack` after a step). -/
structure RowsOff [Kraken.Labels] (c : OpCtx) (h : SegHdrs) (s : SegMem GPow) (tb : Option GPowHdr) :
    Prop where
  seg : ∀ b ∈ rowBlocks c.rs, ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h c.gh s.mem.g,
    Apart b.1 b.2 r.1 r.2
  empty : ∀ b ∈ rowBlocks c.rs, ∀ e ∈ emptyCtrls h, Apart b.1 b.2 e 16
  table : OffTable tb (rowBlocks c.rs)
  stack : ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)

/-- **Between the handler's pieces**, at `m`, the segment's machine at `s`: the handler's end so
far (`OpEnd`); the machine stepped from the entry (`SegStep`: nothing before `row` touches the
rows), the rows' tables in place, the machine on its segment at `m` (`SegOn`, for the next piece's
calls), the frame apart from it (`FrameOk`), the lookups apart from `TABLE`, the rows' blocks
apart from the machine (`RowsOff`); the cell `ac`
and the tag in the frame; RSP's alignment, the segment's pointer at `0(%rsp)` and `ArithFrame`'s words. -/
structure Mid [Kraken.Labels] (c : OpCtx) (isXor : Bool) (ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb'
  /-- The handler's entry, for chaining a piece's step to `step` (`SegStep.trans`): RSP `R`, the
  runtime's live blocks apart, the segment's blocks live. -/
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  /-- The segment's own ranges, which no step of the model changes. -/
  own : s.seg.own = c.s.seg.own
  /-- The entry's own cells in its pages (`HFrame.ownPaged`). -/
  ownPaged : ∀ t, c.s.own t = true → t < pageCells * c.n
  /-- RSP's alignment at the loop (a callee's `SegOn.call`). -/
  align : c.R.toNat % 16 = 0
  /-- The segment's pointer at `0(%rsp)`, which the pieces reload. -/
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  /-- The pending counts' `RawVec` (`176(%rsp)`) and the fixups' (`488`), `ArithFrame`'s words,
  which the pushes pass to `grow_one`. -/
  pendW : WordAt m.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
  fixW : WordAt m.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat
  /-- The cell below `MAX_CELLS` (`cell_at`'s bound). -/
  acLt : ac < maxCells
  acW : WordAt m.dmem (c.R + 96#64) 8 ac
  acW48 : WordAt m.dmem (c.R + 48#64) 8 ac
  tag : WordAt m.dmem (c.R + 112#64) 1 (tagOf isXor)

/-- **The frame's words the handler reads beside `OpPre`'s**, at the entry and kept (outside
`fw`): the pending counts' `RawVec` (`176(%rsp)`, the segment's `48`) and the fixups' (`488`, the
segment's `24`), and the program (`88`, `ExecError::new`'s site at 10501), as the loop's prologue
stores them (directive 12, `movq %rax, 88(%rsp)`; 183 copies it to `128`). -/
def ArithFrame (c : OpCtx) : Prop :=
  WordAt c.m0.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat ∧
    WordAt c.m0.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat ∧
    WordAt c.m0.dmem (c.R + 88#64) 8 c.prog

/-- `read a`, then `read b`: the two words and the machine after. -/
def readsOut (s : SegMem GPow) (aa ab : Nat) : E × E × SegMem GPow :=
  let r1 := s.read aa
  let r2 := r1.2.2.read ab
  (r1.1, r2.1, r2.2.2)

/-- The value `put_counted` writes: the sum for `XOR`, the product for `MUL`. -/
def arithVal (isXor : Bool) (va vb : E) : E := if isXor then va + vb else va * vb

/-- `put_counted`'s count and the row: `bump(c)`, then `row(0 or 1)`. -/
def rowOut (isXor : Bool) (s : SegMem GPow) (ac : Nat) : SegMem GPow :=
  ((s.bump ac).2).row (if isXor then 0 else 1)

/-- **At `reads`' entry** (directive 8895, `.LBB520_1451`): the cells `aa` (`32(%rsp)`, R12) and
`ab` (`24(%rsp)`, RBP). -/
structure ReadsPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c isXor ac s m where
  aaW : WordAt m.dmem (c.R + 32#64) 8 aa
  abW : WordAt m.dmem (c.R + 24#64) 8 ab
  r10 : reg m .r10 = c.sa
  r12 : ((reg m .r12).setWidth 32).toNat = aa
  rbp : ((reg m .rbp).setWidth 32).toNat = ab
  nbump : s.seg.nbump = 0
  fit : CountsFit 3 s

/-- The value's lanes in XMM1 (lanes `0`, `1`, the register's other lanes zero, as a VEX
instruction leaves them) and R14 (lane `2`). -/
def ValRegs (m : MachineData) (v : E) : Prop :=
  lane64 (m.zmms.get512 .mm1) 0 = v.c0.lane.toBitVec ∧
    lane64 (m.zmms.get512 .mm1) 1 = v.c1.lane.toBitVec ∧
    (∀ j, 2 ≤ j → j < 8 → lane64 (m.zmms.get512 .mm1) j = 0) ∧
    reg m .r14 = v.c2.lane.toBitVec

/-- **The two reads' counts** `ks`, before each read, where the reads spilled them: `a`'s at
`144(%rsp)`, `b`'s at `24(%rsp)`; the row takes them. -/
structure CntsAt (c : OpCtx) (ks : Nat × Nat) (m : MachineData) : Prop where
  a : WordAt m.dmem (c.R + 144#64) 8 ks.1
  b : WordAt m.dmem (c.R + 24#64) 8 ks.2
  aLt : ks.1 < 2 ^ 32
  bLt : ks.2 < 2 ^ 32

/-- The counts `read aa`, then `read ab` return from `s`. -/
def cnts2 (s : SegMem GPow) (aa ab : Nat) : Nat × Nat :=
  (segCnt s aa, segCnt (s.read aa).2.2 ab)

/-- **At `put`'s entry** (directive 9167, `.LBB520_1489`): the value `v` in registers. -/
structure PutPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (ac : Nat) (ks : Nat × Nat) (s : SegMem GPow)
    (v : E) (m : MachineData) : Prop extends Mid c isXor ac s m where
  val : ValRegs m v
  rsi : (reg m .rsi).toNat = ac
  cnts : CntsAt c ks m
  nbump : s.seg.nbump = 2
  fit : CountsFit 1 s

/-- **At `row`'s entry** (directive 9257, `.LBB520_1506`): RBX `ac + 1` (`ensure`'s bound). -/
structure RowPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (ac : Nat) (ks : Nat × Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c isXor ac s m where
  rbx : (reg m .rbx).toNat = ac + 1
  cnts : CntsAt c ks m
  nbump : s.seg.nbump = 2
  fit : CountsFit 1 s

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
