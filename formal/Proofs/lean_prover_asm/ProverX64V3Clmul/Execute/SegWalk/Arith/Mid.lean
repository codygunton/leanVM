module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Contract

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): the state between its pieces

The handler's pieces (`pieceAt`, `Arith/Contract.lean`) meet at their entry cuts. Between them
(`Mid`): RSP `R`, the direction flag clear, the frame's bytes outside `fw` as at the entry
(`OpEnd`); the segment's machine at `s` stepped from the entry (`SegStep`), the rows' tables in
place (`RowsAt`), the machine on its segment (`SegOn`, `FrameOk`); the cells `aa` (`32(%rsp)`),
`ab` (`24`), `ac` (`96`, `48`) and the op's tag (`112`), each zero-extended to a word as
`.LBB520_821` stores them.

The model's part of `arithRun` after the back-solve (`readsOut`, `arithVal`): `read a`, `read b`,
`put_counted(c, a ⊕ b)`, `row`. The code stores counts as `u32` and `nbump` as a `u8`, so a
piece's precondition bounds them (`CountsFit`).

The pieces' preconditions, each the previous piece's postcondition:

| entry | precondition |
|---|---|
| `reads` (8895) | `ReadsPre`: `Mid`, R10 the segment, R12D `aa`, EBP `ab`, `nbump = 0`, `CountsFit 3` |
| `put` (9167) | `PutPre`: `Mid`, the value in XMM1 (lanes 0, 1) and R14 (lane 2), ESI `ac`, `nbump = 2`, `CountsFit 1` |
| `row` (9257) | `RowPre`: `Mid`, RBX `ac + 1`, `nbump = 2`, `CountsFit 1` |
| back edge (9534) | `Spec`'s: `OpNext` to `rowOut` |
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **Between the handler's pieces**, at `m`, the segment's machine at `s`: the handler's end so
far (`OpEnd`); the machine stepped from the entry (`SegStep`: nothing before `row` touches the
rows), the rows' tables in place, the machine on its segment at `m` (`SegOn`, for the next piece's
calls) and the frame apart from it (`FrameOk`); the cells and the tag in the frame. -/
structure Mid [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb'
  aaW : WordAt m.dmem (c.R + 32#64) 8 aa
  abW : WordAt m.dmem (c.R + 24#64) 8 ab
  acW : WordAt m.dmem (c.R + 96#64) 8 ac
  acW48 : WordAt m.dmem (c.R + 48#64) 8 ac
  tag : WordAt m.dmem (c.R + 112#64) 1 (tagOf isXor)

/-- **The frame's words the handler reads beside `OpPre`'s**, at the entry and kept (outside
`fw`): the pending counts' `RawVec` (`176(%rsp)`, the segment's `48`) and the fixups' (`488`, the
segment's `24`), as the loop's prologue stores them. -/
def ArithFrame (c : OpCtx) : Prop :=
  WordAt c.m0.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat ∧
    WordAt c.m0.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat

/-- **The counts fit**: every cell's count (`(s.slot k).1`, its own or its overlay cell) is at
least `j` below `2^32`, so `j` more bumps do not wrap the code's `u32`. -/
def CountsFit (j : Nat) (s : SegMem GPow) : Prop := ∀ k, (s.slot k).1.count + j < 2 ^ 32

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

/-- **At `reads`' entry** (directive 8895, `.LBB520_1451`). -/
structure ReadsPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c isXor aa ab ac s m where
  r10 : reg m .r10 = c.sa
  r12 : ((reg m .r12).setWidth 32).toNat = aa
  rbp : ((reg m .rbp).setWidth 32).toNat = ab
  nbump : s.seg.nbump = 0
  fit : CountsFit 3 s

/-- The value's lanes in XMM1 (lanes `0`, `1`) and R14 (lane `2`). -/
def ValRegs (m : MachineData) (v : E) : Prop :=
  ((m.zmms.get512 .mm1).extractLsb' 0 64).toNat = v.c0.lane.toNat ∧
    ((m.zmms.get512 .mm1).extractLsb' 64 64).toNat = v.c1.lane.toNat ∧
    (reg m .r14).toNat = v.c2.lane.toNat

/-- **At `put`'s entry** (directive 9167, `.LBB520_1489`): the value `v` in registers. -/
structure PutPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (s : SegMem GPow)
    (v : E) (m : MachineData) : Prop extends Mid c isXor aa ab ac s m where
  val : ValRegs m v
  rsi : ((reg m .rsi).setWidth 32).toNat = ac
  nbump : s.seg.nbump = 2
  fit : CountsFit 1 s

/-- **At `row`'s entry** (directive 9257, `.LBB520_1506`): RBX `ac + 1` (`ensure`'s bound). -/
structure RowPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (s : SegMem GPow)
    (m : MachineData) : Prop extends Mid c isXor aa ab ac s m where
  rbx : (reg m .rbx).toNat = ac + 1
  nbump : s.seg.nbump = 2
  fit : CountsFit 1 s

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
