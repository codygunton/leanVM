module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Heap

/-!
# `walk::<Segment>`'s run since its entry

`Acc c a s eb m`: what the walk did from its entry (`c.m0`, the start `a`) to the loop's state `s`
at `m`, the error's blocks `eb` handed out: memory changed only in the regions the loop writes
(`Ctx.fixedRegs`), the segment's bytes and its own cells in the pages (`segW0`), `TABLE`'s memory
and the callees' stack, besides the start's blocks; the runtime owns only what it owned, what was
unmapped and the start's blocks; the start's live blocks swapped for the segment's and the loop's,
the error's and `TABLE`'s new ones; each block held was the start's, or its bytes were the
runtime's, unmapped or the start's blocks', off the walk's stack (`Origin`). It is
`walk::<Mem>`'s (`WalkMem/Acc.lean`) with the segment's machine beside the loop's objects.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Run WalkState)
open ProverAsm.Model.Segments (SegOut)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

/-- **The walk's start**: the runtime's state, the model's state (`segInterp`'s: memory, the outer
run and Keccak steps, the segment's out), the live blocks the objects own, `bounded_dlog`'s
table. -/
structure Start where
  σ0 : RtState
  x0 : WalkState GPow × SegOut
  bl0 : List Region
  tb0 : Option GPowHdr

/-- **The model's state at the loop's state `s`**: memory and the segment from the segment's
machine, the segment's run and Keccak steps from `s`, the outer run and steps the start's (a
segment's walk leaves them). -/
def xOf (a : Start) (s : LS) : WalkState GPow × SegOut :=
  ((s.mem.mem, a.x0.1.2), (s.r, s.mem.seg, s.ks))

/-- What the walk may write beside the start's blocks, the loop's frame and objects (`fixedRegs`),
`TABLE` and the callees' stack: the segment and its own cells in the pages, which `SegWalkPost`'s
`WalkW` names. -/
def segW0 (c : Ctx) (a : Start) (p : BitVec 64) : Prop :=
  InRange c.sa segBytes p ∨ OwnCells a.x0.2.2.1 c.pg c.n p

/-- Where a block the walk comes to hold may lie: the runtime's at the start, unmapped then, or one
of the start's blocks; not the walk's stack. -/
def Origin (c : Ctx) (a : Start) (p : BitVec 64) : Prop :=
  (a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p) ∧ ¬ scratchRet c.m0 c.S p

/-- The blocks the walk holds at `s`: the segment's, the loop's, the error's `eb` and `TABLE`'s
new ones. -/
def heldBlocks (a : Start) (s : LS) (eb : List Region) : List Region :=
  s.h.blocks ++ s.blocks ++ eb ++ tableNew a.tb0 s.tb

/-- **The run since the entry**, to the loop's state `s` at `m`, the error's blocks `eb`. -/
structure Acc [Kraken.Labels] (c : Ctx) (a : Start) (s : LS) (eb : List Region) (m : MachineData) :
    Prop where
  /-- At the entry: the runtime's live blocks apart, the start's blocks live, the walk's stack,
  `TABLE` in the start's state `tb0`. -/
  start : LiveApart a.σ0 c.m0.dmem ∧ BlocksLive a.σ0 c.m0.dmem a.bl0 ∧ StackOk c.m0 c.S ∧
    walkFrame + 8 ≤ c.S ∧ Hints.DlogTableAt a.σ0 c.m0.dmem a.tb0
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt a.σ0 s.σ (fun p ↦ InRegions c.fixedRegs p ∨
    segW0 c a p ∨ TableMem s.tb p ∨ InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8) p)
    (InRegions a.bl0) c.m0 m
  table : TableStep a.tb0 s.tb
  live : LiveSwap a.σ0 s.σ a.bl0 (heldBlocks a s eb)
  src : ∀ b ∈ heldBlocks a s eb, b ∈ a.bl0 ∨ ∀ i < b.2, Origin c a (b.1 + BitVec.ofNat 64 i)
  /-- The segment's empty tables' control pointers are the static empty group (`EmptyStatic`), as
  at the entry: a step's tables' empty ones are among the last's (`Step.empty`). -/
  empty : EmptyStatic s.h
  /-- The hole stays unmapped since the entry (`Step.hole`). -/
  hole : HoleKept c.m0 m
  /-- The g-power table the start's (`Step.g`). -/
  g : s.mem.mem.g = a.x0.1.1.g
  /-- The program's sites are where they were at the entry (`Held.sites`: a step writes none of their bytes). -/
  sites : ∀ q, sitesFoot m.dmem (BitVec.ofNat 64 c.ph.program.toNat) q → sitesFoot c.m0.dmem (BitVec.ofNat 64 c.ph.program.toNat) q
  /-- The streams' `Vec` is the entry's, the words of its names as there (`Step.names`). -/
  names : (∃ es hc pcs, RunAt c.m0.dmem c.ra s.hs es hc pcs a.x0.2.1) ∧ SameNames s.hs c.m0.dmem m.dmem

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
