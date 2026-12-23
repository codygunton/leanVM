module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public meta import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `Deref`, `a2`'s first `g_log_below` (x86-64): the walks

The copy `derefA` (`GLog.Contract`): entry `5456`, the key in RBX, the segment in RDI.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(5468, 10625), (5475, 5491), (5477, 10649), (5485, 5491), (5487, 6300), (5490, 5480),
    (5494, 5537), (5513, 5527), (5522, 5552), (5526, 5514), (5532, 5537), (5536, 5507),
    (5544, 6312), (5550, 6305), (5551, 6312), (5555, 6305), (5556, 6312), (6304, 6312)]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 5472, 5480, 5491, 5507, 5514, 5521, 5537, 6305, 6312]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 5456 (sNone [(.rdi, .ptr 1 0)])
sym_walk wT := run code jt cuts 5472 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 5480 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 5491 sNone
sym_walk wG := run code jt cuts 5507 (sGrp .rdx)
sym_walk wB := run code jt cuts 5514 sNone
sym_walk wK := run code jt cuts 5521 (sBkt .r9)
sym_walk wF := run code jt cuts 5537 sNone
sym_walk wR := run code jt cuts 5543 (sNone [])
sym_walk wI := run code jt cuts 5549 (sNone [])


end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA
