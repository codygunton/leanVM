module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the walks
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [6826] entry.i entry.S
sym_walk wN1 := run code jt [10534, 7535] n1.i n1.S
sym_walk wM1 := run code jt [10701, p1.i] mret1.i mret1.S
sym_walk wP1 := run code jt [] p1.i p1.S
sym_walk wL1 := run code jt [7535, 6813, 10562] (loopCut 1).i (loopCut 1).S
sym_walk wL2 := run code jt [7535, 6813, 10562] (loopCut 2).i (loopCut 2).S
sym_walk wL3 := run code jt [7535, 6813, 10562] (loopCut 3).i (loopCut 3).S
sym_walk wC2 := run code jt [9713] (c2 2).i (c2 2).S
sym_walk wC3 := run code jt [9713] (c2 3).i (c2 3).S
sym_walk wR2 := run code jt [10709, 7823] (mret2 2).i (mret2 2).S
sym_walk wR3 := run code jt [10709, 7823] (mret2 3).i (mret2 3).S

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
