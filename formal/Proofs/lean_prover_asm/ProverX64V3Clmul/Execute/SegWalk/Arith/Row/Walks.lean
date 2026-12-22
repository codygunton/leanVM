module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the walks from the cuts
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [pageCut.i, mulT.tag, xorT.tag, 9665] entry.i entry.S

sym_walk wPage := run code jt [cellCut.i] pageCut.i pageCut.S

sym_walk wCell := run code jt [mulT.tag, xorT.tag] cellCut.i cellCut.S

sym_walk wOver := run code jt [pendCut.i, mulT.tag, xorT.tag] overRet.i overRet.S

sym_walk wPend := run code jt [mulT.tag, xorT.tag] pendCut.i pendCut.S


sym_walk wTagM := run code jt [mulT.loop, mulT.drained] mulT.tag (tagCut mulT.tag).S
sym_walk wLoopM := run code jt [mulT.body, mulT.drained] mulT.loop (loopCut mulT).S
sym_walk wGrownM := run code jt [mulT.body] mulT.grown (grownCut mulT).S
sym_walk wBodyM := run code jt [mulT.loop, mulT.drained] mulT.body (bodyCut mulT).S
sym_walk wDrainedM := run code jt [mulT.mret, mulT.hdr] mulT.drained (drainedCut mulT).S
sym_walk wMretM := run code jt [mulT.pushed, 10657] mulT.mret (mretCut mulT).S
sym_walk wPushedM := run code jt [mulT.hdr] mulT.pushed (pushedCut mulT).S
sym_walk wHdrM := run code jt [mulT.row] mulT.hdr (hdrCut mulT).S
sym_walk wRowM := run code jt [9534] mulT.row (rowCut mulT).S

sym_walk wTagX := run code jt [xorT.loop, xorT.drained] xorT.tag (tagCut xorT.tag).S
sym_walk wLoopX := run code jt [xorT.body, xorT.drained] xorT.loop (loopCut xorT).S
sym_walk wGrownX := run code jt [xorT.body] xorT.grown (grownCut xorT).S
sym_walk wBodyX := run code jt [xorT.loop, xorT.drained] xorT.body (bodyCut xorT).S
sym_walk wDrainedX := run code jt [xorT.mret, xorT.hdr] xorT.drained (drainedCut xorT).S
sym_walk wMretX := run code jt [xorT.pushed, 10657] xorT.mret (mretCut xorT).S
sym_walk wPushedX := run code jt [xorT.hdr] xorT.pushed (pushedCut xorT).S
sym_walk wHdrX := run code jt [xorT.row] xorT.hdr (hdrCut xorT).S
sym_walk wRowX := run code jt [9534] xorT.row (rowCut xorT).S

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
