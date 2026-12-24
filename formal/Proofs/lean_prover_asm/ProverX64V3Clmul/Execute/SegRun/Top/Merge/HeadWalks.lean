module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s head` in `segments::run` (x86-64): the walks from its cuts (`Merge.HeadCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHead := run code jumpTargets headCuts cHead.i cHead.S
sym_walk wAllocA := run code jumpTargets headCuts cAllocA.i cAllocA.S
sym_walk wVecA := run code jumpTargets headCuts cVecA.i cVecA.S
sym_walk wOneA := run code jumpTargets headCuts cOneA.i cOneA.S
sym_walk wSteps := run code jumpTargets headCuts cSteps.i cSteps.S
sym_walk wAllocB := run code jumpTargets headCuts cAllocB.i cAllocB.S
sym_walk wVecB16 := run code jumpTargets headCuts cVecB16.i cVecB16.S
sym_walk wVecB4 := run code jumpTargets headCuts cVecB4.i cVecB4.S
sym_walk wOneB := run code jumpTargets headCuts cOneB.i cOneB.S
sym_walk wCmp := run code jumpTargets headCuts cCmp.i cCmp.S
sym_walk wBcmp := run code jumpTargets headCuts cBcmp.i cBcmp.S

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
