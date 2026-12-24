module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s deltas and `ensure` in `segments::run` (x86-64): the walks from its cuts (`Merge.DeltaCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wDelta0 := run code jumpTargets deltaCuts cDelta0.i cDelta0.S
sym_walk wDeltaTest := run code jumpTargets deltaCuts cDeltaTest.i cDeltaTest.S
sym_walk wDeltaGroup := run code jumpTargets deltaCuts cDeltaScan.i cDeltaScan.S
sym_walk wDeltaBucket := run code jumpTargets deltaCuts cDeltaBucket.i cDeltaBucket.S
sym_walk wDeltaPage := run code jumpTargets deltaCuts cDeltaPage.i cDeltaPage.S
sym_walk wDeltaCell := run code jumpTargets deltaCuts cDeltaCell.i cDeltaCell.S
sym_walk wDeltaSub := run code jumpTargets deltaCuts cDeltaSub.i cDeltaSub.S
sym_walk wDeltaNext := run code jumpTargets deltaCuts cDeltaNext.i cDeltaNext.S
sym_walk wEnsure := run code jumpTargets deltaCuts cEnsure.i cEnsure.S

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
