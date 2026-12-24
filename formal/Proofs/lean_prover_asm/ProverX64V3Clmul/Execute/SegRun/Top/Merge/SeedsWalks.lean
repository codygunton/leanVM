module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s seeds check` in `segments::run` (x86-64): the walks from its cuts (`Merge.SeedsCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wSeeds0 := run code jumpTargets seedCuts cSeeds0.i cSeeds0.S
sym_walk wScan := run code jumpTargets seedCuts cScan.i cScan.S
sym_walk wGroup := run code jumpTargets seedCuts cGroup.i cGroup.S
sym_walk wBucket := run code jumpTargets seedCuts cBucket.i cBucket.S
sym_walk wPage := run code jumpTargets seedCuts cPage.i cPage.S
sym_walk wCell := run code jumpTargets seedCuts cCell.i cCell.S

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
