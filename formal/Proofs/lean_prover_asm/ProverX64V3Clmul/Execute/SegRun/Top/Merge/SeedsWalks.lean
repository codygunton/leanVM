module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the walks (`Merge.SeedsCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wSeeds0 := run code jumpTargets seedCuts 2462 sSeeds0
sym_walk wScan := run code jumpTargets seedCuts 2476 sScan
sym_walk wGroup := run code jumpTargets seedCuts 2481 sScan
sym_walk wBucket := run code jumpTargets seedCuts 2488 sBucket
sym_walk wPage := run code jumpTargets seedCuts 2499 sPage
sym_walk wCell := run code jumpTargets seedCuts 2502 sCell

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
