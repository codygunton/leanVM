module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s head in `segments::run` (x86-64): the walks from its cuts (`Merge.HeadCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHead := run code jumpTargets headCuts 2241 sHead
sym_walk wAllocA := run code jumpTargets headCuts 2259 sAllocA
sym_walk wVecA := run code jumpTargets headCuts 2275 sVecA
sym_walk wOneA := run code jumpTargets headCuts 2306 sOneA
sym_walk wSteps := run code jumpTargets headCuts 2317 sSteps
sym_walk wAllocB := run code jumpTargets headCuts 2339 sAllocB
sym_walk wVecB16 := run code jumpTargets headCuts 2363 sVecB16
sym_walk wVecB4 := run code jumpTargets headCuts 2413 sVecB4
sym_walk wOneB := run code jumpTargets headCuts 2430 sOneB
sym_walk wCmp := run code jumpTargets headCuts 2437 sCmp
sym_walk wBcmp := run code jumpTargets headCuts 2456 sBcmp
sym_walk wFailB := run code jumpTargets headCuts 4332 sFailB
sym_walk wFailA := run code jumpTargets headCuts 4339 sFailA

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
