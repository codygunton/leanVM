module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s deltas and `ensure` (x86-64): the walks (`Merge.DeltaCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wDelta0 := run code jumpTargets deltaCuts 2698 sDelta0
sym_walk wDeltaTest := run code jumpTargets deltaCuts 2726 sDeltaTest
sym_walk wDeltaGroup := run code jumpTargets deltaCuts 2729 sDeltaScan
sym_walk wDeltaBucket := run code jumpTargets deltaCuts 2741 sDeltaBucket
sym_walk wDeltaPage := run code jumpTargets deltaCuts 2714 sDeltaPage
sym_walk wDeltaCell := run code jumpTargets deltaCuts 2716 sDeltaCell
sym_walk wDeltaSub := run code jumpTargets deltaCuts 2717 sDeltaSub
sym_walk wDeltaNext := run code jumpTargets deltaCuts 2722 sDeltaNext
sym_walk wEnsure := run code jumpTargets deltaCuts 2758 sEnsure

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
