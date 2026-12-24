module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s counts and run, and the failures' cleanup (x86-64): the walks (`Merge.TailCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wCounts0 := run code jumpTargets tailCuts 3480 sCounts0
sym_walk wCountNext := run code jumpTargets tailCuts 3496 sCountNext
sym_walk wCountGroup := run code jumpTargets tailCuts 3500 sCountGroup
sym_walk wCountBucket := run code jumpTargets tailCuts 3511 sCountBucket
sym_walk wCountJoin := run code jumpTargets tailCuts 3526 sCountJoin
sym_walk wCountJoin2 := run code jumpTargets tailCuts 3550 sCountJoin
sym_walk wCountPg := run code jumpTargets tailCuts 3536 sCountPg
sym_walk wCountCell := run code jumpTargets tailCuts 3539 sCountCell
sym_walk wTail := run code jumpTargets tailCuts 3551 sTail
sym_walk wCurs4 := run code jumpTargets tailCuts 3584 sCurs4
sym_walk wCurs1 := run code jumpTargets tailCuts 3607 sCurs1
sym_walk wTailFree := run code jumpTargets tailCuts 3614 sTailEnd
sym_walk wTailEnd := run code jumpTargets tailCuts 3620 sTailEnd
sym_walk wErrFree := run code jumpTargets [4339, 4370] 4364 sErrFree
sym_walk wErrStr := run code jumpTargets [4339] 4370 sErrStr
sym_walk wErrDropped := run code jumpTargets [4339] 4794 sErrDropped
sym_walk wErrDrop := run code jumpTargets [4339] 4781 sErrDrop

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
