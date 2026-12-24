module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s counts and run in `segments::run` (x86-64): the walks from its cuts (`Merge.TailCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wCounts0 := run code jumpTargets tailCuts cCounts0.i cCounts0.S
sym_walk wCountGroup := run code jumpTargets tailCuts cCountGroup.i cCountGroup.S
sym_walk wCountBucket := run code jumpTargets tailCuts cCountBucket.i cCountBucket.S
sym_walk wCountPg := run code jumpTargets tailCuts cCountPg.i cCountPg.S
sym_walk wCountCell := run code jumpTargets tailCuts cCountCell.i cCountCell.S
sym_walk wCurs4 := run code jumpTargets tailCuts cCurs4.i cCurs4.S
sym_walk wCurs1 := run code jumpTargets tailCuts cCurs1.i cCurs1.S
sym_walk wTJ3496 := run code jumpTargets tailCuts (evJ 3496).i (evJ 3496).S
sym_walk wTJ3526 := run code jumpTargets tailCuts (evJ 3526).i (evJ 3526).S
sym_walk wTJ3550 := run code jumpTargets tailCuts (evJ 3550).i (evJ 3550).S
sym_walk wTJ3551 := run code jumpTargets tailCuts (evJ 3551).i (evJ 3551).S
sym_walk wTJ3614 := run code jumpTargets tailCuts (evJ 3614).i (evJ 3614).S
sym_walk wTJ3620 := run code jumpTargets tailCuts (evJ 3620).i (evJ 3620).S
sym_walk wErrDrop := run code jumpTargets [4339] 4781 sErrDrop

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
