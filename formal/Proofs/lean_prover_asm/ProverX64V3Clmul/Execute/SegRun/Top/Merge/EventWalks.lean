module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s events (x86-64): the walks (`Merge.EventCuts`)

`3231` (`vptest`, which the symbolic executor does not step yet) is a cut: its walk is added with
the executor's rule.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wEvents0 := run code jumpTargets evCuts 3022 sEvents0
sym_walk wEvNext := run code jumpTargets evCuts 3064 sEvNext
sym_walk wEv := run code jumpTargets evCuts 3070 sEv
sym_walk wPg3120 := run code jumpTargets evCuts 3120 (sPg .rax)
sym_walk wCl3122 := run code jumpTargets evCuts 3122 (sCl .rdx .rcx)
sym_walk wPg3187 := run code jumpTargets evCuts 3187 (sPg .rcx)
sym_walk wCl3189 := run code jumpTargets evCuts 3189 (sCl .rcx .rax)
sym_walk wPg3209 := run code jumpTargets evCuts 3209 (sPg .r8)
sym_walk wCl3211 := run code jumpTargets evCuts 3211 (sCl .rcx .rdx)
sym_walk wPg3220 := run code jumpTargets evCuts 3220 (sPg .r8)
sym_walk wCl3222 := run code jumpTargets evCuts 3222 sCl2
sym_walk wPg3246 := run code jumpTargets evCuts 3246 (sPg .rcx)
sym_walk wCl3248 := run code jumpTargets evCuts 3248 (sCl .rcx .rdx)
sym_walk wPg3269 := run code jumpTargets evCuts 3269 (sPg .rax)
sym_walk wCl3271 := run code jumpTargets evCuts 3271 (sCl .rdx .rcx)
sym_walk wPg3311 := run code jumpTargets evCuts 3311 (sPg .rcx)
sym_walk wCl3313 := run code jumpTargets evCuts 3313 (sCl .rcx .rdx)
sym_walk wPg3334 := run code jumpTargets evCuts 3334 (sPg .rax)
sym_walk wCl3336 := run code jumpTargets evCuts 3336 (sCl .rdx .rcx)
sym_walk wJ3152 := run code jumpTargets evCuts 3152 sEvNext
sym_walk wJ3166 := run code jumpTargets evCuts 3166 sEvNext
sym_walk wJ3291 := run code jumpTargets evCuts 3291 sEvNext
sym_walk wJ3373 := run code jumpTargets evCuts 3373 sEvNext
sym_walk wJ3383 := run code jumpTargets evCuts 3383 sEvNext
sym_walk wJ3394 := run code jumpTargets evCuts 3394 sEvNext
sym_walk wJ3411 := run code jumpTargets evCuts 3411 sEvNext
sym_walk wJ3419 := run code jumpTargets evCuts 3419 sEvNext
sym_walk wJ3437 := run code jumpTargets evCuts 3437 sEvNext
sym_walk wJ3449 := run code jumpTargets evCuts 3449 sEvNext
sym_walk wJ3467 := run code jumpTargets evCuts 3467 sEvNext

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
