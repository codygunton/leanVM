module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s events in `segments::run` (x86-64): the walks from its cuts (`Merge.EventCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wEvents0 := run code jumpTargets evCuts cEvents0.i cEvents0.S
sym_walk wEv := run code jumpTargets evCuts cEv.i cEv.S
sym_walk wCl3222 := run code jumpTargets evCuts cCl2.i cCl2.S
sym_walk wPg3120 := run code jumpTargets evCuts (evPg 3120 .rax).i (evPg 3120 .rax).S
sym_walk wPg3187 := run code jumpTargets evCuts (evPg 3187 .rcx).i (evPg 3187 .rcx).S
sym_walk wPg3209 := run code jumpTargets evCuts (evPg 3209 .r8).i (evPg 3209 .r8).S
sym_walk wPg3220 := run code jumpTargets evCuts (evPg 3220 .r8).i (evPg 3220 .r8).S
sym_walk wPg3246 := run code jumpTargets evCuts (evPg 3246 .rcx).i (evPg 3246 .rcx).S
sym_walk wPg3269 := run code jumpTargets evCuts (evPg 3269 .rax).i (evPg 3269 .rax).S
sym_walk wPg3311 := run code jumpTargets evCuts (evPg 3311 .rcx).i (evPg 3311 .rcx).S
sym_walk wPg3334 := run code jumpTargets evCuts (evPg 3334 .rax).i (evPg 3334 .rax).S
sym_walk wCl3122 := run code jumpTargets evCuts (evCl 3122 .rdx .rcx).i (evCl 3122 .rdx .rcx).S
sym_walk wCl3189 := run code jumpTargets evCuts (evCl 3189 .rcx .rax).i (evCl 3189 .rcx .rax).S
sym_walk wCl3211 := run code jumpTargets evCuts (evCl 3211 .rcx .rdx).i (evCl 3211 .rcx .rdx).S
sym_walk wCl3248 := run code jumpTargets evCuts (evCl 3248 .rcx .rdx).i (evCl 3248 .rcx .rdx).S
sym_walk wCl3271 := run code jumpTargets evCuts (evCl 3271 .rdx .rcx).i (evCl 3271 .rdx .rcx).S
sym_walk wCl3313 := run code jumpTargets evCuts (evCl 3313 .rcx .rdx).i (evCl 3313 .rcx .rdx).S
sym_walk wCl3336 := run code jumpTargets evCuts (evCl 3336 .rdx .rcx).i (evCl 3336 .rdx .rcx).S
sym_walk wJ3064 := run code jumpTargets evCuts (evJ 3064).i (evJ 3064).S
sym_walk wJ3152 := run code jumpTargets evCuts (evJ 3152).i (evJ 3152).S
sym_walk wJ3166 := run code jumpTargets evCuts (evJ 3166).i (evJ 3166).S
sym_walk wJ3291 := run code jumpTargets evCuts (evJ 3291).i (evJ 3291).S
sym_walk wJ3373 := run code jumpTargets evCuts (evJ 3373).i (evJ 3373).S
sym_walk wJ3383 := run code jumpTargets evCuts (evJ 3383).i (evJ 3383).S
sym_walk wJ3394 := run code jumpTargets evCuts (evJ 3394).i (evJ 3394).S
sym_walk wJ3411 := run code jumpTargets evCuts (evJ 3411).i (evJ 3411).S
sym_walk wJ3419 := run code jumpTargets evCuts (evJ 3419).i (evJ 3419).S
sym_walk wJ3437 := run code jumpTargets evCuts (evJ 3437).i (evJ 3437).S
sym_walk wJ3449 := run code jumpTargets evCuts (evJ 3449).i (evJ 3449).S
sym_walk wJ3467 := run code jumpTargets evCuts (evJ 3467).i (evJ 3467).S

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
