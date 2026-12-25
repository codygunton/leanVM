module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-! The merge second half's σ probe (SegRunMergeB2): prints each walk's leaves as records for `gen2.py` / `emit2.py`, which emit the explicit `σ…` lists of `Merge/*Walks` edge checks. Not a module of the build: run it in the Lean server only (never `#eval` in a build). -/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

#eval IO.println ("== wTake\n" ++ records2 (run code jumpTargets linkCuts (cTake).i (cTake).S) (cTake) 16)
#eval IO.println ("== wIter\n" ++ records2 (run code jumpTargets linkCuts (iterT 2822).i (iterT 2822).S) (iterT 2822) 16)
#eval IO.println ("== wIterGroup\n" ++ records2 (run code jumpTargets linkCuts (cIterGroup).i (cIterGroup).S) (cIterGroup) 16)
#eval IO.println ("== wItem\n" ++ records2 (run code jumpTargets linkCuts (cItem).i (cItem).S) (cItem) 16)
#eval IO.println ("== wMlProbe\n" ++ records2 (run code jumpTargets linkCuts (cMlProbe).i (cMlProbe).S) (cMlProbe) 16)
#eval IO.println ("== wMlCand\n" ++ records2 (run code jumpTargets linkCuts (cMlCand).i (cMlCand).S) (cMlCand) 16)
#eval IO.println ("== wInsProbe0\n" ++ records2 (run code jumpTargets linkCuts (cInsProbe0).i (cInsProbe0).S) (cInsProbe0) 16)
#eval IO.println ("== wInsProbe\n" ++ records2 (run code jumpTargets linkCuts (cInsProbe).i (cInsProbe).S) (cInsProbe) 16)
#eval IO.println ("== wInsProbeN\n" ++ records2 (run code jumpTargets linkCuts (cInsProbeN).i (cInsProbeN).S) (cInsProbeN) 16)
#eval IO.println ("== wInsFirst\n" ++ records2 (run code jumpTargets linkCuts (cInsFirst).i (cInsFirst).S) (cInsFirst) 16)
#eval IO.println ("== wInsSlot\n" ++ records2 (run code jumpTargets linkCuts (insSlotT 2924).i (insSlotT 2924).S) (insSlotT 2924) 16)
#eval IO.println ("== wInsSlot2\n" ++ records2 (run code jumpTargets linkCuts (insSlotT 3009).i (insSlotT 3009).S) (insSlotT 3009) 16)
#eval IO.println ("== wInsWrite\n" ++ records2 (run code jumpTargets linkCuts (cInsWrite).i (cInsWrite).S) (cInsWrite) 16)
#eval IO.println ("== wEntry\n" ++ records2 (run code jumpTargets linkCuts (entryT 2949).i (entryT 2949).S) (entryT 2949) 16)
#eval IO.println ("== wReserved\n" ++ records2 (run code jumpTargets linkCuts cReserved.i cReserved.S) cReserved 16)
#eval IO.println ("== wCopy\n" ++ records2 (run code jumpTargets linkCuts (cCopy).i (cCopy).S) (cCopy) 16)
#eval IO.println ("== wCopied\n" ++ records2 (run code jumpTargets linkCuts (cCopied).i (cCopied).S) (cCopied) 16)
#eval IO.println ("== wFreeV\n" ++ records2 (run code jumpTargets linkCuts (iterT 2968).i (iterT 2968).S) (iterT 2968) 16)
#eval IO.println ("== wFreedV\n" ++ records2 (run code jumpTargets linkCuts (iterT 2974).i (iterT 2974).S) (iterT 2974) 16)
#eval IO.println ("== wRehashed\n" ++ records2 (run code jumpTargets linkCuts (cRehashed).i (cRehashed).S) (cRehashed) 16)
#eval IO.println ("== wEvents0\n" ++ records2 (run code jumpTargets evCuts (cEvents0).i (cEvents0).S) (cEvents0) 14)
#eval IO.println ("== wEv\n" ++ records2 (run code jumpTargets evCuts (cEv).i (cEv).S) (cEv) 14)
#eval IO.println ("== wCl3222\n" ++ records2 (run code jumpTargets evCuts (cCl2).i (cCl2).S) (cCl2) 14)
#eval IO.println ("== wPg3120\n" ++ records2 (run code jumpTargets evCuts (evPg 3120 .rax).i (evPg 3120 .rax).S) (evPg 3120 .rax) 14)
#eval IO.println ("== wPg3187\n" ++ records2 (run code jumpTargets evCuts (evPg 3187 .rcx).i (evPg 3187 .rcx).S) (evPg 3187 .rcx) 14)
#eval IO.println ("== wPg3209\n" ++ records2 (run code jumpTargets evCuts (evPg 3209 .r8).i (evPg 3209 .r8).S) (evPg 3209 .r8) 14)
#eval IO.println ("== wPg3220\n" ++ records2 (run code jumpTargets evCuts (evPg 3220 .r8).i (evPg 3220 .r8).S) (evPg 3220 .r8) 14)
#eval IO.println ("== wPg3246\n" ++ records2 (run code jumpTargets evCuts (evPg 3246 .rcx).i (evPg 3246 .rcx).S) (evPg 3246 .rcx) 14)
#eval IO.println ("== wPg3269\n" ++ records2 (run code jumpTargets evCuts (evPg 3269 .rax).i (evPg 3269 .rax).S) (evPg 3269 .rax) 14)
#eval IO.println ("== wPg3311\n" ++ records2 (run code jumpTargets evCuts (evPg 3311 .rcx).i (evPg 3311 .rcx).S) (evPg 3311 .rcx) 14)
#eval IO.println ("== wPg3334\n" ++ records2 (run code jumpTargets evCuts (evPg 3334 .rax).i (evPg 3334 .rax).S) (evPg 3334 .rax) 14)
#eval IO.println ("== wCl3122\n" ++ records2 (run code jumpTargets evCuts (evCl 3122 .rdx .rcx).i (evCl 3122 .rdx .rcx).S) (evCl 3122 .rdx .rcx) 14)
#eval IO.println ("== wCl3189\n" ++ records2 (run code jumpTargets evCuts (evCl 3189 .rcx .rax).i (evCl 3189 .rcx .rax).S) (evCl 3189 .rcx .rax) 14)
#eval IO.println ("== wCl3211\n" ++ records2 (run code jumpTargets evCuts (evCl 3211 .rcx .rdx).i (evCl 3211 .rcx .rdx).S) (evCl 3211 .rcx .rdx) 14)
#eval IO.println ("== wCl3248\n" ++ records2 (run code jumpTargets evCuts (evCl 3248 .rcx .rdx).i (evCl 3248 .rcx .rdx).S) (evCl 3248 .rcx .rdx) 14)
#eval IO.println ("== wCl3271\n" ++ records2 (run code jumpTargets evCuts (evCl 3271 .rdx .rcx).i (evCl 3271 .rdx .rcx).S) (evCl 3271 .rdx .rcx) 14)
#eval IO.println ("== wCl3313\n" ++ records2 (run code jumpTargets evCuts (evCl 3313 .rcx .rdx).i (evCl 3313 .rcx .rdx).S) (evCl 3313 .rcx .rdx) 14)
#eval IO.println ("== wCl3336\n" ++ records2 (run code jumpTargets evCuts (evCl 3336 .rdx .rcx).i (evCl 3336 .rdx .rcx).S) (evCl 3336 .rdx .rcx) 14)
#eval IO.println ("== wJ3064\n" ++ records2 (run code jumpTargets evCuts (evJ 3064).i (evJ 3064).S) (evJ 3064) 14)
#eval IO.println ("== wJ3152\n" ++ records2 (run code jumpTargets evCuts (evJ 3152).i (evJ 3152).S) (evJ 3152) 14)
#eval IO.println ("== wJ3166\n" ++ records2 (run code jumpTargets evCuts (evJ 3166).i (evJ 3166).S) (evJ 3166) 14)
#eval IO.println ("== wJ3291\n" ++ records2 (run code jumpTargets evCuts (evJ 3291).i (evJ 3291).S) (evJ 3291) 14)
#eval IO.println ("== wJ3373\n" ++ records2 (run code jumpTargets evCuts (evJ 3373).i (evJ 3373).S) (evJ 3373) 14)
#eval IO.println ("== wJ3383\n" ++ records2 (run code jumpTargets evCuts (evJ 3383).i (evJ 3383).S) (evJ 3383) 14)
#eval IO.println ("== wJ3394\n" ++ records2 (run code jumpTargets evCuts (evJ 3394).i (evJ 3394).S) (evJ 3394) 14)
#eval IO.println ("== wJ3411\n" ++ records2 (run code jumpTargets evCuts (evJ 3411).i (evJ 3411).S) (evJ 3411) 14)
#eval IO.println ("== wJ3419\n" ++ records2 (run code jumpTargets evCuts (evJ 3419).i (evJ 3419).S) (evJ 3419) 14)
#eval IO.println ("== wJ3437\n" ++ records2 (run code jumpTargets evCuts (evJ 3437).i (evJ 3437).S) (evJ 3437) 14)
#eval IO.println ("== wJ3449\n" ++ records2 (run code jumpTargets evCuts (evJ 3449).i (evJ 3449).S) (evJ 3449) 14)
#eval IO.println ("== wJ3467\n" ++ records2 (run code jumpTargets evCuts (evJ 3467).i (evJ 3467).S) (evJ 3467) 14)
#eval IO.println ("== wCounts0\n" ++ records2 (run code jumpTargets tailCuts (cCounts0).i (cCounts0).S) (cCounts0) 14)
#eval IO.println ("== wCountGroup\n" ++ records2 (run code jumpTargets tailCuts (cCountGroup).i (cCountGroup).S) (cCountGroup) 14)
#eval IO.println ("== wCountBucket\n" ++ records2 (run code jumpTargets tailCuts (cCountBucket).i (cCountBucket).S) (cCountBucket) 14)
#eval IO.println ("== wCountPg\n" ++ records2 (run code jumpTargets tailCuts (cCountPg).i (cCountPg).S) (cCountPg) 14)
#eval IO.println ("== wCountCell\n" ++ records2 (run code jumpTargets tailCuts (cCountCell).i (cCountCell).S) (cCountCell) 14)
#eval IO.println ("== wCurs4\n" ++ records2 (run code jumpTargets tailCuts (cCurs4).i (cCurs4).S) (cCurs4) 14)
#eval IO.println ("== wCurs1\n" ++ records2 (run code jumpTargets tailCuts (cCurs1).i (cCurs1).S) (cCurs1) 14)
#eval IO.println ("== wTJ3496\n" ++ records2 (run code jumpTargets tailCuts (evJ 3496).i (evJ 3496).S) (evJ 3496) 14)
#eval IO.println ("== wTJ3526\n" ++ records2 (run code jumpTargets tailCuts (evJ 3526).i (evJ 3526).S) (evJ 3526) 14)
#eval IO.println ("== wTJ3550\n" ++ records2 (run code jumpTargets tailCuts (evJ 3550).i (evJ 3550).S) (evJ 3550) 14)
#eval IO.println ("== wTJ3551\n" ++ records2 (run code jumpTargets tailCuts (evJ 3551).i (evJ 3551).S) (evJ 3551) 14)
#eval IO.println ("== wTJ3614\n" ++ records2 (run code jumpTargets tailCuts (evJ 3614).i (evJ 3614).S) (evJ 3614) 14)
#eval IO.println ("== wTJ3620\n" ++ records2 (run code jumpTargets tailCuts (evJ 3620).i (evJ 3620).S) (evJ 3620) 14)

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
