module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s links (x86-64): the walks (`Merge.LinksCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wTake := run code jumpTargets linkCuts 2767 sTake
sym_walk wIter := run code jumpTargets linkCuts 2822 sIter
sym_walk wIterGroup := run code jumpTargets linkCuts 2829 sIterGroup
sym_walk wItem := run code jumpTargets linkCuts 2848 sItem
sym_walk wMlProbe := run code jumpTargets linkCuts 2882 sMlProbe
sym_walk wMlCand := run code jumpTargets linkCuts 2894 sMlCand
sym_walk wInsProbe0 := run code jumpTargets linkCuts 2914 sInsProbe0
sym_walk wInsProbe := run code jumpTargets linkCuts 2916 sInsProbe
sym_walk wInsProbeN := run code jumpTargets linkCuts 2990 sInsProbeN
sym_walk wInsFirst := run code jumpTargets linkCuts 3006 sInsFirst
sym_walk wInsSlot2 := run code jumpTargets linkCuts 3009 sInsSlot
sym_walk wInsSlot := run code jumpTargets linkCuts 2924 sInsSlot
sym_walk wInsWrite := run code jumpTargets linkCuts 2928 sInsWrite
sym_walk wEntry := run code jumpTargets linkCuts 2949 sEntry
sym_walk wCopy := run code jumpTargets linkCuts 2957 sCopy
sym_walk wCopied := run code jumpTargets linkCuts 2965 sCopied
sym_walk wFreeV := run code jumpTargets linkCuts 2968 sFreeV
sym_walk wReserved := run code jumpTargets linkCuts 2983 sReserved
sym_walk wRehashed := run code jumpTargets linkCuts 3001 sRehashed
sym_walk wFreedV := run code jumpTargets linkCuts 2974 sFreedV

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
