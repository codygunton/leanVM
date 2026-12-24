module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s check of the next segment's first frame (x86-64): the walks (`Merge.HeldCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHeld0 := run code jumpTargets heldCuts 2528 sHeld0
sym_walk wArgsRet := run code jumpTargets heldCuts 2543 sArgsRet
sym_walk wHeldLoop := run code jumpTargets heldCuts 2551 sHeldLoop
sym_walk wOvProbe0 := run code jumpTargets heldCuts 2570 sOvProbe0
sym_walk wOvProbe := run code jumpTargets heldCuts 2572 sOvProbe
sym_walk wOvCand := run code jumpTargets heldCuts 2584 sOvCand
sym_walk wArgProbe0 := run code jumpTargets heldCuts 2624 sArgProbe0
sym_walk wArgProbe := run code jumpTargets heldCuts 2626 sArgProbe
sym_walk wArgCand := run code jumpTargets heldCuts 2637 sArgCand
sym_walk wCmpCells := run code jumpTargets heldCuts 2668 sCmpCells
sym_walk wEndScan := run code jumpTargets heldCuts 2683 sEndScan
sym_walk wScanDone := run code jumpTargets heldCuts 2695 sScanDone

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
