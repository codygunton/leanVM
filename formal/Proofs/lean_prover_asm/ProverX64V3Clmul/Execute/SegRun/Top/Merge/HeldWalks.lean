module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `merge`'s check of the next segment's first frame` in `segments::run` (x86-64): the walks from its cuts (`Merge.HeldCuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHeld0 := run code jumpTargets heldCuts cHeld0.i cHeld0.S
sym_walk wArgsRet := run code jumpTargets heldCuts cArgsRet.i cArgsRet.S
sym_walk wHeldLoop := run code jumpTargets heldCuts cHeldLoop.i cHeldLoop.S
sym_walk wOvProbe0 := run code jumpTargets heldCuts cOvProbe0.i cOvProbe0.S
sym_walk wOvProbe := run code jumpTargets heldCuts cOvProbe.i cOvProbe.S
sym_walk wOvCand := run code jumpTargets heldCuts cOvCand.i cOvCand.S
sym_walk wArgProbe0 := run code jumpTargets heldCuts cArgProbe0.i cArgProbe0.S
sym_walk wArgProbe := run code jumpTargets heldCuts cArgProbe.i cArgProbe.S
sym_walk wArgCand := run code jumpTargets heldCuts cArgCand.i cArgCand.S
sym_walk wCmpCells := run code jumpTargets heldCuts cCmpCells.i cCmpCells.S
sym_walk wEndScan := run code jumpTargets heldCuts cEndScan.i cEndScan.S
sym_walk wScanDone := run code jumpTargets heldCuts cScanDone.i cScanDone.S

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
