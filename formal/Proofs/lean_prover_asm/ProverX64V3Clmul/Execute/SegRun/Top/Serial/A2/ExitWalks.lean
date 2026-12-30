module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s part a2 (x86-64): an error of a checked iteration's walk, its copy

The walk from 4858 with one more stop, 4868 (`cx0`): the error copied to the result, no block of the prediction given back yet.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

/-- An error of the walk to iteration `k`, to be copied to the result. -/
@[expose] public def ceX : Cut2 := sc 4858 exERegs chkW

/-- The error copied, before the drop of the prediction. -/
@[expose] public def cx0 : Cut2 := ac 4868 [] []

/-- The stops: the part's, and 4868. -/
@[expose] public def stopsX : List Nat := 4868 :: stops

public section

sym_walk wXE := run code jt stopsX ceX.i ceX.S
sym_walk wX0 := run code jt stops cx0.i cx0.S

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
