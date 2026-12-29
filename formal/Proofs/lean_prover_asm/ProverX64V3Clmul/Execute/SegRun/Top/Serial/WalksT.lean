module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the walks from the return of the walk to iteration 2

The walk from 373 with two more stops: 4806 (`ceE`), an error before its copy to the result, and 4816 (`ce0`), after it.
`frame1` and iteration 1's cursors are not yet given back there. The walks of these two `free`s, for an error (4816, 4821,
4827) and for the program's end (4833).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

/-- An error of the walk to iteration 2, to be copied to the result. -/
@[expose] public def ceE : Cut2 := sc 4806 (exERegs ++ [(.r14, .var 64)]) w3W

/-- The error copied, before the test of `frame1`'s flag. -/
@[expose] public def ce0 : Cut2 := sc 4816 [(.r14, .var 64)] w3W

/-- The stops: part a1's, 4806 and 4816. -/
@[expose] public def stopsT : List Nat := 4806 :: 4816 :: stops

public section

sym_walk wT3 := run code jt stopsT w3.i w3.S
sym_walk wTE := run code jt stopsT ceE.i ceE.S
sym_walk wT0 := run code jt stops ce0.i ce0.S
sym_walk wT1 := run code jt stops ce1.i ce1.S
sym_walk wT2 := run code jt stops ce2.i ce2.S
sym_walk wT4 := run code jt stops ce3.i ce3.S

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
