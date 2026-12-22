module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Worker.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The segment worker (x86-64): the walks from the cuts (`Worker.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteRunClosure0

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entry.S

sym_walk wHead := run code (jumpTable code) cuts head.i head.S

sym_walk wAlloc1 := run code (jumpTable code) cuts alloc1.i alloc1.S

sym_walk wPreArgs := run code (jumpTable code) cuts preArgs.i preArgs.S

end ProverX64V3Clmul.Execute.SegRun.Worker
