module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepCuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# A level of the climb: the split's `handle_alloc_error`

The walk from `splitStop` (`handle_alloc_error(8, 464)` for the split's new node), decided here
(rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wSS := run code jt [] splitStop stopS

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
