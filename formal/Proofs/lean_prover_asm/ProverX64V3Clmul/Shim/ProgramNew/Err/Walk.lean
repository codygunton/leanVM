module

public import ProverX64V3Clmul.Shim.ProgramNew.Err.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Err.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

namespace ProverX64V3Clmul.Shim.ProgramNew.Err

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wErr := run code jt cuts err.i err.S

sym_walk wErrD := run code jt cuts errD.i errD.S

sym_walk wErr87 := run code jt cuts err87.i err87.S

sym_walk wErrF := run code jt cuts errF.i errF.S

end

end ProverX64V3Clmul.Shim.ProgramNew.Err
