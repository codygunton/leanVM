module

public import ProverAsm.Witness.X64.Glue.Announce.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Glue.Announce.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wD1 := run code jt cuts cD1.i cD1.S
sym_walk wD2 := run code jt cuts cD2.i cD2.S
sym_walk wM1 := run code jt cuts (cM 1).i (cM 1).S
sym_walk wR1 := run code jt cuts (cR 1).i (cR 1).S
sym_walk wM2 := run code jt cuts (cM 2).i (cM 2).S
sym_walk wR2 := run code jt cuts (cR 2).i (cR 2).S
sym_walk wM3 := run code jt cuts (cM 3).i (cM 3).S
sym_walk wR3 := run code jt cuts (cR 3).i (cR 3).S
sym_walk wM4 := run code jt cuts (cM 4).i (cM 4).S
sym_walk wR4 := run code jt cuts (cR 4).i (cR 4).S
sym_walk wM5 := run code jt cuts (cM 5).i (cM 5).S
sym_walk wR5 := run code jt cuts (cR 5).i (cR 5).S
sym_walk wM6 := run code jt cuts (cM 6).i (cM 6).S
sym_walk wR6 := run code jt cuts (cR 6).i (cR 6).S
sym_walk wM7 := run code jt cuts (cM 7).i (cM 7).S
sym_walk wR7 := run code jt cuts (cR 7).i (cR 7).S
sym_walk wM8 := run code jt cuts (cM 8).i (cM 8).S
sym_walk wR8 := run code jt cuts (cR 8).i (cR 8).S

end

end ProverAsm.Witness.X64.Glue.Announce
