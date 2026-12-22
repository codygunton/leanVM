module

public import ProverX64V3Clmul.Execute.SegRun.Own.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Own.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Prediction::own` (x86-64): the walks from the cuts (`Own.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.PredictionOwn

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entry.S

end ProverX64V3Clmul.Execute.SegRun.Own
