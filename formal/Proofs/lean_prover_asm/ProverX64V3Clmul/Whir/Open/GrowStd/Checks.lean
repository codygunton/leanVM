module

public import ProverX64V3Clmul.Whir.Open.GrowStd.Cuts
public meta import ProverX64V3Clmul.Whir.Open.GrowStd.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `RawVecInner::finish_grow`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowStd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FinishGrowStd (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w25 := run code (jumpTable code) cuts c25.i c25.S

sym_walk w56 := run code (jumpTable code) cuts c56.i c56.S

sym_walk w79 := run code (jumpTable code) cuts c79.i c79.S

sym_walk w88 := run code (jumpTable code) cuts c88.i c88.S

sym_walk w90 := run code (jumpTable code) cuts c90.i c90.S

sym_walk w95 := run code (jumpTable code) cuts c95.i c95.S

end

end ProverX64V3Clmul.Whir.Open.GrowStd
