module

public import ProverX64V3Clmul.Whir.Open.GrowVecs.Cuts
public meta import ProverX64V3Clmul.Whir.Open.GrowVecs.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `RawVec<Vec<u8>>::grow_one`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.Open.GrowVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.VecVecU8GrowOne (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk wR := run code (jumpTable code) cuts cR.i cR.S

end

end ProverX64V3Clmul.Whir.Open.GrowVecs
