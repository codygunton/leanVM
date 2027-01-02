module

public import ProverX64V3Clmul.Whir.Open.Positions.Cuts
public meta import ProverX64V3Clmul.Whir.Open.Positions.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `CutTree::group_positions`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.CutTreeGroupPositions (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S

sym_walk w17 := run code (jumpTable code) cuts c17.i c17.S

sym_walk w61 := run code (jumpTable code) cuts c61.i c61.S

sym_walk w79 := run code (jumpTable code) cuts c79.i c79.S

sym_walk w89 := run code (jumpTable code) cuts c89.i c89.S

sym_walk w93 := run code (jumpTable code) cuts c93.i c93.S

sym_walk w110 := run code (jumpTable code) cuts c110.i c110.S

sym_walk w114 := run code (jumpTable code) cuts c114.i c114.S

sym_walk w128 := run code (jumpTable code) cuts c128.i c128.S

sym_walk w106 := run code (jumpTable code) cuts c106.i c106.S

sym_walk w133 := run code (jumpTable code) cuts c133.i c133.S

sym_walk w152 := run code (jumpTable code) cuts c152.i c152.S

end

end ProverX64V3Clmul.Whir.Open.Positions
