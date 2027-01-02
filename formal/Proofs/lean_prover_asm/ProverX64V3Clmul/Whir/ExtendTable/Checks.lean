module

public import ProverX64V3Clmul.Whir.ExtendTable.Cuts
public meta import ProverX64V3Clmul.Whir.ExtendTable.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `stack_open::basis::extend_table`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.BasisExtendTable (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w287 := run code (jumpTable code) cuts c287.i c287.S

sym_walk w20 := run code (jumpTable code) cuts c20'.i c20'.S

sym_walk w50 := run code (jumpTable code) cuts c50.i c50.S

sym_walk w84 := run code (jumpTable code) cuts c84.i c84.S

sym_walk w107 := run code (jumpTable code) cuts c107.i c107.S

sym_walk w116 := run code (jumpTable code) cuts c116.i c116.S

sym_walk w120 := run code (jumpTable code) cuts c120.i c120.S

sym_walk w143 := run code (jumpTable code) cuts c143.i c143.S

sym_walk_shared w159 := run code (jumpTable code) cuts c159'.i c159'.S

sym_walk_shared w187 := run code (jumpTable code) cuts c187.i c187.S

sym_walk w220 := run code (jumpTable code) cuts c220.i c220.S

sym_walk w243 := run code (jumpTable code) cuts c243.i c243.S

sym_walk w46 := run code (jumpTable code) cuts c46.i c46.S

sym_walk w271 := run code (jumpTable code) cuts c271.i c271.S

end

end ProverX64V3Clmul.Whir.ExtendTable
