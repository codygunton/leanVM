module

public import ProverX64V3Clmul.Whir.Open.Groups.Cuts
public meta import ProverX64V3Clmul.Whir.Open.Groups.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `CutTree::groups`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.CutTreeGroups (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w17 := run code (jumpTable code) cuts c17.i c17.S

sym_walk w43 := run code (jumpTable code) cuts c43.i c43.S

sym_walk w70 := run code (jumpTable code) cuts c70.i c70.S

sym_walk w101 := run code (jumpTable code) cuts c101.i c101.S

sym_walk w79 := run code (jumpTable code) cuts c79.i c79.S

sym_walk w261 := run code (jumpTable code) cuts c261.i c261.S

sym_walk w210 := run code (jumpTable code) cuts c210.i c210.S

sym_walk w224 := run code (jumpTable code) cuts c224.i c224.S

sym_walk w229 := run code (jumpTable code) cuts c229.i c229.S

sym_walk w237 := run code (jumpTable code) cuts c237.i c237.S

sym_walk w246 := run code (jumpTable code) cuts c246.i c246.S

sym_walk w251 := run code (jumpTable code) cuts c251.i c251.S

sym_walk w203 := run code (jumpTable code) cuts c203.i c203.S

sym_walk w139 := run code (jumpTable code) cuts c139.i c139.S

sym_walk w158 := run code (jumpTable code) cuts c158.i c158.S

sym_walk w177 := run code (jumpTable code) cuts c177.i c177.S

sym_walk w186 := run code (jumpTable code) cuts c186.i c186.S

sym_walk w189 := run code (jumpTable code) cuts c189.i c189.S

sym_walk w192 := run code (jumpTable code) cuts c192.i c192.S

sym_walk w110 := run code (jumpTable code) cuts c110.i c110.S

end

end ProverX64V3Clmul.Whir.Open.Groups
