module

public import ProverX64V3Clmul.Whir.EvalSk.Cuts
public meta import ProverX64V3Clmul.Whir.EvalSk.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd

/-!
# `eval_sk_at_vks`: the walks

`wI`: the code from the cut at directive `I` to the next cuts, each path with its conditions and its state.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks (code)

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk w13 := run code (jumpTable code) cuts c13.i c13.S

sym_walk w232 := run code (jumpTable code) cuts c232.i c232.S

sym_walk w36 := run code (jumpTable code) cuts c36.i c36.S

sym_walk w19 := run code (jumpTable code) cuts c19.i c19.S

sym_walk w24 := run code (jumpTable code) cuts c24.i c24.S

sym_walk w29 := run code (jumpTable code) cuts c29.i c29.S

sym_walk w236 := run code (jumpTable code) cuts c236.i c236.S

sym_walk w49 := run code (jumpTable code) cuts c49.i c49.S

sym_walk w76 := run code (jumpTable code) cuts c76.i c76.S

sym_walk w100 := run code (jumpTable code) cuts c100.i c100.S

sym_walk w112 := run code (jumpTable code) cuts c112.i c112.S

sym_walk w123 := run code (jumpTable code) cuts c123.i c123.S

sym_walk w131 := run code (jumpTable code) cuts c131.i c131.S

sym_walk w148 := run code (jumpTable code) cuts c148.i c148.S

sym_walk w178 := run code (jumpTable code) cuts c178.i c178.S

sym_walk w144 := run code (jumpTable code) cuts c144.i c144.S

sym_walk w200 := run code (jumpTable code) cuts c200.i c200.S

end

end ProverX64V3Clmul.Whir.EvalSk
