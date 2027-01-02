module

public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure02
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.FoldMsg.Stage.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure02

/-!
# `fold_and_msg_lsb`'s inner closure: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Stage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Closure0Closure02

set_option Elab.async false

public section

sym_walk_shared wE := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts cE.i cE.S
sym_walk_shared wN := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts cN.i cN.S
sym_walk_shared wX := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts cX.i cX.S
sym_walk_shared wV0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cV false).i (cV false).S
sym_walk_shared wV1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cV true).i (cV true).S
sym_walk_shared wP0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cP false).i (cP false).S
sym_walk_shared wP1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cP true).i (cP true).S
sym_walk_shared wO0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cO false).i (cO false).S
sym_walk_shared wO1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cO true).i (cO true).S
sym_walk_shared wT0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cT false).i (cT false).S
sym_walk_shared wT1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cT true).i (cT true).S
sym_walk_shared wS0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cS false).i (cS false).S
sym_walk_shared wS1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cS true).i (cS true).S
sym_walk_shared wM0 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cM false).i (cM false).S
sym_walk_shared wM1 := run Closure0Closure02.code (jumpTable Closure0Closure02.code) cuts (cM true).i (cM true).S

end

end ProverX64V3Clmul.Whir.FoldMsg.Stage
