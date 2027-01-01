module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.FoldAndMsgLsbClosure0
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.FoldMsg.Task.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.FoldAndMsgLsbClosure0

/-!
# `fold_and_msg_lsb`'s chunk closure: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FoldAndMsgLsbClosure0

set_option Elab.async false

public section

sym_walk_shared wE := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts cE.i cE.S
sym_walk_shared wL := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts cL.i cL.S
sym_walk_shared wC0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cC false).i (cC false).S
sym_walk_shared wC1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cC true).i (cC true).S
sym_walk_shared wR0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cR false).i (cR false).S
sym_walk_shared wR1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cR true).i (cR true).S
sym_walk_shared wA := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts cA.i cA.S
sym_walk_shared wF := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts cF.i cF.S
sym_walk_shared wH0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cH false).i (cH false).S
sym_walk_shared wH1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cH true).i (cH true).S
sym_walk_shared wJ0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cJ false).i (cJ false).S
sym_walk_shared wJ1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cJ true).i (cJ true).S
sym_walk_shared wK0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cK false).i (cK false).S
sym_walk_shared wK1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (cK true).i (cK true).S

sym_walk_shared wI0 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (lineI false) (sLine false)
sym_walk_shared wI1 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts (lineI true) (sLine true)
sym_walk_shared wI2 := run FoldAndMsgLsbClosure0.code (jumpTable FoldAndMsgLsbClosure0.code) cuts 231 (initRo [] [])

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
