module

public import ProverX64V3Clmul.Whir.RoundMsg.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.RoundMsgLsbClosure2Closure1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.RoundMsg.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RoundMsgLsbClosure2Closure1

/-!
# `round_msg_lsb`'s claim closure: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.RoundMsgLsbClosure2Closure1

set_option Elab.async false

public section

sym_walk_shared wE := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts entry.i entry.S
sym_walk_shared w14 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c14.i c14.S
sym_walk_shared w46 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c46.i c46.S
sym_walk_shared w69 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c69.i c69.S
sym_walk_shared w80 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c80.i c80.S
sym_walk_shared w101 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c101.i c101.S
sym_walk_shared w126 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c126.i c126.S
sym_walk_shared w151 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c151.i c151.S
sym_walk_shared w167 := run RoundMsgLsbClosure2Closure1.code (jumpTable RoundMsgLsbClosure2Closure1.code) cuts c167.i c167.S

end

end ProverX64V3Clmul.Whir.RoundMsg
