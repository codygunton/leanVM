module

public import ProverX64V3Clmul.Whir.Rounds.Msg.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Rounds.Msg.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb

/-!
# `round_msg_lsb`: the walks between its cuts (x86-64)
-/

namespace ProverX64V3Clmul.Whir.Rounds.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

sym_walk w0 := run WhirRoundMsgLsb.code jt cuts c0.i c0.S
sym_walk w47 := run WhirRoundMsgLsb.code jt cuts c47.i c47.S
sym_walk w76 := run WhirRoundMsgLsb.code jt cuts c76.i c76.S
sym_walk w165 := run WhirRoundMsgLsb.code jt cuts c165.i c165.S
sym_walk w195 := run WhirRoundMsgLsb.code jt cuts c195.i c195.S
sym_walk w213 := run WhirRoundMsgLsb.code jt cuts c213.i c213.S
sym_walk w230 := run WhirRoundMsgLsb.code jt cuts c230.i c230.S
sym_walk w235 := run WhirRoundMsgLsb.code jt cuts c235.i c235.S
sym_walk w245 := run WhirRoundMsgLsb.code jt cuts c245.i c245.S
sym_walk w257 := run WhirRoundMsgLsb.code jt cuts c257.i c257.S
sym_walk w373 := run WhirRoundMsgLsb.code jt cuts c373.i c373.S
sym_walk w401 := run WhirRoundMsgLsb.code jt cuts c401.i c401.S
sym_walk w457 := run WhirRoundMsgLsb.code jt cuts c457.i c457.S
sym_walk w472 := run WhirRoundMsgLsb.code jt cuts c472.i c472.S
sym_walk w483 := run WhirRoundMsgLsb.code jt cuts c483.i c483.S

end

end ProverX64V3Clmul.Whir.Rounds.Msg
