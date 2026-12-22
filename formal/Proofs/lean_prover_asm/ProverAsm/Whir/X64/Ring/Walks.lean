module

public import ProverAsm.Whir.X64.Ring.Cuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.Ring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wM := run code jt cuts cM.i cM.S
sym_walk wN := run code jt cuts cN.i cN.S
sym_walk wT := run code jt cuts cT.i cT.S
sym_walk wS := run code jt cuts cS.i cS.S
sym_walk wP := run code jt cuts cP.i cP.S
sym_walk wQ := run code jt cuts cQ.i cQ.S
sym_walk wJ := run code jt cuts cJ.i cJ.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wB := run code jt cuts cB.i cB.S

end

end ProverAsm.Whir.X64.Ring
