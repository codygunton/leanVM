module

public import ProverX64V3Clmul.Whir.FoldLsbFn.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.FoldLsbFn.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb

/-!
# `fold_lsb`: the walks before its tasks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

sym_walk w0 := run Whir.WhirFoldLsb.code jt cuts c0.i c0.S
sym_walk w19 := run Whir.WhirFoldLsb.code jt cuts c19.i c19.S
sym_walk w25 := run Whir.WhirFoldLsb.code jt cuts c25.i c25.S
sym_walk w42 := run Whir.WhirFoldLsb.code jt cuts c42.i c42.S
sym_walk w173 := run Whir.WhirFoldLsb.code jt cuts c173.i c173.S

sym_walk w180 := run Whir.WhirFoldLsb.code jt cuts c180.i c180.S
end

#print w19.S0
#print w19.S1
#print w180
#print w180.S0
#print w173.S0
#print w0.S1

end ProverX64V3Clmul.Whir.FoldLsbFn
