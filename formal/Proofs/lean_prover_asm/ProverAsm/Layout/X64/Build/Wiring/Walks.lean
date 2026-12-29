module

public import ProverAsm.Layout.X64.Build.Wiring.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Wiring.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The bus's wiring in `cpu::prove_execution`: the walks

One walk from each cut of `Cuts.lean` that is not a loop's. The loops' turns are in `Turns.lean`.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code jt cuts k0.i k0.S
sym_walk w1 := run code jt cuts k1.i k1.S
sym_walk w2 := run code jt cuts k2.i k2.S
sym_walk w3 := run code jt cuts k3.i k3.S
sym_walk w4 := run code jt cuts k4.i k4.S
sym_walk w5 := run code jt cuts k5.i k5.S
sym_walk w6 := run code jt cuts k6.i k6.S
sym_walk w7 := run code jt cuts k7.i k7.S
sym_walk w8 := run code jt cuts k8.i k8.S
sym_walk w9 := run code jt cuts k9.i k9.S
sym_walk w10 := run code jt cuts k10.i k10.S
sym_walk w11 := run code jt cuts k11.i k11.S
sym_walk w12 := run code jt cuts k12.i k12.S
sym_walk w13 := run code jt cuts k13.i k13.S
sym_walk w14 := run code jt cuts k14.i k14.S
sym_walk w15 := run code jt cuts k15.i k15.S
sym_walk w16 := run code jt cuts k16.i k16.S
sym_walk w17 := run code jt cuts k17.i k17.S
sym_walk w18 := run code jt cuts k18.i k18.S
sym_walk s4261 := run code jt cuts 4261 (stopC 4261).S
sym_walk s4509 := run code jt cuts 4509 (stopC 4509).S
sym_walk s7877 := run code jt cuts 7877 (stopC 7877).S
sym_walk s7889 := run code jt cuts 7889 (stopC 7889).S

end

end ProverAsm.Layout.X64.Wiring
