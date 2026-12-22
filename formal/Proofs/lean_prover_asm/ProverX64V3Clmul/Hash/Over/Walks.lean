module

public import ProverX64V3Clmul.Hash.Over.Cuts
public meta import ProverX64V3Clmul.Hash.Over.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), over the literal jump table `jt`.
-/

namespace ProverX64V3Clmul.Hash.Over

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsOverClosure0 (code)

set_option Elab.async false

@[expose] public section

/-! ## The resize -/

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w33 := run code jt cuts c33.i c33.S
sym_walk w42 := run code jt cuts c42.i c42.S
sym_walk w54 := run code jt cuts c54.i c54.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk w73 := run code jt cuts c73.i c73.S
sym_walk w107 := run code jt cuts c107.i c107.S
sym_walk w77 := run code jt cuts c77.i c77.S
sym_walk w83 := run code jt cuts c83.i c83.S
sym_walk w90 := run code jt cuts c90.i c90.S
sym_walk w135 := run code jt cuts c135.i c135.S
sym_walk w154 := run code jt cuts c154.i c154.S

/-- The panic's call (`.LBB277_42`): RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop319 := run code jt [] 319 stopS

/-! ## The in-place rehash -/

sym_walk w182 := run code jt cuts c182.i c182.S
sym_walk w165 := run code jt cuts c165.i c165.S
sym_walk w177 := run code jt cuts c177.i c177.S
sym_walk w192 := run code jt cuts c192.i c192.S
sym_walk w277 := run code jt cuts c277.i c277.S
sym_walk w197 := run code jt cuts c197.i c197.S
sym_walk w203 := run code jt cuts c203.i c203.S
sym_walk w252 := run code jt cuts c252.i c252.S
sym_walk w208 := run code jt cuts c208.i c208.S
sym_walk w214 := run code jt cuts c214.i c214.S
sym_walk w267 := run code jt cuts c267.i c267.S
sym_walk w272 := run code jt cuts c272.i c272.S
sym_walk w233 := run code jt cuts c233.i c233.S
sym_walk w295 := run code jt cuts c295.i c295.S
sym_walk w301 := run code jt cuts c301.i c301.S

end

end ProverX64V3Clmul.Hash.Over
