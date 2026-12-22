module

public import ProverX64V3Clmul.Hash.Cuts
public meta import ProverX64V3Clmul.Hash.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# The links' `reserve_rehash`, x86v3clmul: the walks (the entry and the resize)

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), over the literal jump table `jt`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w33 := run code jt cuts c33.i c33.S
sym_walk w42 := run code jt cuts c42.i c42.S
sym_walk w54 := run code jt cuts c54.i c54.S
sym_walk w61 := run code jt cuts c61.i c61.S
sym_walk w73 := run code jt cuts c73.i c73.S
sym_walk w103 := run code jt cuts c103.i c103.S
sym_walk w77 := run code jt cuts c77.i c77.S
sym_walk w83 := run code jt cuts c83.i c83.S
sym_walk w90 := run code jt cuts c90.i c90.S
sym_walk w131 := run code jt cuts c131.i c131.S
sym_walk w150 := run code jt cuts c150.i c150.S

/-- The panic's call (`.LBB275_42`): RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop302 := run code jt [] 302 stopS

end

end ProverX64V3Clmul.Hash
