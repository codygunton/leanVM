module

public import ProverX64V3Clmul.Hash.Cuts
public meta import ProverX64V3Clmul.Hash.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# The links' `reserve_rehash`, x86v3clmul: the walks (the in-place rehash)

Each cut's walk to the next cuts, checked by the kernel (`sym_walk`), over the literal jump table `jt`.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

set_option Elab.async false

@[expose] public section

sym_walk w178 := run code jt cuts c178.i c178.S
sym_walk w161 := run code jt cuts c161.i c161.S
sym_walk w173 := run code jt cuts c173.i c173.S
sym_walk w188 := run code jt cuts c188.i c188.S
sym_walk w264 := run code jt cuts c264.i c264.S
sym_walk w193 := run code jt cuts c193.i c193.S
sym_walk w199 := run code jt cuts c199.i c199.S
sym_walk w239 := run code jt cuts c239.i c239.S
sym_walk w204 := run code jt cuts c204.i c204.S
sym_walk w210 := run code jt cuts c210.i c210.S
sym_walk w254 := run code jt cuts c254.i c254.S
sym_walk w259 := run code jt cuts c259.i c259.S
sym_walk w228 := run code jt cuts c228.i c228.S
sym_walk w280 := run code jt cuts c280.i c280.S
sym_walk w284 := run code jt cuts c284.i c284.S

end

end ProverX64V3Clmul.Hash
