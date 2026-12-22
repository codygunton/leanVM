module

public import ProverX64V3Clmul.Hash.Copy.Cuts
public meta import ProverX64V3Clmul.Hash.Copy.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts (`Copy.Layout`'s cuts for `Copy.over`), checked by the kernel
(`sym_walk`), over the literal jump table. A walk's name is its cut's in the links' copy.
-/

namespace ProverX64V3Clmul.Hash.Over

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Hash.Copy
open ProverX64V3Clmul.Execute.SegmentsOverClosure0 (code)

set_option Elab.async false

@[expose] public section

/-! ## The resize -/

sym_walk wEntry := run code overJt over.cuts (over.entry).i (over.entry).S
sym_walk w33 := run code overJt over.cuts (over.c33).i (over.c33).S
sym_walk w42 := run code overJt over.cuts (over.c42).i (over.c42).S
sym_walk w54 := run code overJt over.cuts (over.c54).i (over.c54).S
sym_walk w61 := run code overJt over.cuts (over.c61).i (over.c61).S
sym_walk w73 := run code overJt over.cuts (over.c73).i (over.c73).S
sym_walk w103 := run code overJt over.cuts (over.c103).i (over.c103).S
sym_walk w77 := run code overJt over.cuts (over.c77).i (over.c77).S
sym_walk w83 := run code overJt over.cuts (over.c83).i (over.c83).S
sym_walk w90 := run code overJt over.cuts (over.c90).i (over.c90).S
sym_walk w131 := run code overJt over.cuts (over.c131).i (over.c131).S
sym_walk w150 := run code overJt over.cuts (over.c150).i (over.c150).S

/-- The panic's call: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop := run code overJt [] 319 stopS

/-! ## The in-place rehash -/

sym_walk w178 := run code overJt over.cuts (over.c178).i (over.c178).S
sym_walk w161 := run code overJt over.cuts (over.c161).i (over.c161).S
sym_walk w173 := run code overJt over.cuts (over.c173).i (over.c173).S
sym_walk w188 := run code overJt over.cuts (over.c188).i (over.c188).S
sym_walk w264 := run code overJt over.cuts (over.c264).i (over.c264).S
sym_walk w193 := run code overJt over.cuts (over.c193).i (over.c193).S
sym_walk w199 := run code overJt over.cuts (over.c199).i (over.c199).S
sym_walk w239 := run code overJt over.cuts (over.c239).i (over.c239).S
sym_walk w204 := run code overJt over.cuts (over.c204).i (over.c204).S
sym_walk w210 := run code overJt over.cuts (over.c210).i (over.c210).S
sym_walk w254 := run code overJt over.cuts (over.c254).i (over.c254).S
sym_walk w259 := run code overJt over.cuts (over.c259).i (over.c259).S
sym_walk w228 := run code overJt over.cuts (over.c228).i (over.c228).S
sym_walk w280 := run code overJt over.cuts (over.c280).i (over.c280).S
sym_walk w284 := run code overJt over.cuts (over.c284).i (over.c284).S

end

end ProverX64V3Clmul.Hash.Over
