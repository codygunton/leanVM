module

public import ProverX64V3Clmul.Hash.Copy.Cuts
public meta import ProverX64V3Clmul.Hash.Copy.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellClosure0
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The seeds' `reserve_rehash`, x86v3clmul: the walks

Each cut's walk to the next cuts (`Copy.Layout`'s cuts for `Copy.seeds`), checked by the kernel
(`sym_walk`), over the literal jump table. A walk's name is its cut's in the links' copy.
-/

namespace ProverX64V3Clmul.Hash.Seeds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Hash.Copy
open ProverX64V3Clmul.Execute.ExecuteCellClosure0 (code)

set_option Elab.async false

@[expose] public section

/-! ## The resize -/

sym_walk wEntry := run code seedsJt seeds.cuts (seeds.entry).i (seeds.entry).S
sym_walk w33 := run code seedsJt seeds.cuts (seeds.c33).i (seeds.c33).S
sym_walk w42 := run code seedsJt seeds.cuts (seeds.c42).i (seeds.c42).S
sym_walk w54 := run code seedsJt seeds.cuts (seeds.c54).i (seeds.c54).S
sym_walk w61 := run code seedsJt seeds.cuts (seeds.c61).i (seeds.c61).S
sym_walk w73 := run code seedsJt seeds.cuts (seeds.c73).i (seeds.c73).S
sym_walk w103 := run code seedsJt seeds.cuts (seeds.c103).i (seeds.c103).S
sym_walk w77 := run code seedsJt seeds.cuts (seeds.c77).i (seeds.c77).S
sym_walk w83 := run code seedsJt seeds.cuts (seeds.c83).i (seeds.c83).S
sym_walk w90 := run code seedsJt seeds.cuts (seeds.c90).i (seeds.c90).S
sym_walk w131 := run code seedsJt seeds.cuts (seeds.c131).i (seeds.c131).S
sym_walk w150 := run code seedsJt seeds.cuts (seeds.c150).i (seeds.c150).S

/-- The panic's call: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wStop := run code seedsJt [] 319 stopS

/-! ## The in-place rehash -/

sym_walk w178 := run code seedsJt seeds.cuts (seeds.c178).i (seeds.c178).S
sym_walk w161 := run code seedsJt seeds.cuts (seeds.c161).i (seeds.c161).S
sym_walk w173 := run code seedsJt seeds.cuts (seeds.c173).i (seeds.c173).S
sym_walk w188 := run code seedsJt seeds.cuts (seeds.c188).i (seeds.c188).S
sym_walk w264 := run code seedsJt seeds.cuts (seeds.c264).i (seeds.c264).S
sym_walk w193 := run code seedsJt seeds.cuts (seeds.c193).i (seeds.c193).S
sym_walk w199 := run code seedsJt seeds.cuts (seeds.c199).i (seeds.c199).S
sym_walk w239 := run code seedsJt seeds.cuts (seeds.c239).i (seeds.c239).S
sym_walk w204 := run code seedsJt seeds.cuts (seeds.c204).i (seeds.c204).S
sym_walk w210 := run code seedsJt seeds.cuts (seeds.c210).i (seeds.c210).S
sym_walk w254 := run code seedsJt seeds.cuts (seeds.c254).i (seeds.c254).S
sym_walk w259 := run code seedsJt seeds.cuts (seeds.c259).i (seeds.c259).S
sym_walk w228 := run code seedsJt seeds.cuts (seeds.c228).i (seeds.c228).S
sym_walk w280 := run code seedsJt seeds.cuts (seeds.c280).i (seeds.c280).S
sym_walk w284 := run code seedsJt seeds.cuts (seeds.c284).i (seeds.c284).S

end

end ProverX64V3Clmul.Hash.Seeds
