module

public import ProverAsm.Commit.X64.Rows.DedupCuts
public import ProverAsm.Commit.X64.Rows.Blocks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.DedupCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the walks of `dedup`
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

sym_walk wD3 := run code jtD cutsD 303 (sd 303).S
sym_walk wD7 := run code jtD cutsD 307 (sd 307).S
sym_walk wDF := run code jtD cutsD 310 cF.S
sym_walk wDX := run code jtD cutsD 320 cX.S
sym_walk wDO := run code jtD cutsD 331 cO.S
sym_walk wDH := run code jtD cutsD 341 cH.S
sym_walk wDE := run code jtD cutsD 460 cE.S
sym_walk wDL := run code jtD cutsD 465 cL.S
sym_walk wDR0 := run code jtD cutsD 470 (cR 470).S
sym_walk wDR1 := run code jtD cutsD 477 (cR 477).S
sym_walk wDC0 := run code jtD cutsD 468 (cC 468).S
sym_walk wDC1 := run code jtD cutsD 471 (cC 471).S
sym_walk wDC2 := run code jtD cutsD 478 (cC 478).S

end

end ProverAsm.Commit.X64.Rows
