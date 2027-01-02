module

public import ProverX64V3Clmul.Whir.AdjacentDots.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirAdjacentDots
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.AdjacentDots.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirAdjacentDots

/-!
# `whir::adjacent_dots`: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.AdjacentDots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.WhirAdjacentDots

set_option Elab.async false

public section

sym_walk_shared wE := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts entry.i entry.S
sym_walk_shared w39 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts c39.i c39.S
sym_walk_shared w67 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b67.i b67.S
sym_walk_shared w106 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b106.i b106.S
sym_walk_shared w145 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b145.i b145.S
sym_walk_shared w184 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b184.i b184.S
sym_walk_shared w223 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b223.i b223.S
sym_walk_shared w285 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b285.i b285.S
sym_walk_shared w346 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b346.i b346.S
sym_walk_shared w409 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b409.i b409.S
sym_walk_shared w472 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b472.i b472.S
sym_walk_shared w628 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts b628.i b628.S
sym_walk_shared w664 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts c664.i c664.S
sym_walk_shared w688 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts c688.i c688.S
sym_walk_shared w757 := run WhirAdjacentDots.code (jumpTable WhirAdjacentDots.code) cuts c757.i c757.S

end

end ProverX64V3Clmul.Whir.AdjacentDots
