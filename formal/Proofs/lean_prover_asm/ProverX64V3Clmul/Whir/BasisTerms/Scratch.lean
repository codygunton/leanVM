module

public import ProverX64V3Clmul.Whir.BasisTerms.Cuts
public import ProverX64V3Clmul.Whir.ChunkWalk.Memset
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02
public meta import ProverX64V3Clmul.Whir.BasisTerms.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02

/-!
# `Terms::lift`'s blocks: the code between the cuts

The walks (`w…`), the ghosts that each edge sets (`σ…`), and what the kernel checks of them: the edges (`e…`), the calls of `memset` (`c…`), and that the words of the
products, of their sums, of the reductions and of the stores are the kernels' forms. `σXY` and `eXY` are those of the edge from the cut `cX` to the cut `cY`.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02
open ProverX64V3Clmul.KeccakGkr.RowsSums (mkσG)

set_option Elab.async false

@[expose] public section

sym_walk_shared wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk_shared wR := run code (jumpTable code) cuts (cR 42).i (cR 42).S
sym_walk_shared wC := run code (jumpTable code) cuts cC.i cC.S
sym_walk_shared wT := run code (jumpTable code) cuts cT.i cT.S
sym_walk_shared wW := run code (jumpTable code) cuts cW.i cW.S
sym_walk_shared wZ := run code (jumpTable code) cuts cZ.i cZ.S
sym_walk_shared wN := run code (jumpTable code) cuts cN.i cN.S
sym_walk_shared wX := run code (jumpTable code) cuts cX.i cX.S

end

end ProverX64V3Clmul.Whir.BasisTerms
