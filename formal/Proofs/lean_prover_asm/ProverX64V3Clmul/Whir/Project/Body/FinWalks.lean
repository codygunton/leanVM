module

public import ProverX64V3Clmul.Whir.Project.Body.FinCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.FinCuts
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the walks of its finish

`E…`: the walk from a cut.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

sym_walk E4114 := run code jl cutsX c4114.i c4114.S
sym_walk E4130 := run code jl cutsX (cR false).i (cR false).S
sym_walk E4134 := run code jl cutsX (cR true).i (cR true).S
sym_walk E4163 := run code jl cutsX c4163.i c4163.S
sym_walk E4189 := run code jl cutsX c4189.i c4189.S
sym_walk E4193 := run code jl cutsX c4193.i c4193.S
sym_walk_shared E4249 := run code jl cutsX c4249.i (withB c4249 frB)
sym_walk E4429 := run code jl cutsX c4429.i c4429.S
sym_walk_shared E4468 := run code jl cutsX c4468.i c4468.S
sym_walk E4181 := run code jl cutsX c4181.i c4181.S
sym_walk E4528 := run code jl cutsX c4528.i c4528.S
sym_walk E4564 := run code jl cutsX c4564.i c4564.S
sym_walk E4573 := run code jl cutsX c4573.i c4573.S
sym_walk E4583 := run code jl cutsX (cBit 0 5).i (cBit 0 5).S
sym_walk E4592 := run code jl cutsX (cBit 1 5).i (cBit 1 5).S
sym_walk E4601 := run code jl cutsX (cBit 2 5).i (cBit 2 5).S
sym_walk E4586 := run code jl cutsX c4586.i c4586.S
sym_walk E4595 := run code jl cutsX c4595.i c4595.S
sym_walk E4606 := run code jl cutsX c4606.i c4606.S
sym_walk E4612 := run code jl cutsX c4612.i c4612.S
sym_walk E4649 := run code jl cutsX (c4649 3).i (c4649 3).S
sym_walk E4665 := run code jl cutsX (c4665 190).i (c4665 190).S
sym_walk E4675 := run code jl cutsX c4675.i c4675.S
sym_walk E4680 := run code jl cutsX c4680.i c4680.S

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
