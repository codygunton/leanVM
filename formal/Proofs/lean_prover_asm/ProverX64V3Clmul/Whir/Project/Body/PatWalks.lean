module

public import ProverX64V3Clmul.Whir.Project.Body.Jumps
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Jumps
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of a sweep's pass over the patterns

The walks from `c3370` to `c3546` (`P…`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- `c3416` before its pattern's words are regions. -/
def c3416p : Cut2 := cut 3416 [] [] [(120, 32)] rP svW vC [tagA]

sym_walk P3370 := run code jl cutsW c3370.i c3370.S
sym_walk P3389 := run code jl cutsW c3389.i c3389.S
sym_walk P3408 := run code jl cutsW c3408.i c3408.S
sym_walk P3411 := run code jl cutsW c3411.i c3411.S
sym_walk P3416 := run code jl cutsW c3416.i c3416.S
sym_walk P3456 := run code jl cutsW c3456.i c3456.S
sym_walk_shared P3501 := run code jl cutsW c3501.i c3501.S
sym_walk P3536 := run code jl cutsW c3536.i c3536.S
sym_walk P3404 := run code jl cutsW c3404.i c3404.S

end

end ProverX64V3Clmul.Whir.Project.Body
