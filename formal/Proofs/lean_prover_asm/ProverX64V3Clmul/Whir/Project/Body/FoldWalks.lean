module

public import ProverX64V3Clmul.Whir.Project.Body.FoldBits
public import ProverX64V3Clmul.Whir.Project.Body.ByteForm
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Body.Jumps
public meta import ProverX64V3Clmul.Whir.Project.Body.PjKit
public meta import ProverX64V3Clmul.Whir.Project.Body.FoldBits
public meta import ProverX64V3Clmul.Whir.Project.Body.ByteForm
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the walks of a block's fold, but those of the bit transpose

`F…`: the walk from a cut, one for each limb where the cut has one. `nibB`: the bound of a column's offset, which the loads from the frame need.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

sym_walk F3718 := run code jl cutsY c3718.i c3718.S
sym_walk F3733 := run code jl cutsY c3733.i c3733.S
sym_walk F3958 := run code jl cutsY c3958.i c3958.S
sym_walk F3991 := run code jl cutsY c3991.i c3991.S
sym_walk F3997 := run code jl cutsY c3997.i c3997.S
sym_walk F3644 := run code jl cutsY (c3644 127).i (c3644 127).S
sym_walk F3738_0 := run code jl cutsY (c3738 0).i (c3738 0).S
sym_walk F3738_1 := run code jl cutsY (c3738 1).i (c3738 1).S
sym_walk F3738_2 := run code jl cutsY (c3738 2).i (c3738 2).S
sym_walk F3807_0 := run code jl cutsY (c3807 0).i (c3807 0).S
sym_walk F3807_1 := run code jl cutsY (c3807 1).i (c3807 1).S
sym_walk F3807_2 := run code jl cutsY (c3807 2).i (c3807 2).S
sym_walk F3914_0 := run code jl cutsY (c3914 0).i (c3914 0).S
sym_walk F3914_1 := run code jl cutsY (c3914 1).i (c3914 1).S
sym_walk F3914_2 := run code jl cutsY (c3914 2).i (c3914 2).S

/-- The column's offset in the frame is at most `8128`. -/
def nibB : List (Sym × Nat) := [(.var 143, 8129)]

sym_walk_shared F3750_0 := run code jl cutsY (c3750 0).i (withB (c3750 0) nibB)
sym_walk_shared F3750_1 := run code jl cutsY (c3750 1).i (withB (c3750 1) nibB)
sym_walk_shared F3750_2 := run code jl cutsY (c3750 2).i (withB (c3750 2) nibB)
sym_walk_shared F3857_0 := run code jl cutsY (c3857 0).i (withB (c3857 0) nibB)
sym_walk_shared F3857_1 := run code jl cutsY (c3857 1).i (withB (c3857 1) nibB)
sym_walk_shared F3857_2 := run code jl cutsY (c3857 2).i (withB (c3857 2) nibB)

end

end ProverX64V3Clmul.Whir.Project.Body
