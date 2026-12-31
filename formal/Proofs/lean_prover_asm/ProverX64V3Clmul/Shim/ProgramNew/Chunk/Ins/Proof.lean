module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Main
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Empty
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.KStep
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.DStep
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.LeafMove
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitWalk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.NewRootC

/-!
# W4: a key's placement and the blocks loop's step

`place_step`: the empty map's placement (`place_empty`) and the descent's (`place_descend_of`, from
`kStep`, `dStep`, `leafMove`, `split_leaf`, the climb's level `ClimbStep` and `Climb.new_root`).
`chunk_step`: the blocks loop's step from it (`chunk_step_of_place`). The hypotheses: the climb's
level, the libc calls' contracts (`malloc`, `memmove`, `memcpy`) and `grow_one`'s, within `Sc`
bytes of scratch stack below the function's frame.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Model.End
open ProverAsm.Runtime.X64.GrowOne (GrowOneSmallFail)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A key's placement**, given the climb's level. -/
theorem place_step (hc : ClimbStep rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmal : MallocSpec rt Sc) (hmm : MemmoveSpec rt Sc) (hcp : MemcpySpec rt Sc) : PlaceStep rt S :=
  place_step_of (place_empty hS hSc hmal)
    (place_descend_of (kStep hS) (dStep hS hSc hmal hmm) (leafMove hS hSc hmm)
      (split_leaf hcp hmm hSc hS) hc (Climb.new_root hS hSc hmal))

/-- **W4: the blocks loop's step**, given the climb's level. -/
theorem chunk_step (hc : ClimbStep rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmal : MallocSpec rt Sc) (hmm : MemmoveSpec rt Sc) (hcp : MemcpySpec rt Sc)
    (hgrow : GrowOneSmallFail pnGrowOneSym 2 2 rt Sc) : ChunkStep rt S :=
  chunk_step_of_place (place_step hc hS hSc hmal hmm hcp) hS hSc hgrow

end

end

#guard_axioms place_step
#guard_axioms chunk_step

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
