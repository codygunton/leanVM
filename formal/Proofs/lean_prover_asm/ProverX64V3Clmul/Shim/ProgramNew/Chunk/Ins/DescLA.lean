module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk

/-!
# The descent's walks: a leaf of length at most 5

One walk per node length, from the cut's state with the length known (`dS`), its leaves checked
against `leafOkD` here, in the walks' module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wDL0 := run code jt cuts DL.i (dS 368 0)
sym_walk wDL1 := run code jt cuts DL.i (dS 368 1)
sym_walk wDL2 := run code jt cuts DL.i (dS 368 2)
sym_walk wDL3 := run code jt cuts DL.i (dS 368 3)
sym_walk wDL4 := run code jt cuts DL.i (dS 368 4)
sym_walk wDL5 := run code jt cuts DL.i (dS 368 5)

/-- The walks at a leaf of length at most 5: their leaves are `leafOkD`'s. -/
theorem wDL_okA {L : Nat} (h1 : 0 ≤ L) (h2 : L ≤ 5) :
    ∃ lv, run code jt cuts (D 368).i (dS 368 L) = some lv ∧ lv.all (leafOkD L 368) = true := by
  interval_cases L
  · exact ⟨_, wDL0, by decide +kernel⟩
  · exact ⟨_, wDL1, by decide +kernel⟩
  · exact ⟨_, wDL2, by decide +kernel⟩
  · exact ⟨_, wDL3, by decide +kernel⟩
  · exact ⟨_, wDL4, by decide +kernel⟩
  · exact ⟨_, wDL5, by decide +kernel⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
