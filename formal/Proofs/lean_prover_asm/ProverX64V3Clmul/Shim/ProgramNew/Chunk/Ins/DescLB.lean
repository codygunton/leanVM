module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk

/-!
# The descent's walks: a leaf of length 6 to 11

One walk per node length, from the cut's state with the length known (`dS`), its leaves checked
against `leafOkD` here, in the walks' module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wDL6 := run code jt cuts DL.i (dS 368 6)
sym_walk wDL7 := run code jt cuts DL.i (dS 368 7)
sym_walk wDL8 := run code jt cuts DL.i (dS 368 8)
sym_walk wDL9 := run code jt cuts DL.i (dS 368 9)
sym_walk wDL10 := run code jt cuts DL.i (dS 368 10)
sym_walk wDL11 := run code jt cuts DL.i (dS 368 11)

/-- The walks at a leaf of length 6 to 11: their leaves are `leafOkD`'s. -/
theorem wDL_okB {L : Nat} (h1 : 6 ≤ L) (h2 : L ≤ 11) :
    ∃ lv, run code jt cuts (D 368).i (dS 368 L) = some lv ∧ lv.all (leafOkD L 368) = true := by
  interval_cases L
  · exact ⟨_, wDL6, by decide +kernel⟩
  · exact ⟨_, wDL7, by decide +kernel⟩
  · exact ⟨_, wDL8, by decide +kernel⟩
  · exact ⟨_, wDL9, by decide +kernel⟩
  · exact ⟨_, wDL10, by decide +kernel⟩
  · exact ⟨_, wDL11, by decide +kernel⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
