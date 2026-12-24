module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk

/-!
# The descent's walks: an internal node of length at most 5

One walk per node length, from the cut's state with the length known (`dS`), its leaves checked
against `leafOkD` here, in the walks' module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wDI0 := run code jt cuts DI.i (dS 464 0)
sym_walk wDI1 := run code jt cuts DI.i (dS 464 1)
sym_walk wDI2 := run code jt cuts DI.i (dS 464 2)
sym_walk wDI3 := run code jt cuts DI.i (dS 464 3)
sym_walk wDI4 := run code jt cuts DI.i (dS 464 4)
sym_walk wDI5 := run code jt cuts DI.i (dS 464 5)

/-- The walks at an internal node of length at most 5: their leaves are `leafOkD`'s. -/
theorem wDI_okA {L : Nat} (h1 : 0 ≤ L) (h2 : L ≤ 5) :
    ∃ lv, run code jt cuts (D 464).i (dS 464 L) = some lv ∧ lv.all (leafOkD L 464) = true := by
  interval_cases L
  · exact ⟨_, wDI0, by decide +kernel⟩
  · exact ⟨_, wDI1, by decide +kernel⟩
  · exact ⟨_, wDI2, by decide +kernel⟩
  · exact ⟨_, wDI3, by decide +kernel⟩
  · exact ⟨_, wDI4, by decide +kernel⟩
  · exact ⟨_, wDI5, by decide +kernel⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
