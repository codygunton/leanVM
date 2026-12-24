module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PlaceWalk

/-!
# The descent's walks: an internal node of length 6 to 11

One walk per node length, from the cut's state with the length known (`dS`), its leaves checked
against `leafOkD` here, in the walks' module.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wDI6 := run code jt cuts DI.i (dS 464 6)
sym_walk wDI7 := run code jt cuts DI.i (dS 464 7)
sym_walk wDI8 := run code jt cuts DI.i (dS 464 8)
sym_walk wDI9 := run code jt cuts DI.i (dS 464 9)
sym_walk wDI10 := run code jt cuts DI.i (dS 464 10)
sym_walk wDI11 := run code jt cuts DI.i (dS 464 11)

/-- The walks at an internal node of length 6 to 11: their leaves are `leafOkD`'s. -/
theorem wDI_okB {L : Nat} (h1 : 6 ≤ L) (h2 : L ≤ 11) :
    ∃ lv, run code jt cuts (D 464).i (dS 464 L) = some lv ∧ lv.all (leafOkD L 464) = true := by
  interval_cases L
  · exact ⟨_, wDI6, by decide +kernel⟩
  · exact ⟨_, wDI7, by decide +kernel⟩
  · exact ⟨_, wDI8, by decide +kernel⟩
  · exact ⟨_, wDI9, by decide +kernel⟩
  · exact ⟨_, wDI10, by decide +kernel⟩
  · exact ⟨_, wDI11, by decide +kernel⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
