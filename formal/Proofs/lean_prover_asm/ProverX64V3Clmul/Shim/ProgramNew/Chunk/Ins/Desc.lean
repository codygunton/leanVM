module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.DescLA
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.DescLB
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.DescIA
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.DescIB

/-!
# The descent's walks

`wD_ok`: from the descent at a node of length `L ≤ 11`, a leaf or an internal node, the walk's leaves
are `leafOkD`'s.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- **The descent's walks**, a node of length `L ≤ 11`, a leaf or an internal node. -/
theorem wD_ok {sz L : Nat} (hsz : sz = 368 ∨ sz = 464) (hL : L ≤ 11) :
    ∃ lv, run code jt cuts (D sz).i (dS sz L) = some lv ∧ lv.all (leafOkD L sz) = true := by
  rcases hsz with rfl | rfl
  · rcases Nat.lt_or_ge L 6 with h | h
    · exact wDL_okA (Nat.zero_le _) (by omega)
    · exact wDL_okB h hL
  · rcases Nat.lt_or_ge L 6 with h | h
    · exact wDI_okA (Nat.zero_le _) (by omega)
    · exact wDI_okB h hL

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
