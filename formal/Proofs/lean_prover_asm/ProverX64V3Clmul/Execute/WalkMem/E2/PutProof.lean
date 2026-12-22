module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCall

/-!
# `walk::<Mem>`'s inlined `Machine::put` of one cell (x86-64): `put_cell`

`put_cell : PutCellOk`: one copy of the inlined put, from its lookup or its `Mem::grow` block,
reaches `PutPost`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

@[expose] public section

/-- **One inlined put** (`PutCellOk`). -/
theorem put_cell [Host] : PutCellOk := by
  sorry

end

end ProverX64V3Clmul.Execute.WalkMem.E2
