module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidB.RunAlloc
public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `1664` on: the run across an allocation (x86-64)

The statements (c) of `MidState`: `allocStmt` (`AllocStmt`, a block handed out joins the run's
blocks) and `allocNullStmt` (`AllocNullStmt`, a failed allocation), by `RunT.alloc` and
`RunT.allocNull` (`MidB.RunAlloc`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

public section

/-- **(c) The run across an allocation that hands out a block.** -/
theorem allocStmt [Kraken.Labels] : AllocStmt :=
  fun he h hr hpost hh hl ↦ h.alloc he hr hpost hh hl

/-- **(c) The run across a failed allocation.** -/
theorem allocNullStmt [Kraken.Labels] : AllocNullStmt :=
  fun he h hr hpost hl ↦ h.allocNull he hr hpost hl

end

#guard_axioms allocStmt
#guard_axioms allocNullStmt

end ProverX64V3Clmul.KeccakGkr.Prove
