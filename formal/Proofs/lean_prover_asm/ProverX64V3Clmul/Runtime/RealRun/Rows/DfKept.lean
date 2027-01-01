module

public import ProverX64V3Clmul.Runtime.RealRun.Df

/-!
# `DfKept`, a known false premise

False for a C library that has a `std` (`not_dfKept_of_std`). No end theorem takes it. This row is one of the tool's own tests (`run.py test`), and `FAILS` is the expected answer.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

@[expose] public section

def dfKeptRow : Row where
  id := "test:DfKept"
  thm := "ProverX64V3Clmul.DispKit.LibDf.of_kept"
  stops := []
  premises := [{ name := "DfKept", check := fun c ↦ c.onHost fun h ↦ (dfKeptV h, "") }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
