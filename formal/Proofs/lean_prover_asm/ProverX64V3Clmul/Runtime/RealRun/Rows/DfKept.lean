module

public import ProverX64V3Clmul.Runtime.RealRun.Df

/-!
# `DfKept`, a premise of the end theorems

False for a C library that has a `std` (`not_dfKept_of_std`): this row is one of the tool's own tests (`run.py test`), and `FAILS` is the expected answer until the premise is replaced.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

@[expose] public section

def dfKeptRow : Row where
  id := "DfKept"
  thm := "ProverAsm.Contract.Prove.ColdLibs.df"
  stops := []
  premises := [{ name := "DfKept", check := fun c ↦ c.onHost fun h ↦ (dfKeptV h, "") }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
