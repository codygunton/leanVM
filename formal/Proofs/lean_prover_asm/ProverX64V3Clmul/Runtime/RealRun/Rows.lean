module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Host
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_01
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_03_serialPowers
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_04_eqEval
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.DfKept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotAlloc
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rows.KeccakF
public import ProverX64V3Clmul.Runtime.RealRun.Rows.TableFill

/-!
# The rows of the real-run check

Written by `scripts/realrun/run.py index` from the files in `Rows/`: each `def NAME : Row`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- **The rows.** -/
def rows : List Row := [
  Rows.hostRow,
  Rows.rowC1_01,
  Rows.rowC1_03,
  Rows.rowC1_03_serialPowers,
  Rows.rowC1_04_eqEval,
  Rows.rowC9_05,
  Rows.dfKeptRow,
  Rows.mallocRow,
  Rows.memcpyRow,
  Rows.memsetRow,
  Rows.keccakFRow,
  Rows.windowRow]

end

end ProverX64V3Clmul.Runtime.RealRun
