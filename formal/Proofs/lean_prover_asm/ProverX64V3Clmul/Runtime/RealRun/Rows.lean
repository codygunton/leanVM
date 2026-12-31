module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Host
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_04
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_18Io
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1C8
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C206Run
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C306
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C405
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C4C5
public import ProverX64V3Clmul.Runtime.RealRun.Rows.COnce
public import ProverX64V3Clmul.Runtime.RealRun.Rows.CPool
public import ProverX64V3Clmul.Runtime.RealRun.Rows.CStackBudget
public import ProverX64V3Clmul.Runtime.RealRun.Rows.CTopology
public import ProverX64V3Clmul.Runtime.RealRun.Rows.CVec
public import ProverX64V3Clmul.Runtime.RealRun.Rows.DfKept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotAlloc
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rows.KeccakF
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Plain
public import ProverX64V3Clmul.Runtime.RealRun.Rows.TableFill

/-!
# The rows of the real-run check

Written by `scripts/realrun/run.py index` from the files in `Rows/`: each `def NAME : Row` or `List Row`. A row with the local stop names of `Kit.lean` (`entry`, `site`, `callee`) gets the record's.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- **The rows.** -/
def rows : List Row := ([
  Rows.hostRow,
  Rows.c1212,
  Rows.c1216,
  Rows.c1217entropy,
  Rows.c1217destructor,
  Rows.c1210,
  Rows.c1213,
  Rows.rowC12_04,
  Rows.rowC1218Io,
  Rows.c108,
  Rows.c803,
  Rows.rowC1_05,
  Rows.c203,
  Rows.c203Confined,
  Rows.c204,
  Rows.c204Normal,
  Rows.c206,
  Rows.c207Absorb,
  Rows.c202,
  Rows.c206Run,
  Rows.c301,
  Rows.c303,
  Rows.c304,
  Rows.c305,
  Rows.c308,
  Rows.c306,
  Rows.c405,
  Rows.c401,
  Rows.c402,
  Rows.c502,
  Rows.c503,
  Rows.c503Complete,
  Rows.c505Finish,
  Rows.rowC1214,
  Rows.rowC1214state,
  Rows.rowC1208,
  Rows.rowC1205Budget,
  Rows.rowC1207,
  Rows.rowC1218Vec,
  Rows.dfKeptRow,
  Rows.mallocRow,
  Rows.memcpyRow,
  Rows.memsetRow,
  Rows.keccakFRow,
  Rows.p05,
  Rows.p0910,
  Rows.c205,
  Rows.c1217log10,
  Rows.windowRow] ++
  Rows.c12Calls).map Rows.Row.named

end

end ProverX64V3Clmul.Runtime.RealRun
