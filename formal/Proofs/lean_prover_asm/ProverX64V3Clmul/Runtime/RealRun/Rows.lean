module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Host
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1C8
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_01
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_03_serialPowers
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_04_eqEval
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_06
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_06_returns
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_07
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C206Run
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C306
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C405
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C4C5
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9_05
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
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Blocked
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C8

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
  Rows.c108,
  Rows.c803,
  Rows.rowC1_01,
  Rows.rowC1_03,
  Rows.rowC1_03_serialPowers,
  Rows.rowC1_04_eqEval,
  Rows.rowC1_05,
  Rows.rowC1_06,
  Rows.rowC1_05_returns,
  Rows.rowC1_06_returns,
  Rows.rowC1_07,
  Rows.rowC1_07Entry,
  Rows.rowC1_07Sample,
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
  Rows.rowC9_05,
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
  Rows.windowRow,
  Rows.w3C701StackLog,
  Rows.w3C703,
  Rows.w3C703Windows,
  Rows.w3C704,
  Rows.w3C705,
  Rows.w3C706,
  Rows.w3C707,
  Rows.w3C806,
  Rows.w3C806Mle,
  Rows.w3C807,
  Rows.w3C807Slot,
  Rows.w3C1001,
  Rows.w3C1002,
  Rows.w3C1003,
  Rows.w3C1004,
  Rows.w3C1005,
  Rows.w3C1005Six,
  Rows.w3C1006,
  Rows.w3C1006Later,
  Rows.w3C1007,
  Rows.w3C1007Terminal,
  Rows.w3C1008,
  Rows.w3C1009,
  Rows.w3C1009Terminal,
  Rows.w3C1010,
  Rows.w3C1011,
  Rows.w3C1012,
  Rows.w3C701,
  Rows.w3C701Accepted,
  Rows.w3C702Inputs,
  Rows.w3C702,
  Rows.w3C709,
  Rows.w3C801,
  Rows.w3C802,
  Rows.w3C804,
  Rows.w3C804Fold,
  Rows.w3C805Root,
  Rows.w3C805,
  Rows.w3C808,
  Rows.w3C809,
  Rows.w3C810Column,
  Rows.w3C810] ++
  Rows.c12Calls).map Rows.Row.named

end

end ProverX64V3Clmul.Runtime.RealRun
