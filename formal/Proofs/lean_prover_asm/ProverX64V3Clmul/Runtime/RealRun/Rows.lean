module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Host
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_17_entropy
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_08
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C206Run
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_03_confined
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_04
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_04_normal
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_06
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C2_07_absorb
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C302
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C306
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C307Bound
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C307Stops
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3_01
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3_04
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3_05
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3_08
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C404
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C405
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C406
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C407
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C408Body
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C408L0
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C408Pre
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C4_01
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C4_02
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_02
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_03_complete
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5_05_finish
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C8_03
public import ProverX64V3Clmul.Runtime.RealRun.Rows.DfKept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotAlloc
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rows.KeccakF
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910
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
  Rows.c1201memmove,
  Rows.c1201bcmp,
  Rows.c1202calloc,
  Rows.c1202posixMemalign,
  Rows.c1203free,
  Rows.c1203realloc,
  Rows.c1217log10,
  Rows.c1217destructor,
  Rows.c1210,
  Rows.c1213,
  Rows.rowC12_12,
  Rows.rowC12_17_entropy,
  Rows.rowC1_05,
  Rows.rowC1_08,
  Rows.c202,
  Rows.c206Run,
  Rows.rowC2_03,
  Rows.rowC2_03_confined,
  Rows.rowC2_04,
  Rows.rowC2_04_normal,
  Rows.rowC2_05,
  Rows.rowC2_06,
  Rows.rowC2_07_absorb,
  Rows.rowC302,
  Rows.c306,
  Rows.rowC307Bound,
  Rows.rowC307Stops,
  Rows.rowC3_01,
  Rows.rowC3_03,
  Rows.rowC3_04,
  Rows.rowC3_05,
  Rows.rowC3_08,
  Rows.rowC404,
  Rows.c405,
  Rows.rowC406,
  Rows.rowC407,
  Rows.rowC408Body,
  Rows.rowC408L0,
  Rows.rowC408Pre,
  Rows.rowC4_01,
  Rows.rowC4_02,
  Rows.rowC5_02,
  Rows.rowC5_03,
  Rows.rowC5_03_complete,
  Rows.rowC5_05_finish,
  Rows.rowC8_03,
  Rows.dfKeptRow,
  Rows.mallocRow,
  Rows.memcpyRow,
  Rows.memsetRow,
  Rows.keccakFRow,
  Rows.p05,
  Rows.p0910,
  Rows.windowRow] ++
  Rows.c12Calls).map Rows.Row.named

end

end ProverX64V3Clmul.Runtime.RealRun
