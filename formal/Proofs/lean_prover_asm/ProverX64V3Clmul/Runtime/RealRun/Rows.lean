module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rows.KeccakF
public import ProverX64V3Clmul.Runtime.RealRun.Rows.DfKept
public import ProverX64V3Clmul.Runtime.RealRun.Rows.TableFill
public import ProverX64V3Clmul.Runtime.RealRun.Code
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C202
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C306
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C405
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1210
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C206Run

/-!
# The rows of the real-run check

`rows`: one line for each file of `Rows/`. `realrun --stops` prints the stops they need; `realrun --check DIR` checks them
on a record.

`hostRow`: the record's host itself: the layout passes `structuralOkExt`, the image's functions are pinned ones, and their
bytes in the record's first stop decode to the pinned code (`codeB`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- The record's host: the layout passes `structuralOkExt`, each function of the image is pinned. -/
def hostRow : Row where
  id := "host"
  thm := "Rec.host"
  stops := []
  premises := [
    ⟨"structuralOkExt", [], fun c ↦ (verdictOf c.host.isSome "the layout fails structuralOkExt", "")⟩,
    ⟨"pinned functions", [], fun c ↦
      (verdictOf c.rcd.unknownFns.isEmpty (", ".intercalate c.rcd.unknownFns), s!"{c.rcd.fns.length} functions")⟩,
    codePremise]

/-- **The rows.** -/
def rows : List Row := [
  hostRow,
  Rows.keccakFRow,
  Rows.memcpyRow,
  Rows.memsetRow,
  Rows.windowRow,
  Rows.dfKeptRow,
  Rows.p05,
  Rows.p0910,
  Rows.c202,
  Rows.c306,
  Rows.c405,
  Rows.c1210,
  Rows.c1213,
  Rows.c206Run]

end

end ProverX64V3Clmul.Runtime.RealRun
