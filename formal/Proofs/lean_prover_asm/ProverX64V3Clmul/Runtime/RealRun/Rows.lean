module

public import ProverX64V3Clmul.Runtime.RealRun.Load
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotMem
public import ProverX64V3Clmul.Runtime.RealRun.Rows.GotAlloc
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
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1C8
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C3
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C4C5
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Plain
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2C3
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2C4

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
  Rows.mallocRow,
  Rows.windowRow,
  Rows.dfKeptRow,
  Rows.p05,
  Rows.p0910,
  Rows.c202,
  Rows.c306,
  Rows.c405,
  Rows.c1210,
  Rows.c1213,
  Rows.c206Run,
  Rows.c205,
  Rows.c1217log10] ++
  Rows.c12Calls ++
  -- Lane A's plain rows, at the record's stop ids (`Row.global`). C2.01 is `Rows.keccakFRow`.
  [Rows.c108, Rows.c803,
   Rows.c203, Rows.c203Confined, Rows.c204, Rows.c204Normal, Rows.c206, Rows.c207Absorb,
   Rows.c301, Rows.c303, Rows.c304, Rows.c305, Rows.c308,
   Rows.c401, Rows.c402, Rows.c502, Rows.c503, Rows.c503Complete, Rows.c505Finish,
   Rows.c1212, Rows.c1216, Rows.c1217entropy].map Rows.Row.global ++
  -- The open Wave 2 rows of lane A (C3.02, C3.03, C3.07, C4.04, C4.06, C4.07, C4.08).
  [Rows.c302, Rows.c302Input, Rows.c303Stored, Rows.c303Seg, Rows.c307Bound, Rows.c307Provenance, Rows.c307Stops,
   Rows.c307Handoff, Rows.c307HandoffProv,
   Rows.c404, Rows.c406, Rows.c407, Rows.c408Body, Rows.c408Pre, Rows.c408Comp].map Rows.Row.global

end

end ProverX64V3Clmul.Runtime.RealRun
