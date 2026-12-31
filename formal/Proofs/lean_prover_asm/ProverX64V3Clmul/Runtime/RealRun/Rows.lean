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
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C7
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C8
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10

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
  -- Wave 3, lane A: C7, C8, C10 (`Rows/W3C7.lean`, `W3C8.lean`, `W3C10.lean`), at the recorder's ids (`Row.gid`).
  [Rows.W3.c701Body, Rows.W3.c701Accepted, Rows.W3.c701StackLog, Rows.W3.c702Powers, Rows.W3.c702Inputs,
   Rows.W3.c703Carve, Rows.W3.c703Windows, Rows.W3.c704State, Rows.W3.c705Arith, Rows.W3.c706SetDerefJump,
   Rows.W3.c707Keccak, Rows.W3.c709Views,
   Rows.W3.c801Call, Rows.W3.c802Leaves, Rows.W3.c804Owned, Rows.W3.c804Fold, Rows.W3.c805Root, Rows.W3.c805Products,
   Rows.W3.c806Loop, Rows.W3.c806Mle, Rows.W3.c807Share, Rows.W3.c807Slot, Rows.W3.c808Inputs, Rows.W3.c809Rounds,
   Rows.W3.c810Column, Rows.W3.c810Return,
   Rows.W3.c1001Assemble, Rows.W3.c1002Entry, Rows.W3.c1003Ring, Rows.W3.c1004Batch, Rows.W3.c1005Fold, Rows.W3.c1005Six,
   Rows.W3.c1006Deeper, Rows.W3.c1007Grind, Rows.W3.c1008AuthL0, Rows.W3.c1009AuthDeeper, Rows.W3.c1010Induce,
   Rows.W3.c1011Terminal, Rows.W3.c1012Return].map Rows.W3.Row.gid

end

end ProverX64V3Clmul.Runtime.RealRun
