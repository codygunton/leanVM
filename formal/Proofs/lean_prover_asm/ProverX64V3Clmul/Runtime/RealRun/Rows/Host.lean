module

public import ProverX64V3Clmul.Runtime.RealRun.Code

/-!
# The record's host

The layout passes `structuralOkExt`, the image's functions are pinned ones, and their bytes in the record's first stop decode to the pinned code (`codeB`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

@[expose] public section

/-- The record's host: the layout passes `structuralOkExt`, each function of the image is pinned. -/
def hostRow : Row where
  id := "host"
  thm := "Rec.host"
  stops := []
  premises := [
    { name := "structuralOkExt", stops := [], check := fun c ↦ (verdictOf c.host.isSome "the layout fails structuralOkExt", "") },
    { name := "pinned functions", stops := [], check := fun c ↦
      (verdictOf c.rcd.unknownFns.isEmpty (", ".intercalate c.rcd.unknownFns), s!"{c.rcd.fns.length} functions") },
    codePremise]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
