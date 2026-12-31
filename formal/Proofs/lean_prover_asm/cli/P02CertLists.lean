import ProverAsm.Contract.Prove.ImageListsAll
import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Runtime.X64.LinkedChecks
import ProverAsm.P02CertSrc.RawLists
import ProverAsm.P02CertSrc.TargetImage

/-!
# The lists of the statement, as text

`gen.py` runs this file (`lake env lean --run`) and reads what it prints: for each image, each of its lists with one entry in a line,
`@P.tab NAME LENGTH` and so on (`P`: `proveImageAll`, `E`: `execOnly`), and `@P.other`, the regions of `otherRg proveImageAll`.
The generator needs these names and numbers to lay the file out; the kernel tests each of them against the file, so the print has no trust.
-/

open ProverAsm.Runtime.X64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

def j (l : List String) : String := " ".intercalate l
def lens (l : List (String × List UInt8)) : List String := l.map fun t ↦ s!"{t.1} {t.2.length}"
def imgLines (I : Image) : List (String × List String) := [
  ("tab", lens I.tables), ("par", I.parts.map fun t ↦ s!"{t.1} {t.2.1} {t.2.2.length}"), ("slo", I.slots.map fun t ↦ s!"{t.1} {t.2.1} {t.2.2}"),
  ("jum", I.jumps.map fun t ↦ j (t.1 :: t.2)), ("rea", I.reads.map fun t ↦ s!"{t.1} {t.2}"), ("ali", I.aligns.map fun t ↦ s!"{t.1} {t.2}"),
  ("got", I.got), ("weak", I.weak), ("tls", I.tls), ("sta", I.statics.map fun t ↦ s!"{t.1} {t.2}"), ("onc", I.onces.map fun t ↦ s!"{t.1} {t.2}"),
  ("loc", I.locals.map fun t ↦ s!"{t.1} {t.2}")] ++
  I.groups.zipIdx.flatMap fun (g, k) ↦ [(s!"gt{k}", lens g.1), (s!"gw{k}", g.2.map fun t ↦ s!"{t.1} {t.2}")]
def rgLines (l : List Rg) : List String := l.map fun r ↦ s!"{r.1} {r.2.1} {r.2.2}"
def pr (p : String) (l : List (String × List String)) : IO Unit :=
  for (k, es) in l do
    for e in es do IO.println s!"@{p}.{k} {e}"

def main : IO Unit := do
  pr "P" (imgLines proveImageAll)
  pr "E" (imgLines execOnly)
  pr "T" (imgLines ProverAsm.P02CertSrc.targetImage)
  for (l, k) in ProverAsm.P02CertSrc.rawLists.zipIdx do
    for t in l do IO.println s!"@R.{k} {t.1} {t.2.length}"
  pr "P" [("other", rgLines (otherRg proveImageAll))]
