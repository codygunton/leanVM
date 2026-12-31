module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C5Kit

/-!
# C5.07: `ood_sample`'s packet at 3748

`ProverFV.Draft.C5.OodPacketAt3748`. `m0` is the state at `commit_keeping`'s start (directive 3267 of `prove_execution`), `m` the state at 3677, after `add_root`
(the first arrival there after 3267, on the same thread). The variables are those of `C1.07` and `C5.06`: `S = 40000`, `Sr = 4096`.

`AtOodHeld` is one premise in the text, a conjunction that is mostly ghost: its `OodPre` part is checked by the `+ AtOodHeld.OodPre.` premises at `m`, the slots of `log_n` and the rate
and the hole (`HoleKept`) by `+ AtOodHeld: …`; `After` (what the way left from `m0`) and `DataAt` (the data blocks the way made, with a runtime state that the walk chooses) are not
decided by a run, so the premise is `not checked`.
**`CommitPre.Regions` fails on every linked program** (see `C5.06`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC5_07 : Row :=
  let a := proveAt 3267; let c := proveAt 3677 (some a.id)
  let two := fun (name : String) (f : Stop → Stop → Bool) (t : Stop → Stop → String) ↦
    ({ name, stops := [a.id, c.id], check := fun r ↦ r.at a.id fun s ↦ r.at c.id fun u ↦ (verdictOf (f s u) (t s u), "") } : Premise)
  { id := "C5.07", thm := "ProverFV.Draft.C5.OodPacketAt3748", work := ["C5.07"], stops := [a, c]
    premises :=
      [ placedAt "Placed" c.id ProverX64V3Clmul.Prove.CpuProveExecution.code,
        atStop c.id "le" (fun _ ↦ decide (4096 + 8 ≤ oodStack)) (fun _ ↦ "") "Sr = 4096, S = 40000",
        atStop c.id "le#2" (fun _ ↦ decide (ProverAsm.Statement.TranscriptTier.duplexStack + 8 ≤ oodStack)) (fun _ ↦ "") "S = 40000",
        .notChecked "CallSpec" "a contract over all states",
        .notChecked "MleEvalParSpec" "a contract over all states",
        .notChecked "DuplexSpec" "a contract over all states",
        .notChecked "ReserveSpec" "a contract over all states" ] ++
      commitPrePremises "CommitPre." a.id oodStack ++ [commitRegionsRo a.id] ++ oodEntryPremises "OodEntry." a.id oodStack ++
      [ .notChecked "AtOodHeld" "After and DataAt are over a runtime state and lines that the walk chooses (ghosts), and the data blocks it made: not decided by a run; OodPre, the slots and the hole are the + checks" ] ++
      oodPrePremises "+ AtOodHeld.OodPre." c.id oodStack ++
      [ two "+ AtOodHeld: the slots of log_n and the rate" (fun s u ↦ decide (u.frameWord 120 = s.frameWord 1992 ∧ u.frameWord 136 = s.frameWord 136)) fun s u ↦
          s!"{u.frameWord 120} and {s.frameWord 1992}, {u.frameWord 136} and {s.frameWord 136}",
        two "+ AtOodHeld: HoleKept, the hole is unmapped in both" (fun s u ↦ holeB s && holeB u) fun _ _ ↦ "" ] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
