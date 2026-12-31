module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_07
public import ProverAsm.Commit.X64.Keep.CommitCode

/-!
# The checks that the C5 rows share

`commitSizesPremises` (`CommitSizes msg m0`), `commitEndStates` (`C1.07`'s states, with `CommitPost` named `CommitEnd`), `commitRegionsRo` (`CommitPre.Regions` for tables that share an address), `codePlaced`
(`CodePlaced commitCode`) and `keepTlsPremises` (`KeepTls S σ T pool wp cell sc msg m`, but the two conjuncts on `StartByte`).
**`CommitPre.Regions` fails on every linked program**: it asks the read-only tables pairwise apart and the linker gives equal tables one address.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- `CommitSizes msg m0` at the stop `e`: `msg` is the `frameWord 1840` words at 1832(%rsp). -/
def commitSizesPremises (e : String) : List Premise :=
  let fw := fun (s : Stop) (o : Nat) ↦ s.frameWord o
  [ atStop e "CommitSizes.len" (fun _ ↦ true) (fun s ↦ s!"{fw s 1840}") "msg: the words at 1832(%rsp), as many as 1840(%rsp) says, so by construction",
    atStop e "CommitSizes.words" (fun s ↦ decide (fw s 1840 = fw s 2000 * 2 ^ (fw s 1992 - 6))) (fun s ↦ s!"{fw s 1840}, {fw s 2000}, {fw s 1992}"),
    atStop e "CommitSizes.logGe" (fun s ↦ decide (16 ≤ fw s 1992)) (fun s ↦ s!"{fw s 1992}"),
    atStop e "CommitSizes.logLe" (fun s ↦ decide (fw s 1992 ≤ 30)) (fun s ↦ s!"{fw s 1992}"),
    atStop e "CommitSizes.lanesGe" (fun s ↦ decide (1 ≤ fw s 2000)) (fun s ↦ s!"{fw s 2000}"),
    atStop e "CommitSizes.lanesLe" (fun s ↦ decide (fw s 2000 ≤ 64)) (fun s ↦ s!"{fw s 2000}") ]

/-- `commitStates`, with `CommitPost` named `CommitEnd` as the text has it. -/
def commitEndStates (e x : String) : List Premise :=
  (commitStates e x).map fun p ↦ if p.name = "CommitPost" then { p with name := "CommitEnd" } else p

/-- `CommitPre.Regions` for the tables, which may share bytes (`CommitPreRo`'s clause). -/
def commitRegionsRo (e : String) : Premise :=
  regionsRoPremise "+ CommitPre.Regions, the tables may share bytes" e oodStack (fun h s ↦ letI : Host := h; commitMsg s :: commitResults s ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) fun h _ ↦ letI : Host := h; tableRegions commitTables

/-- A premise that holds where each of `ps` does: `fails` if one fails, `not checked` if one is. -/
def allOf (name : String) (ps : List Premise) : Premise :=
  { name, stops := (ps.flatMap (·.stops)).eraseDups, check := fun c ↦
      let rs := ps.map fun p ↦ (p.name, p.check c)
      match rs.find? fun r ↦ match r.2.1 with | .fails _ => true | _ => false with
      | some r => (r.2.1, s!"{r.1}")
      | none =>
        match rs.find? fun r ↦ match r.2.1 with | .holds => false | _ => true with
        | some r => (.notChecked s!"{r.1}: not decided", "")
        | none => (.holds, "") }

/-- `CodePlaced commitCode`: each function of the list is placed on the record's host. -/
def codePlaced : Premise :=
  { name := "CodePlaced", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (ProverAsm.Commit.X64.Keep.commitCode.all placedB) "a function of commitCode is not placed",
        s!"{ProverAsm.Commit.X64.Keep.commitCode.length} functions") }

/-- `KeepTls` at the stop `e`: all but `StartByte`'s two conjuncts. -/
def keepTlsPremises (e : String) : List Premise :=
  [ atStop e "KeepTls.msgNe" (fun s ↦ decide ((commitMsg s).1 ≠ 0#64)) frameText,
    atHost e "KeepTls.zero" (fun h s ↦ wordAtB s (inTaskByte h s).1 1 0) fun _ s ↦ s!"rsp {s.reg .rsp}",
    .notChecked "KeepTls.it" "check not written: StartByte (the byte is in the start's memory or the dispatch's)",
    atHost e "KeepTls.itThread" (fun h s ↦ letI : Host := h; decide (s.threadCount < 2) || regionsApartB [inTaskByte h s] threadRoRanges) fun _ s ↦ s!"T = {s.threadCount}",
    atHost e "KeepTls.itMsg" (fun h s ↦ apartB (inTaskByte h s).1 1 (commitMsg s).1 (commitMsg s).2) fun _ s ↦ s!"rsp {s.reg .rsp}",
    onIndex "KeepTls.index" e inTaskTlsIndexLabel fun h s ↦ letI : Host := h; tlsIndexAtB s (addrOf inTaskTlsIndexLabel),
    .notChecked "KeepTls.indexByte" "check not written: StartByte" ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
