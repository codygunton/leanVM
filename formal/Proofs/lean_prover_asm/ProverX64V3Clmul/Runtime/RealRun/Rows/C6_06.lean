module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.AppendState
public import ProverX64V3Clmul.Trace.Append.Body.Code
public import ProverX64V3Clmul.Trace.Append.Body.Pre
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03

/-!
# C6.06 to C6.08: `RowSet::append`'s dispatches, from one table's cut to the next

Each row has stops of one call of `RowSet::append`: the entry, where `AppendCallSite` is read (`Rows/AppendKit.lean` says how each value of `C` is read), the cut, the first arrival after it, on the same
thread, at the directive that the row's state names, and the earlier points whose memory the state speaks of:

- C6.06 `AppendXorMul`: `AtCopied` at `b11Offset + 195`, the `XOR` table's job's inputs in place; with the start and the end of the `XOR` table's tasks' loop (`dS`; `σT`, `dT`).
- C6.07 `AppendSetDeref`: `SetStartAt` at `b260Offset + Tbl.iOut .set`, part `0` of the `SET` table's loop; `d`, `σ`, `l` at `b260Offset`, from where on the other threads stand still.
- C6.08 `AppendJumpKeccak`: `NextAt .deref .jump` at `b521Offset`, the `JUMP` table's entry.

`Rows/AppendState.lean` has the states, clause by clause, and says how each ghost is read. The stacks `Sw`, `Sd` and the runtime's budget are free (chosen by the row). The contracts of the library and `PltJmp`
are over all states.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend (b0Offset b11Offset b260Offset b521Offset)

@[expose] public section

/-- The id of `RowSet::append`'s entry (the record's: its symbol) and of the cut at the directive `d` after it (`sym@d=<sym`, so that two rows' cuts are two stops). -/
def appendEntry : String := symOf ProverX64V3Clmul.Execute.RowSetAppend.code

def appendCut (d : Nat) : String := s!"{appendEntry}@{d}=<{appendEntry}"

/-- The stops: the entry and the cuts at the directives `ds` of `RowSet::append`. -/
def appendStops (ds : List Nat) : List StopReq :=
  { id := appendEntry, sym := some appendEntry } :: ds.map fun d ↦ { id := appendCut d, sym := some appendEntry, directive := some d, after := some appendEntry, sameThread := true }

/-- The `XOR` table's tasks' loop: part `0`, and the end. -/
def xorStart : Nat := b0Offset + ProverX64V3Clmul.Trace.Append.Tbl.iOut .xor
def xorEnd : Nat := b0Offset + ProverX64V3Clmul.Trace.Append.Tbl.iEnd .xor

/-- The contracts that C6.06 to C6.08 share. -/
def appendContracts : List Premise :=
  [ .notChecked "ClaimDrains" "a contract over all states",
    .notChecked "FreeSpec" "a contract over all states",
    .notChecked "GrowOneSpecFor" "a contract over all states",
    .notChecked "MallocSpec" "a contract over all states",
    .notChecked "ReserveSpecFor" "a contract over all states",
    .notChecked "le" "free: Sd, a stack of the model, chosen by the row",
    .notChecked "le#2" "free: rt.budget and Sd, chosen by the row" ]

def rowC6_06 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  { id := "C6.06", thm := "Deployment.C6.Target.AppendXorMul", work := ["C6.06"], stops := appendStops [xorStart, xorEnd, b11Offset + 195]
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ [ Append.atCopiedP appendEntry (appendCut xorStart) (appendCut xorEnd) (appendCut (b11Offset + 195)),
        .notChecked "TlsGetAddrSpec" "a contract over all states", .notChecked "PltJmp" "a contract of the linker's jump over all states" ] }

def rowC6_07 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  let d := b260Offset + ProverX64V3Clmul.Trace.Append.Tbl.iOut .set
  let part0 := s!"{appendEntry}@{d}=<{appendCut b260Offset}"
  { id := "C6.07", thm := "Deployment.C6.Target.AppendSetDeref", work := ["C6.07"],
    stops := appendStops [b260Offset] ++ [{ id := part0, sym := some appendEntry, directive := some d, after := some (appendCut b260Offset), sameThread := true, alone := true }]
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure03.code,
        placedPremise "Placed#3" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ Append.setStartPs appendEntry (appendCut b260Offset) part0 }

def rowC6_08 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  { id := "C6.08", thm := "Deployment.C6.Target.AppendJumpKeccak", work := ["C6.08"], stops := appendStops [b521Offset]
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        placedPremise "Placed#3" ProverX64V3Clmul.Execute.TraceRowsClosure02.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ Append.nextPs appendEntry (appendCut b521Offset) }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
