module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.AppendKit
public import ProverX64V3Clmul.Trace.Append.Body.Code
public import ProverX64V3Clmul.Trace.Append.Body.Pre
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03

/-!
# C6.06 to C6.08: `RowSet::append`'s dispatches, from one table's cut to the next

Each row has two stops of one call of `RowSet::append`: the entry, where `AppendCallSite` is read (`Rows/AppendKit.lean` says how each value of `C` is read), and the cut, the first arrival after it, on
the same thread, at the directive that the row's state names:

- C6.06 `AppendXorMul`: `AtCopied` at `b11Offset + 195`, the `XOR` table's job's inputs in place.
- C6.07 `AppendSetDeref`: `SetStartAt` at `b260Offset + Tbl.iOut .set`, part `0` of the `SET` table's loop.
- C6.08 `AppendJumpKeccak`: `NextAt .deref .jump` at `b521Offset`, the `JUMP` table's entry.

The states are predicates on ghosts (the runtime's states that the walk chooses, the kept bytes, the blocks): what a run decides of them, the registers, the frame words, the tasks and `IN_TASK`,
is a `+` premise; the rest is `not checked` and says why. The stacks `Sw`, `Sd` and the runtime's budget are free (chosen by the row). The contracts of the library and `PltJmp` are over all states.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend (b11Offset b260Offset b521Offset)

@[expose] public section

/-- The id of `RowSet::append`'s entry (the record's: its symbol) and of the cut at the directive `d` after it (`sym@d=<sym`, so that two rows' cuts are two stops). -/
def appendEntry : String := symOf ProverX64V3Clmul.Execute.RowSetAppend.code

def appendCut (d : Nat) : String := s!"{appendEntry}@{d}=<{appendEntry}"

/-- The two stops: the entry and the cut at the directive `d` of `RowSet::append`. -/
def appendStops (d : Nat) : List StopReq :=
  [{ id := appendEntry, sym := some appendEntry }, { id := appendCut d, sym := some appendEntry, directive := some d, after := some appendEntry, sameThread := true }]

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
  { id := "C6.06", thm := "Deployment.Executor.AppendXorMul", work := ["C6.06"], stops := appendStops (b11Offset + 195)
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ Append.copiedPremises appendEntry (appendCut (b11Offset + 195)) ++
      [ .notChecked "TlsGetAddrSpec" "a contract over all states", .notChecked "PltJmp" "a contract of the linker's jump over all states" ] }

def rowC6_07 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  { id := "C6.07", thm := "Deployment.Executor.AppendSetDeref", work := ["C6.07"],
    stops := appendStops (b260Offset + ProverX64V3Clmul.Trace.Append.Tbl.iOut .set)
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure03.code,
        placedPremise "Placed#3" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ Append.setStartPremises appendEntry (appendCut (b260Offset + ProverX64V3Clmul.Trace.Append.Tbl.iOut .set)) ++
      [ Append.poolFreePremise appendEntry (appendCut (b260Offset + ProverX64V3Clmul.Trace.Append.Tbl.iOut .set)) "forall" ] }

def rowC6_08 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  { id := "C6.08", thm := "Deployment.Executor.AppendJumpKeccak", work := ["C6.08"], stops := appendStops b521Offset
    premises :=
      [ placedPremise "Placed" code,
        placedPremise "Placed#2" ProverX64V3Clmul.Execute.TraceRowsClosure0.code,
        placedPremise "Placed#3" ProverX64V3Clmul.Execute.TraceRowsClosure02.code,
        { codeAt (symOf code) appendEntry with name := "+ the code of RowSet::append in memory" } ] ++
      appendContracts ++ Append.appCallSite appendEntry ++ Append.nextPremises appendEntry (appendCut b521Offset) }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
