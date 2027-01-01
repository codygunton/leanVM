module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C6_06
public import ProverX64V3Clmul.Trace.Append.Body.Code
public import ProverX64V3Clmul.Trace.Append.Body.Pre

/-!
# C6.05: `Rows::append` from its entry to the `XOR` table's first part

`Deployment.C6.Target.AppendResizeTasks`. Two stops of one call: the entry of `RowSet::append`, where `AppendCallPre` is read
(`Rows/AppendKit.lean` says how each value of `C` is read), and the cut, the first arrival after it, on the same thread, at part `0` of
the `XOR` table's loop (`b0Offset + Tbl.iOut .xor`), where `AtStart` is.

- `k : ℕ`: where `RowSet::append` is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: `libStackW2 - 224` (`RtPre rt (S + 224)` is the row's `RtPre` at `libStackW2`); `Sw`, `Sd`: stacks of the model, chosen by the row
- `C : CallG`: read from the memory at the entry (`AppendKit.lean`)
- `m : MachineData`: the state at the entry; `st : MachineState`: the state at the cut

The claim is an `Eventually` to `AtCopied` or `AppendStops` from the cut: it is the conclusion, not a premise.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC6_05 : Row :=
  let code := ProverX64V3Clmul.Execute.RowSetAppend.code
  let sym := symOf code
  { id := "C6.05", thm := "Deployment.C6.Target.AppendResizeTasks", work := ["C6.05"]
    stops := appendStops [xorStart]
    premises := [
      placedPremise "Placed" code,
      { codeAt sym appendEntry with name := "+ the code of RowSet::append in memory" },
      .notChecked "GrowOneStopFor" "a contract over all states",
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "ReserveStopFor" "a contract over all states"] ++
      Append.appCallPre appendEntry ++ Append.atStartP appendEntry (appendCut xorStart) :: Append.atStart appendEntry (appendCut xorStart) }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
