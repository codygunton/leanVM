module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecute
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute

/-!
# The stops of a call of `leanvm_prover_execute`

The three standard traces call `leanvm_prover_prove`. `execute-plain` and `execute-keccak` call the entry for the execution alone, on the same two inputs, so a premise on that path has a record: the entry, `cpu::execute::execute`, `execute_with`,
`execute_once`, and the return of the entry's call. The row has no theorem; it is there for its stops.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def executeStops : List StopReq :=
  let at0 := fun (name : String) (F : List Directive) ↦ ({ id := s!"{name}@0", sym := some (symOf F), directive := some 0 } : StopReq)
  let e := at0 "leanvm_prover_execute" ProverX64V3Clmul.Prove.LeanvmProverExecute.code
  [e, at0 "cpu_execute" ProverX64V3Clmul.Execute.ExecuteExecute.code, at0 "execute_with" ProverX64V3Clmul.Execute.ExecuteExecuteWith.code, at0 "execute_once" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code,
    { id := "ret<leanvm_prover_execute@0", after := some e.id, ret := true }]

def rowExecuteStops : Row :=
  { id := "test:execute", thm := "none", stops := executeStops, premises := executeStops.map fun q ↦ atStop q.id s!"+ {q.id}: DF is clear" dfB fun _ ↦ "DF is set" }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
