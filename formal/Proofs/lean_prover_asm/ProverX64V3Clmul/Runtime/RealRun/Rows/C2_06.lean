module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Keccak.WitnessXor
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.06: 

`Deployment.C2.Target.linear_spec`. The entry of `positions::linear`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_06 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Keccak.WitnessXor.code)
  let s_f := c_f
  { id := "C2.06", thm := "Deployment.C2.Target.linear_spec", work := ["C2.06"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Keccak.WitnessXor.code),
      dfK s_f "pre.LinearPre.df",
      atStop s_f "pre.LinearPre.StackOk" (fun s ↦ stackB s (linearStack)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.LinearPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (linearStack) linearTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LinearPre.BufAt" (fun s ↦ bufAtB s (linearStack) ((s.reg .rdi)) (positionsBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LinearPre.BufAt#2" (fun s ↦ bufAtB s (linearStack) ((s.reg .rsi)) (positionsBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LinearPre.Apart" (fun s ↦ apartB ((s.reg .rsi)) (positionsBytes) ((s.reg .rdi)) (positionsBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.LinearPre.ApartTables" (fun h s ↦ letI : Host := h; apartTablesB ((s.reg .rsi)) (positionsBytes) linearTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Keccak.WitnessXor.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
