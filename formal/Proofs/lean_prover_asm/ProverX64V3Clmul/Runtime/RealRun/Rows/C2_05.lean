module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.05: 

`Deployment.C2.Target.firstNonce_correct`. The entry of `first_nonce`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_05 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Keccak.LanesFirstNonce.code)
  let s_f := c_f
  { id := "C2.05", thm := "Deployment.C2.Target.firstNonce_correct", work := ["C2.05"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Keccak.LanesFirstNonce.code),
      dfK s_f "pre.FirstNoncePre.df",
      atStop s_f "pre.FirstNoncePre.StackOk" (fun s ↦ stackB s (firstNonceStack)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.FirstNoncePre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (firstNonceStack) firstNonceTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.FirstNoncePre.BufAt" (fun s ↦ bufAtB s (firstNonceStack) ((s.reg .rdi)) (200)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.FirstNoncePre.lt" (fun s ↦ decide ((s.reg .rsi).toNat < 25)) fun s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Keccak.LanesFirstNonce.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
