module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul

/-!
# C1.01

`Deployment.C1.Target.clmul_spec`: `verifier::field::clmul`, placed anywhere with `48 ≤ S`, meets `ClmulSpec S`. The row checks the precondition `ClmulPre S` of the conclusion at the first arrival at the
function's entry, with the ghost `S = 48`.

The variables:

- `k : ℕ`: where the function is placed (the host's); the row prints it.
- `S : ℕ`: chosen, 48 (the least that the premise `48 ≤ S` allows).

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Bus.X64.LayoutTables ProverAsm.Statement ProverAsm.Statement.Bus

@[expose] public section

/-- The symbol of `verifier::field::clmul`. -/
def clmulSym : String := "_RNvNtCs2L9M1WNSt1a_8verifier5field5clmul"

section
variable [Host]

/-- The two parts of `ClmulPre 48` at the stop. -/
theorem clmulPre_of {s : Stop} (h1 : stackB s 48 = true) (h2 : tablesAtB s 48 clmulRodata = true) :
    ClmulPre 48 s.data := ⟨stack_of h1, tablesAt_of h2⟩

end

def rowC1_01 : Row where
  id := "C1.01"
  thm := "Deployment.C1.Target.clmul_spec"
  work := ["C1.01"]
  stops := [{ id := clmulSym, sym := some clmulSym }]
  premises := [
    placedPremise "Placed" ProverX64V3Clmul.Verifier.FieldClmul.code,
    codeAt clmulSym clmulSym,
    { name := "le", stops := [], check := fun _ ↦ (.holds, "S = 48") },
    atHost clmulSym "pre.ClmulPre.StackOk" (fun _ s ↦ stackB s 48) (fun _ s ↦ s!"rsp {s.reg .rsp}") "S = 48",
    atHost clmulSym "pre.ClmulPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s 48 clmulRodata)
      (fun _ s ↦ s!"rsp {s.reg .rsp}") "S = 48"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
