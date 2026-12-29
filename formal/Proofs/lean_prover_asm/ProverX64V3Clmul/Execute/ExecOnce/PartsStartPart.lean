module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps1
public import ProverX64V3Clmul.Execute.ExecOnce.Inv2
public import ProverAsm.Model.Execute.PlanRel
public import ProverAsm.Heavy

/-!
# Part of `PartsStart` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PartsStart`:
`eoLists`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-- `Plan::new`'s lists: the hints of each program counter that has some, with their first id's index. -/
def eoLists (nc : Nat) (hs : List (Nat × List RHint)) : List (List RHint × Nat) := (hmFold nc hs hs.length).2.1

end

end ProverX64V3Clmul.Execute.ExecOnce
