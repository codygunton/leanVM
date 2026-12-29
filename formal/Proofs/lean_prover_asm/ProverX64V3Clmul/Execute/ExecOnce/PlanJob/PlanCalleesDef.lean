module

public import ProverAsm.Runtime.AllocCalleeDef
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Model.End.ProgramLaws
public import ProverAsm.Model.End.Repr
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne

/-!
# Part of `PlanCallees` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees`:
`HeapSeen`, `BlocksIn`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime's GOT slots that a claim may read**, as a function finds them at its entry: each holds its function, off the
function's stack. (`__tls_get_addr`'s is no byte of a claim's: `HeapGot`.) -/
def HeapSeen (m : MachineData) (S : Nat) : Prop :=
  ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
    NoWrap (gotAddr l) 8 ∧ ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m S q

/-- **The blocks `cs` at a return**: data memory that does not wrap around, each ending below `2 ^ 64`. That they are off the caller's
bytes is `Framed.off`. -/
def BlocksIn (d : DataMem) (cs : List Region) : Prop :=
  ∀ b ∈ cs, b.1 ≠ 0 ∧ 0 < b.2 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
