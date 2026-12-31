import ProverAsm.Commit.X64.StandardSpec
import ProverAsm.Heavy

/-!
# C4.01's target against `standard_spec`

`Deployment.C4.Target.C401` is the statement of `ProverAsm.Commit.X64.Standard.standard_spec`, under its file's opens,
so that theorem proves it (`c401`). No text was fixed in advance for this row.
-/

namespace Deployment.C4.Target
open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Contract.Commit.Room
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverX64V3Clmul.Field.Inv

/-- C4.01 — `AdditiveNttF64::standard`. The text was not fixed in advance: it repeats the landed statement.
Row: "`AdditiveNttF64::standard` returns the exact additive domain, with initialized live evaluation and layer
tables."
Covered: `StandardSpec`'s return is the table of `standard(dim)` (`NttAt`), its two buffers fresh heap blocks, for each
call that meets `StandardPre`, with the callees' contracts as premises. -/
def C401 [Host] : Prop :=
  ∀ {k : Nat} {rt : Runtime} {S : Nat}, Placed code k → ∀ {Sc : Nat}, 6648 + Sc ≤ S → invStack ≤ Sc →
    MallocSpec rt Sc → MemcpySpec Sc → MemsetSpec Sc →
    Spec (Kraken.label! ProverAsm.Commit.X64.Standard.invLabel) InvPre InvPost → FreeSpec rt S → StandardSpec rt S

/-- **`standard`'s contract**, in the row's target. -/
theorem c401 [Host] : Deployment.C4.Target.C401 := ProverAsm.Commit.X64.Standard.standard_spec

#guard_axioms C401
#guard_axioms c401

end Deployment.C4.Target
