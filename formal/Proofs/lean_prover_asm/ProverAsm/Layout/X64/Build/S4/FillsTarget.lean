import ProverAsm.Layout.X64.Build.S4.Fills
import ProverAsm.Heavy

/-!
# P.09: the statement of `fills_run_of`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.P09.Target

section

open ProverAsm ProverAsm.Layout ProverAsm.Layout.X64 ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4
open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 ProverAsm.Layout.TableFill ProverAsm.Layout.X64.Tables
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

/-- **P.09: the tables' fills, 2009 to 2126.** The text was not fixed in advance: it repeats the landed statement.

The row says: "FillsRun for the chosen stop set under placement, drain, library and stack assumptions."

The statement covers this: `Stp` is any set of stops with `StopOk`, which `FillsRun` asks. -/
def fills_run_of : Prop :=
  ∀ [Host] {cd : Nat}, Placed code cd → FillsCode → ∀ (Stp : MachineState → Prop) {rt : Runtime} {S Sr Sc Sd Sf T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}, Sr + 72464 ≤ Sf → Sc + 520 ≤ S → 72464 + Sd + drainFrame ≤ Sf → Sf + 8 ≤ S →
    FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd → FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd →
    FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd → FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd →
    rt.budget + 8 + 51600 ≤ Sd → ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd → 56 + 51600 ≤ Sd → FreeSpec rt Sr → CallocSpec rt Sc →
    MemcpySpec rt Sr → TlsGetAddrSpec rt Sr tb → PltJmp "__tls_get_addr" → MemSpecs rt rt.budget → DrainSpecMachine rt Sd cell sc.off →
    FillsRun Stp rt S cd T pool wp cell tb sc

theorem fills_run_of_eq : Deployment.P09.Target.fills_run_of = type_of% @ProverAsm.Layout.X64.Build.S4.fills_run_of := rfl

theorem fills_run_of_holds : Deployment.P09.Target.fills_run_of := @ProverAsm.Layout.X64.Build.S4.fills_run_of

end

#guard_axioms fills_run_of_eq
#guard_axioms fills_run_of_holds

end Deployment.P09.Target
