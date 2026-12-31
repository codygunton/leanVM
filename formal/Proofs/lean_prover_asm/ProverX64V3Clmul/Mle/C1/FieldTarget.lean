import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# C1.01 and C1.03: the statements of `clmul_spec` and `inv_spec`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverAsm ProverAsm.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Clmul
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Commit.X64 ProverAsm.Runtime
open ProverX64V3Clmul.Verifier.FieldClmul

/-- **C1.01: `verifier::field::clmul`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "The placed carry-less multiplication helper, with 48 bytes of stack. This does not close all inlined field sites."

The statement covers this. The contract C1.01 asks more, which is not here: the vector products, the reductions, the delayed reduction, and the
products that are inlined in other functions. -/
def clmul_spec : Prop :=
  ∀ [Host] {k S : Nat}, Placed code k → 48 ≤ S →
    ClmulSpec S

theorem clmul_spec_eq : Deployment.C1.Target.clmul_spec = type_of% @ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec := rfl

theorem clmul_spec_holds : Deployment.C1.Target.clmul_spec := @ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec

end

section

open ProverX64V3Clmul ProverX64V3Clmul.Field ProverX64V3Clmul.Field.Inv
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.F64Inv ProverX64V3Clmul.Field.Frobenius
open ProverAsm.Runtime (addrOf)

/-- **C1.03: `F64::inv`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "F64 inverse under placed inverse and Frobenius code and InvPre. Powers and their callers are separate."

The statement covers this: RAX is `inv64` of the argument, which `kOf_inv64` shows to be the field's inverse, zero for zero. The contract C1.03 asks
more, which is not here: the inlined F192 inverse, `powers` and `g_powers`. -/
def inv_spec : Prop :=
  ∀ [Host] {k kf : Nat}, Placed code k → Placed Gf264Frobenius.code kf →
    Spec (Kraken.Labels.label! entryLabel) InvPre InvPost

theorem inv_spec_eq : Deployment.C1.Target.inv_spec = type_of% @ProverX64V3Clmul.Field.Inv.inv_spec := rfl

theorem inv_spec_holds : Deployment.C1.Target.inv_spec := @ProverX64V3Clmul.Field.Inv.inv_spec

end

#guard_axioms clmul_spec_eq
#guard_axioms clmul_spec_holds
#guard_axioms inv_spec_eq
#guard_axioms inv_spec_holds

end Deployment.C1.Target
