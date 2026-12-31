import ProverX64V3Clmul.Field.Powers
import ProverAsm.Heavy

/-!
# C1.03, the serial powers: the statement of `powers_spec`, written out

Each `def` has the landed statement with its arguments in the text. It is that statement by definition (`…_eq`), so the landed theorem
proves it (`…_holds`).
-/

namespace Deployment.C1.Target

section

open ProverX64V3Clmul ProverX64V3Clmul.Field ProverX64V3Clmul.Field.Powers
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE ProverAsm.Runtime
open LeanVM.Parameters ProverX64V3Clmul.Field.FieldPowers

/-- **C1.03, the serial powers: `field::powers`.** The text was not fixed in advance: it repeats the landed statement.

The row says: "Placed serial field::powers produces the requested F192 power buffer or an allocation stop under MallocSpec and PowersPre. Not the
pooled g_powers job or a live caller."

The statement covers this. -/
def powers_spec : Prop :=
  ∀ [Host] {k : Nat} {rt : Runtime} {S : Nat}, Placed code k → MallocSpec rt S → ∀ (σ : RtState) (x : F192),
    Shim.SpecOrAlloc (Kraken.Labels.label! FieldPowers.entryLabel) (PowersPre rt S σ x)
      (PowersPost rt S σ x)

theorem powers_spec_eq : Deployment.C1.Target.powers_spec = type_of% @ProverX64V3Clmul.Field.Powers.powers_spec := rfl

theorem powers_spec_holds : Deployment.C1.Target.powers_spec := @ProverX64V3Clmul.Field.Powers.powers_spec

end

#guard_axioms powers_spec_eq
#guard_axioms powers_spec_holds

end Deployment.C1.Target
