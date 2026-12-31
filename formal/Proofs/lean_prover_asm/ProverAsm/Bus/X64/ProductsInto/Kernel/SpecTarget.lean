import ProverAsm.Bus.X64.ProductsInto.Kernel.Spec
import ProverAsm.Heavy

/-!
# C8.03's target against `vertical_products_spec`

`Deployment.C8.Target.C803` is the statement of `ProverAsm.Bus.X64.ProductsInto.Kernel.vertical_products_spec`, under
its file's opens, so that theorem proves it (`c803`). No text was fixed in advance for this row.
-/

namespace Deployment.C8.Target
open ProverAsm.Field.Lanes
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime

/-- C8.03 — `vertical::products_into`'s closure. The text was not fixed in advance: it repeats the landed statement.
Scope: "Scoped vertical-products kernel under its placed code and stack bounds. Does not supply the complete bus entry or
table return."
Covered: the statement is the contract of `vertical::products_into`'s closure (`VerticalProductsSpec`) from its placed
code, with at least its frame's 392 bytes of stack. -/
def C803 [Host] : Prop :=
  ∀ {k : Nat}, Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code k → ∀ {Sk : Nat}, 392 ≤ Sk →
    ProverAsm.Bus.X64.ProductsInto.VerticalProductsSpec Sk

/-- **`vertical::products_into`'s closure meets its contract**, in the row's target. -/
theorem c803 [Host] : Deployment.C8.Target.C803 := ProverAsm.Bus.X64.ProductsInto.Kernel.vertical_products_spec

#guard_axioms C803
#guard_axioms c803

end Deployment.C8.Target
