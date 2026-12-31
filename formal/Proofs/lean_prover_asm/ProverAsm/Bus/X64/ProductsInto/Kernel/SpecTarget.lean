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
Row: "The supplied four- and sixteen-leaf partial products and later `products_into`/`next_level` paths agree with
`treeLayers`."
Not covered: the statement is the contract of `vertical::products_into`'s closure alone; it says nothing of the four- and
sixteen-leaf partial products, `next_level`, or `treeLayers`. -/
def C803 [Host] : Prop :=
  ∀ {k : Nat}, Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code k → ∀ {Sk : Nat}, 392 ≤ Sk →
    ProverAsm.Bus.X64.ProductsInto.VerticalProductsSpec Sk

/-- **`vertical::products_into`'s closure meets its contract**, in the row's target. -/
theorem c803 [Host] : Deployment.C8.Target.C803 := ProverAsm.Bus.X64.ProductsInto.Kernel.vertical_products_spec

#guard_axioms C803
#guard_axioms c803

end Deployment.C8.Target
