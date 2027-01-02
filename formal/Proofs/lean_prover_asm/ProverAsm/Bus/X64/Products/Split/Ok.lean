module

public import ProverAsm.Bus.X64.Products.Split.Cfg
import ProverAsm.Heavy

/-!
# `SplitEq::new` in `prove_products_with`: the code at each place

The check of `SpC.Ok` for both places, by the kernel.
-/

namespace ProverAsm.Bus.X64.Products.Split

set_option Elab.async false

public section

theorem firstC_ok : firstC.Ok := by
  constructor <;> decide +kernel

theorem roundC_ok : roundC.Ok := by
  constructor <;> decide +kernel

end

end ProverAsm.Bus.X64.Products.Split
