module

public import ProverAsm.Bus.X64.Products.Kit.Coarsen.Cfg
import ProverAsm.Heavy

/-!
# The loops that halve the runs of ones: the code at each place

The check of `CoC.Ok` for each place, by the kernel.
-/

namespace ProverAsm.Bus.X64.Products.Kit

set_option Elab.async false

public section

theorem lastCo_ok : lastCo.Ok := by
  constructor <;> decide +kernel

theorem rowsCo_ok : rowsCo.Ok := by
  constructor <;> decide +kernel

theorem pairsCo_ok : pairsCo.Ok := by
  constructor <;> decide +kernel

end

end ProverAsm.Bus.X64.Products.Kit
