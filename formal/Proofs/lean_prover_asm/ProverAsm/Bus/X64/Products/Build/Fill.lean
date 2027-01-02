module

public import ProverAsm.Bus.X64.Products.Build.Wants
import ProverAsm.Bus.X64.Products.Build.Fill.A
import ProverAsm.Bus.X64.Products.Build.Fill.B
import ProverAsm.Bus.X64.Products.Build.Fill.C
import ProverAsm.Bus.X64.Products.Build.Fill.D

/-!
# A tree's levels: the walks that fill the `Vec`

For each depth up to 56, in four modules for their memory.
-/

namespace ProverAsm.Bus.X64.Products.Build

open ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

public theorem fill_ok {D : Nat} (h0 : 0 < D) (h : D < 57) : walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by
  by_cases h1 : D < 32
  · exact fill_okA D h1 h0
  by_cases h2 : D < 42
  · exact fill_okB D h2 (by omega)
  by_cases h3 : D < 50
  · exact fill_okC D h3 (by omega)
  · exact fill_okD D h (by omega)

end ProverAsm.Bus.X64.Products.Build
