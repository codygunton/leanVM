module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the starts of the steps
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kU : ∀ b : Bool, ∀ s < 10, Chk (cU s (pd b)) (dU) (eU s (pd b)) := by decide +kernel
theorem kD : ∀ b : Bool, ∀ s < 10, Chk (cD s (pd b)) (dD s) (eD s (pd b)) := by decide +kernel
theorem kL : ∀ b : Bool, ∀ s < 10, Chk (cL s (pd b)) ([]) (eL s (pd b)) := by decide +kernel
set_option maxHeartbeats 1000000 in
theorem kL1 : ∀ b : Bool, ∀ s < 10, Chk (cL1 (.lit (s + 1)) s (pd b)) ([]) (eL1 s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
