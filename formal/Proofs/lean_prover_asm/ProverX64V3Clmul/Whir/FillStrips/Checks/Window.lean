module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, to the windows and a window's nonzeros
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kE : ∀ b : Bool, Chk (cE (pd b)) ([]) (eE (pd b)) := by decide +kernel
theorem kP : ∀ b : Bool, Chk (cP (pd b)) ([]) (eP (pd b)) := by decide +kernel
theorem kA : ∀ b : Bool, Chk (cA (pd b)) ([]) (eA (pd b)) := by decide +kernel
theorem kA7 : ∀ b : Bool, Chk (cA7 (pd b)) ([]) (eA7 (pd b)) := by decide +kernel
theorem kA9 : ∀ b : Bool, Chk (cA9 (pd b)) ([]) (eA9 (pd b)) := by decide +kernel
theorem kH : ∀ b : Bool, Chk (cH (pd b)) ([]) (eH (pd b)) := by decide +kernel
theorem kS : ∀ b : Bool, Chk (cS (pd b)) ([]) (eS (pd b)) := by decide +kernel
theorem kX0 : ∀ b : Bool, Chk (cX0 (pd b)) ([]) (eX0 (pd b)) := by decide +kernel
theorem kS1 : ∀ b : Bool, Chk (cS1 (pd b)) (dS1) (eS1 (pd b)) := by decide +kernel
theorem kB0 : ∀ b : Bool, Chk (cB0 (pd b)) ([]) (eB0 (pd b)) := by decide +kernel
theorem kB1 : ∀ b : Bool, Chk (cB1 (pd b)) ([]) (eB1 (pd b)) := by decide +kernel
theorem kB3 : ∀ b : Bool, Chk (cB3 (pd b)) ([]) (eB3 (pd b)) := by decide +kernel
theorem kB2 : ∀ b : Bool, Chk (cB2 (pd b)) ([]) (eB2 (pd b)) := by decide +kernel
theorem kB4 : ∀ b : Bool, Chk (cB4 (pd b)) ([]) (eB4 (pd b)) := by decide +kernel
theorem kC : ∀ b : Bool, Chk (cC (pd b)) ([]) (eC (pd b)) := by decide +kernel
theorem kF : ∀ b : Bool, Chk (cF (pd b)) ([]) (eF (pd b)) := by decide +kernel
theorem kF0 : ∀ b : Bool, Chk (cF0 (pd b)) (dF0) (eF0 (pd b)) := by decide +kernel
theorem kAl : ∀ b : Bool, Chk (cAl (pd b)) ([]) (eAl (pd b)) := by decide +kernel
theorem kG : ∀ b : Bool, Chk (cG (pd b)) (dG) (eG (pd b)) := by decide +kernel
theorem kGb : ∀ b : Bool, Chk (cGb (pd b)) (dGb) (eGb (pd b)) := by decide +kernel
theorem kGe : ∀ b : Bool, Chk (cGe 54 (pd b)) ([]) (eGe (pd b)) := by decide +kernel
theorem kAb : ∀ b : Bool, Chk (cAb (pd b)) ([]) (eAb (pd b)) := by decide +kernel
theorem kNo : ∀ b : Bool, ∀ q ∈ [(2176, 2180), (2180, 2184), (2185, 2189)], Chk (cNo q.1 q.2 (pd b)) ([]) (eNo q.2) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
