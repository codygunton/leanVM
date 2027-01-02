module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the blocks' numbers of a sparse step
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kT : ∀ b : Bool, ∀ s < 10, Chk (cT s (pd b)) (dT) (eT s (pd b)) := by decide +kernel
theorem kR16 : ∀ b : Bool, ∀ s < 10, Chk (cR16 s (pd b)) ([]) (eR16 s (pd b)) := by decide +kernel
theorem kR4 : ∀ b : Bool, ∀ s < 10, Chk (cR4 s (pd b)) ([]) (eR4 s (pd b)) := by decide +kernel
theorem kR1 : ∀ b : Bool, ∀ s < 10, Chk (cR1 s (pd b)) ([]) (eR1 s (pd b)) := by decide +kernel
theorem kR2 : ∀ b : Bool, ∀ s < 10, Chk (cR2 s (pd b)) ([]) (eR2 s (pd b)) := by decide +kernel
theorem kK : ∀ b : Bool, ∀ s < 10, Chk (cK 54 s (pd b)) ([]) (eK s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
