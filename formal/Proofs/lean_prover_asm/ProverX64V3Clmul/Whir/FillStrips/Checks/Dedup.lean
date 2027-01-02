module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the distinct blocks
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kE1 : ∀ b : Bool, ∀ s < 10, Chk (cE1 s (pd b)) ([]) (eE1 s (pd b)) := by decide +kernel
theorem kE2 : ∀ b : Bool, ∀ s < 10, Chk (cE2 s (pd b)) ([]) (eE2 s (pd b)) := by decide +kernel
theorem kE3 : ∀ b : Bool, ∀ s < 10, Chk (cE3 s (pd b)) ([]) (eE3 s (pd b)) := by decide +kernel
theorem kE4 : ∀ b : Bool, ∀ s < 10, Chk (cE4 s (pd b)) ([]) (eE4 s (pd b)) := by decide +kernel
theorem kE5 : ∀ b z : Bool, ∀ s < 10, Chk (cE5 z s (pd b)) ([]) (eE5 z s (pd b)) := by decide +kernel
theorem kU0 : ∀ b : Bool, ∀ s < 10, Chk (cU0 s (pd b)) ([]) (eU0 s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
