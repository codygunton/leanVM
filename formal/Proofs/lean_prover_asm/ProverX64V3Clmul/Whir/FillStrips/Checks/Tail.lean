module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, a half's last words
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kT1 : ∀ b z : Bool, ∀ s < 2, Chk (cT1 z s (pd b)) ([]) (eT1 z s (pd b)) := by decide +kernel
theorem kT2 : ∀ b z : Bool, ∀ s < 2, Chk (cT2 z s (pd b)) ([]) (eT2 z s (pd b)) := by decide +kernel
theorem kT3 : ∀ b z : Bool, ∀ s < 2, Chk (cT3 z s (pd b)) ([]) (eT3 z s (pd b)) := by decide +kernel
theorem kT4 : ∀ b z : Bool, ∀ s < 2, Chk (cT4 z s (pd b)) ([]) (eT4 z s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
