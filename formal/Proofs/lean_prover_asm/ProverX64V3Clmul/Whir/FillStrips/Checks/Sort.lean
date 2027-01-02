module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the insertion sort
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kQ0 : ∀ b : Bool, ∀ s < 10, Chk (cQ0 s (pd b)) ([]) (eQ0 s (pd b)) := by decide +kernel
theorem kQ1 : ∀ b : Bool, ∀ s < 10, Chk (cQ1 s (pd b)) ([]) (eQ1 s (pd b)) := by decide +kernel
theorem kQ2 : ∀ b z : Bool, ∀ s < 10, Chk (cQ2 z s (pd b)) (dIns z) (eQ2 z s (pd b)) := by decide +kernel
theorem kQ3 : ∀ b : Bool, ∀ s < 10, Chk (cQ3 s (pd b)) ([]) (eQ3 s (pd b)) := by decide +kernel
theorem kQ4 : ∀ b z : Bool, ∀ s < 10, Chk (cQ4 z s (pd b)) (dIns z) (eQ4 z s (pd b)) := by decide +kernel
theorem kQ5 : ∀ b : Bool, ∀ s < 10, Chk (cQ5 s (pd b)) ([]) (eQ5 s (pd b)) := by decide +kernel
theorem kR : ∀ b : Bool, ∀ s < 10, Chk (cR s (pd b)) ([]) (eR s (pd b)) := by decide +kernel
theorem kRs : ∀ b : Bool, ∀ s < 10, Chk (cRs s (pd b)) ([]) (eRs s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
