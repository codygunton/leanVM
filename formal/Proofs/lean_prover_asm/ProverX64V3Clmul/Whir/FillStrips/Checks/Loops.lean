module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, a block's loops
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kM : ∀ b z : Bool, ∀ s < 10, 0 < s → Chk (cM z s (pd b)) (dM s) (eM z s (pd b)) := by decide +kernel
theorem kX : ∀ b z : Bool, ∀ s < 10, Chk (cX z s (pd b)) ([]) (eX z s (pd b)) := by decide +kernel
theorem kO : ∀ b z : Bool, ∀ s < 10, 5 ≤ s → Chk (cO z s (pd b)) ([]) (eO z s (pd b)) := by decide +kernel
theorem kV : ∀ b z : Bool, ∀ s < 10, 5 ≤ s → Chk (cV z s (pd b)) ([]) (eV z s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
