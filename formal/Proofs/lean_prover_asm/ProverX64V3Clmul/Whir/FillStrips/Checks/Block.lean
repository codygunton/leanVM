module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, a block's start and its twiddle
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

theorem kB : ∀ b z : Bool, ∀ s < 10, Chk (cB z s (pd b)) (if z then [] else dB s) (eB z s (pd b)) := by decide +kernel
theorem kI : ∀ b z : Bool, ∀ s < 10, Chk (cI z s (pd b)) (dI z s) (eI z s (pd b)) := by decide +kernel
theorem kW : ∀ b z : Bool, ∀ s < 10, Chk (cW z s (pd b)) ([]) (eW z s (pd b)) := by decide +kernel
theorem kZ : ∀ b z : Bool, ∀ s < 10, Chk (cZ z s (pd b)) (dZ z s) (eZ z s (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
