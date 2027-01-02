module

public import ProverX64V3Clmul.Whir.FillStrips.Tables

/-!
# The sparse transform's first pass: the kernel's runs, the sum of a twiddle's row
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.FnWalk

public section

/-- A domain of `2^D` positions, and a step `s`, where a block's number may be `2^24` or more. -/
@[expose] def bigDs : List (Nat × Nat) := [(26, 0), (27, 0), (27, 1)]
theorem kJ : ∀ b z : Bool, ∀ q ∈ bigDs, Chk (cJ z q.1 q.2 (pd b)) (dJ z q.2) (eJ z q.1 q.2 (pd b)) := by decide +kernel

end

end ProverX64V3Clmul.Whir.FillStrips
