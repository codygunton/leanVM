module

public import ProverX64V3Clmul.Whir.Project.Body.FinChecks
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks

/-!
# The closure of `Terms::project`: the checks of its finish at each place of the frame

A bit of the transposed sums, a vector turn and a single word of the addition to the row: the code finds the word of the frame by an index, and each index has its walk.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

public section

theorem bits0 : ∀ j < 64, bitC 0 j = true := by decide +kernel
theorem bits1 : ∀ j < 64, bitC 1 j = true := by decide +kernel
theorem bits2 : ∀ j < 64, bitC2 j = true := by decide +kernel
theorem vecs : ∀ n < 47, vecC n = true := by decide +kernel
theorem ones : ∀ m, 188 ≤ m → m < 192 → oneC m = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
