module

public import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Cuts
import ProverAsm.Heavy

/-!
# From the commitment to the bus: the walks of the columns

One for each of the 210 columns, placed (`1`) or not (`0`), by the kernel.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Shim.ProveJoin.BusTables

public section
private theorem col0 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (0 + i) p) (eCol (0 + i) p) = true := by decide +kernel
private theorem col1 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (30 + i) p) (eCol (30 + i) p) = true := by decide +kernel
private theorem col2 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (60 + i) p) (eCol (60 + i) p) = true := by decide +kernel
private theorem col3 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (90 + i) p) (eCol (90 + i) p) = true := by decide +kernel
private theorem col4 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (120 + i) p) (eCol (120 + i) p) = true := by decide +kernel
private theorem col5 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (150 + i) p) (eCol (150 + i) p) = true := by decide +kernel
private theorem col6 : ∀ i < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (180 + i) p) (eCol (180 + i) p) = true := by decide +kernel

/-- **A column's walk.** -/
theorem okCol {i p : Nat} (hi : i < 210) (hp : p < 2) : walkOkJ jt [4625, 4661] (cCol i p) (eCol i p) = true := by
  have key : ∀ k, k ≤ i → i < k + 30 → (∀ j < 30, ∀ p < 2, walkOkJ jt [4625, 4661] (cCol (k + j) p) (eCol (k + j) p) = true) → walkOkJ jt [4625, 4661] (cCol i p) (eCol i p) = true := fun k h1 h2 h ↦ by
    have := h (i - k) (by omega) p hp
    rwa [Nat.add_sub_cancel' h1] at this
  by_cases h1 : i < 30
  · exact key 0 (by omega) h1 col0
  by_cases h2 : i < 60
  · exact key 30 (by omega) h2 col1
  by_cases h3 : i < 90
  · exact key 60 (by omega) h3 col2
  by_cases h4 : i < 120
  · exact key 90 (by omega) h4 col3
  by_cases h5 : i < 150
  · exact key 120 (by omega) h5 col4
  by_cases h6 : i < 180
  · exact key 150 (by omega) h6 col5
  · exact key 180 (by omega) hi col6

#guard_axioms okCol

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
