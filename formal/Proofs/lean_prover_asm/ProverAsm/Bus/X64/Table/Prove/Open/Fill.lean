module

import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Bus.X64.Table.Prove.Open.Walks
import all ProverAsm.Bus.X64.Table.Prove.Open.Walks
import ProverAsm.Heavy

/-!
# The walk that fills the point's buffer

`fill_walk`: for each number of rounds the walk has one leaf, which is as `FillOk` says. The numbers are in six parts, as one check of all of them takes too much memory.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Bus.Rows (tableCode)

set_option Elab.async false

theorem fillWalk0 : ∀ t < 24, 0 < t → FillWalk t = true := by heavy_decide

theorem fillWalk1 : ∀ t < 10, FillWalk (24 + t) = true := by heavy_decide

theorem fillWalk2 : ∀ t < 7, FillWalk (34 + t) = true := by heavy_decide

theorem fillWalk3 : ∀ t < 5, FillWalk (41 + t) = true := by heavy_decide

theorem fillWalk4 : ∀ t < 5, FillWalk (46 + t) = true := by heavy_decide

theorem fillWalk5 : ∀ t < 5, FillWalk (51 + t) = true := by heavy_decide

/-- **The walk that fills the point's buffer**, for each number of rounds. -/
theorem fillWalk (n : Nat) (hn : n < 56) (h0 : 0 < n) : FillWalk n = true := by
  rcases Nat.lt_or_ge n 24 with h1 | h1
  · exact fillWalk0 n h1 h0
  rcases Nat.lt_or_ge n 34 with h2 | h2
  · exact Nat.add_sub_cancel' h1 ▸ fillWalk1 (n - 24) (by omega)
  rcases Nat.lt_or_ge n 41 with h3 | h3
  · exact Nat.add_sub_cancel' h2 ▸ fillWalk2 (n - 34) (by omega)
  rcases Nat.lt_or_ge n 46 with h4 | h4
  · exact Nat.add_sub_cancel' h3 ▸ fillWalk3 (n - 41) (by omega)
  rcases Nat.lt_or_ge n 51 with h5 | h5
  · exact Nat.add_sub_cancel' h4 ▸ fillWalk4 (n - 46) (by omega)
  exact Nat.add_sub_cancel' h5 ▸ fillWalk5 (n - 51) (by omega)

theorem fill_walk {n : Nat} (hn : n < 56) (h0 : 0 < n) : ∃ lf, run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [5066] (fillT n).i (fillT n).S = some [lf] ∧ FillOk n lf = true := by
  have h := fillWalk n hn h0
  unfold FillWalk at h
  split at h
  · rename_i lf he
    exact ⟨lf, he, h⟩
  · cases h

end ProverAsm.Bus.X64.Table.Prove.Open
