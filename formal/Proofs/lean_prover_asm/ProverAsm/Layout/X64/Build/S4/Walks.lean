module

public import ProverAsm.Layout.X64.Build.S4.WalksF
public import ProverAsm.Layout.X64.Build.S4.Walks0
public import ProverAsm.Layout.X64.Build.S4.Walks1
public import ProverAsm.Layout.X64.Build.S4.Walks2
public import ProverAsm.Layout.X64.Build.S4.Walks3
public import ProverAsm.Layout.X64.Build.S4.Walks4
public import ProverAsm.Layout.X64.Build.S4.Walks5

/-!
# The tables' fills (S4) (x86-64): the walks of each table
-/

namespace ProverAsm.Layout.X64.Build.S4

public section

/-- **Table `t`'s walks**: from its head, after `n_committed_columns`, after `padding`, after `fill` and after the row's
`free`. -/
theorem walks {t : Nat} (ht : t < 6) : walkS t (cH t) ∧ walkS t (cN t) ∧ walkS t (cPd t) ∧ walkS t (cFl t) ∧
    walkS t (cRf t) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h0_ok, n0_ok, p0_ok, f0_ok, r0_ok⟩
  · exact ⟨h1_ok, n1_ok, p1_ok, f1_ok, r1_ok⟩
  · exact ⟨h2_ok, n2_ok, p2_ok, f2_ok, r2_ok⟩
  · exact ⟨h3_ok, n3_ok, p3_ok, f3_ok, r3_ok⟩
  · exact ⟨h4_ok, n4_ok, p4_ok, f4_ok, r4_ok⟩
  · exact ⟨h5_ok, n5_ok, p5_ok, f5_ok, r5_ok⟩

end

end ProverAsm.Layout.X64.Build.S4
