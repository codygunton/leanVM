module

public import Bridge.ProverAsm.Statement.Build.X64
public import ProverAsm.Model.End.Layout
public import ProverAsm.Bus.X64.Kit

/-!
# Part of `Kit` (x86-64)

Declarations of `ProverX64V3Clmul.Shim.ProgramNew.Kit`:
`gPowBlocks_live`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End

public section

/-- `TABLES`' buffers are live. -/
theorem gPowBlocks_live [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d)
    {t : HeapBlock} (ht : t ∈ gPowBlocks d) : t ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := h
  unfold gPowBlocks at ht
  dsimp only at ht
  split at ht
  · rename_i h0
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have hj2 := List.mem_range.mp hj
    rcases hst with h3 | ⟨-, hk2⟩
    · rw [h3.2] at h0
      cases h0
    · obtain ⟨buf, cap, hc, hp, -, -, hlive, -⟩ := hk2 j hj2
      have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
      have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
      simp only [off] at hwp hwc
      rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hlive
  · cases ht

end

end ProverX64V3Clmul.Shim.ProgramNew
