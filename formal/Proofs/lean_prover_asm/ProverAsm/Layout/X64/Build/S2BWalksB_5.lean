module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 135 to 161; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_135_ok : walkOkBG (cB (135 + 1)) (tgtB (135 + 1)) (fB (135 + 1)) = true := by
  decide +kernel
theorem wB_136_ok : walkOkBG (cB (136 + 1)) (tgtB (136 + 1)) (fB (136 + 1)) = true := by
  decide +kernel
theorem wB_137_ok : walkOkBG (cB (137 + 1)) (tgtB (137 + 1)) (fB (137 + 1)) = true := by
  decide +kernel
theorem wB_138_ok : walkOkBG (cB (138 + 1)) (tgtB (138 + 1)) (fB (138 + 1)) = true := by
  decide +kernel
theorem wB_139_ok : walkOkBG (cB (139 + 1)) (tgtB (139 + 1)) (fB (139 + 1)) = true := by
  decide +kernel
theorem wB_140_ok : walkOkBG (cB (140 + 1)) (tgtB (140 + 1)) (fB (140 + 1)) = true := by
  decide +kernel
theorem wB_141_ok : walkOkBG (cB (141 + 1)) (tgtB (141 + 1)) (fB (141 + 1)) = true := by
  decide +kernel
theorem wB_142_ok : walkOkBG (cB (142 + 1)) (tgtB (142 + 1)) (fB (142 + 1)) = true := by
  decide +kernel
theorem wB_143_ok : walkOkBG (cB (143 + 1)) (tgtB (143 + 1)) (fB (143 + 1)) = true := by
  decide +kernel
theorem wB_144_ok : walkOkBG (cB (144 + 1)) (tgtB (144 + 1)) (fB (144 + 1)) = true := by
  decide +kernel
theorem wB_145_ok : walkOkBG (cB (145 + 1)) (tgtB (145 + 1)) (fB (145 + 1)) = true := by
  decide +kernel
theorem wB_146_ok : walkOkBG (cB (146 + 1)) (tgtB (146 + 1)) (fB (146 + 1)) = true := by
  decide +kernel
theorem wB_147_ok : walkOkBG (cB (147 + 1)) (tgtB (147 + 1)) (fB (147 + 1)) = true := by
  decide +kernel
theorem wB_148_ok : walkOkBG (cB (148 + 1)) (tgtB (148 + 1)) (fB (148 + 1)) = true := by
  decide +kernel
theorem wB_149_ok : walkOkBG (cB (149 + 1)) (tgtB (149 + 1)) (fB (149 + 1)) = true := by
  decide +kernel
theorem wB_150_ok : walkOkBG (cB (150 + 1)) (tgtB (150 + 1)) (fB (150 + 1)) = true := by
  decide +kernel
theorem wB_151_ok : walkOkBG (cB (151 + 1)) (tgtB (151 + 1)) (fB (151 + 1)) = true := by
  decide +kernel
theorem wB_152_ok : walkOkBG (cB (152 + 1)) (tgtB (152 + 1)) (fB (152 + 1)) = true := by
  decide +kernel
theorem wB_153_ok : walkOkBG (cB (153 + 1)) (tgtB (153 + 1)) (fB (153 + 1)) = true := by
  decide +kernel
theorem wB_154_ok : walkOkBG (cB (154 + 1)) (tgtB (154 + 1)) (fB (154 + 1)) = true := by
  decide +kernel
theorem wB_155_ok : walkOkBG (cB (155 + 1)) (tgtB (155 + 1)) (fB (155 + 1)) = true := by
  decide +kernel
theorem wB_156_ok : walkOkBG (cB (156 + 1)) (tgtB (156 + 1)) (fB (156 + 1)) = true := by
  decide +kernel
theorem wB_157_ok : walkOkBG (cB (157 + 1)) (tgtB (157 + 1)) (fB (157 + 1)) = true := by
  decide +kernel
theorem wB_158_ok : walkOkBG (cB (158 + 1)) (tgtB (158 + 1)) (fB (158 + 1)) = true := by
  decide +kernel
theorem wB_159_ok : walkOkBG (cB (159 + 1)) (tgtB (159 + 1)) (fB (159 + 1)) = true := by
  decide +kernel
theorem wB_160_ok : walkOkBG (cB (160 + 1)) (tgtB (160 + 1)) (fB (160 + 1)) = true := by
  decide +kernel
theorem wB_161_ok : walkOkBG (cB (161 + 1)) (tgtB (161 + 1)) (fB (161 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
