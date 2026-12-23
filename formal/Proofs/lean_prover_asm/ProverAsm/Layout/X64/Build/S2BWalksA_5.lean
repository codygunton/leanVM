module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 135 to 161; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_135_ok : walkOkBG (cA 135) (tgtA 135) (fA 135) = true := by
  decide +kernel
theorem wA_136_ok : walkOkBG (cA 136) (tgtA 136) (fA 136) = true := by
  decide +kernel
theorem wA_137_ok : walkOkBG (cA 137) (tgtA 137) (fA 137) = true := by
  decide +kernel
theorem wA_138_ok : walkOkBG (cA 138) (tgtA 138) (fA 138) = true := by
  decide +kernel
theorem wA_139_ok : walkOkBG (cA 139) (tgtA 139) (fA 139) = true := by
  decide +kernel
theorem wA_140_ok : walkOkBG (cA 140) (tgtA 140) (fA 140) = true := by
  decide +kernel
theorem wA_141_ok : walkOkBG (cA 141) (tgtA 141) (fA 141) = true := by
  decide +kernel
theorem wA_142_ok : walkOkBG (cA 142) (tgtA 142) (fA 142) = true := by
  decide +kernel
theorem wA_143_ok : walkOkBG (cA 143) (tgtA 143) (fA 143) = true := by
  decide +kernel
theorem wA_144_ok : walkOkBG (cA 144) (tgtA 144) (fA 144) = true := by
  decide +kernel
theorem wA_145_ok : walkOkBG (cA 145) (tgtA 145) (fA 145) = true := by
  decide +kernel
theorem wA_146_ok : walkOkBG (cA 146) (tgtA 146) (fA 146) = true := by
  decide +kernel
theorem wA_147_ok : walkOkBG (cA 147) (tgtA 147) (fA 147) = true := by
  decide +kernel
theorem wA_148_ok : walkOkBG (cA 148) (tgtA 148) (fA 148) = true := by
  decide +kernel
theorem wA_149_ok : walkOkBG (cA 149) (tgtA 149) (fA 149) = true := by
  decide +kernel
theorem wA_150_ok : walkOkBG (cA 150) (tgtA 150) (fA 150) = true := by
  decide +kernel
theorem wA_151_ok : walkOkBG (cA 151) (tgtA 151) (fA 151) = true := by
  decide +kernel
theorem wA_152_ok : walkOkBG (cA 152) (tgtA 152) (fA 152) = true := by
  decide +kernel
theorem wA_153_ok : walkOkBG (cA 153) (tgtA 153) (fA 153) = true := by
  decide +kernel
theorem wA_154_ok : walkOkBG (cA 154) (tgtA 154) (fA 154) = true := by
  decide +kernel
theorem wA_155_ok : walkOkBG (cA 155) (tgtA 155) (fA 155) = true := by
  decide +kernel
theorem wA_156_ok : walkOkBG (cA 156) (tgtA 156) (fA 156) = true := by
  decide +kernel
theorem wA_157_ok : walkOkBG (cA 157) (tgtA 157) (fA 157) = true := by
  decide +kernel
theorem wA_158_ok : walkOkBG (cA 158) (tgtA 158) (fA 158) = true := by
  decide +kernel
theorem wA_159_ok : walkOkBG (cA 159) (tgtA 159) (fA 159) = true := by
  decide +kernel
theorem wA_160_ok : walkOkBG (cA 160) (tgtA 160) (fA 160) = true := by
  decide +kernel
theorem wA_161_ok : walkOkBG (cA 161) (tgtA 161) (fA 161) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
