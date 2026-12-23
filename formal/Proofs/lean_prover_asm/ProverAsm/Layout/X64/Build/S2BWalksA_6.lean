module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 162 to 188; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_162_ok : walkOkBG (cA 162) (tgtA 162) (fA 162) = true := by
  decide +kernel
theorem wA_163_ok : walkOkBG (cA 163) (tgtA 163) (fA 163) = true := by
  decide +kernel
theorem wA_164_ok : walkOkBG (cA 164) (tgtA 164) (fA 164) = true := by
  decide +kernel
theorem wA_165_ok : walkOkBG (cA 165) (tgtA 165) (fA 165) = true := by
  decide +kernel
theorem wA_166_ok : walkOkBG (cA 166) (tgtA 166) (fA 166) = true := by
  decide +kernel
theorem wA_167_ok : walkOkBG (cA 167) (tgtA 167) (fA 167) = true := by
  decide +kernel
theorem wA_168_ok : walkOkBG (cA 168) (tgtA 168) (fA 168) = true := by
  decide +kernel
theorem wA_169_ok : walkOkBG (cA 169) (tgtA 169) (fA 169) = true := by
  decide +kernel
theorem wA_170_ok : walkOkBG (cA 170) (tgtA 170) (fA 170) = true := by
  decide +kernel
theorem wA_171_ok : walkOkBG (cA 171) (tgtA 171) (fA 171) = true := by
  decide +kernel
theorem wA_172_ok : walkOkBG (cA 172) (tgtA 172) (fA 172) = true := by
  decide +kernel
theorem wA_173_ok : walkOkBG (cA 173) (tgtA 173) (fA 173) = true := by
  decide +kernel
theorem wA_174_ok : walkOkBG (cA 174) (tgtA 174) (fA 174) = true := by
  decide +kernel
theorem wA_175_ok : walkOkBG (cA 175) (tgtA 175) (fA 175) = true := by
  decide +kernel
theorem wA_176_ok : walkOkBG (cA 176) (tgtA 176) (fA 176) = true := by
  decide +kernel
theorem wA_177_ok : walkOkBG (cA 177) (tgtA 177) (fA 177) = true := by
  decide +kernel
theorem wA_178_ok : walkOkBG (cA 178) (tgtA 178) (fA 178) = true := by
  decide +kernel
theorem wA_179_ok : walkOkBG (cA 179) (tgtA 179) (fA 179) = true := by
  decide +kernel
theorem wA_180_ok : walkOkBG (cA 180) (tgtA 180) (fA 180) = true := by
  decide +kernel
theorem wA_181_ok : walkOkBG (cA 181) (tgtA 181) (fA 181) = true := by
  decide +kernel
theorem wA_182_ok : walkOkBG (cA 182) (tgtA 182) (fA 182) = true := by
  decide +kernel
theorem wA_183_ok : walkOkBG (cA 183) (tgtA 183) (fA 183) = true := by
  decide +kernel
theorem wA_184_ok : walkOkBG (cA 184) (tgtA 184) (fA 184) = true := by
  decide +kernel
theorem wA_185_ok : walkOkBG (cA 185) (tgtA 185) (fA 185) = true := by
  decide +kernel
theorem wA_186_ok : walkOkBG (cA 186) (tgtA 186) (fA 186) = true := by
  decide +kernel
theorem wA_187_ok : walkOkBG (cA 187) (tgtA 187) (fA 187) = true := by
  decide +kernel
theorem wA_188_ok : walkOkBG (cA 188) (tgtA 188) (fA 188) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
