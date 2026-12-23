module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 189 to 210; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_189_ok : walkOkBG (cA 189) (tgtA 189) (fA 189) = true := by
  decide +kernel
theorem wA_190_ok : walkOkBG (cA 190) (tgtA 190) (fA 190) = true := by
  decide +kernel
theorem wA_191_ok : walkOkBG (cA 191) (tgtA 191) (fA 191) = true := by
  decide +kernel
theorem wA_192_ok : walkOkBG (cA 192) (tgtA 192) (fA 192) = true := by
  decide +kernel
theorem wA_193_ok : walkOkBG (cA 193) (tgtA 193) (fA 193) = true := by
  decide +kernel
theorem wA_194_ok : walkOkBG (cA 194) (tgtA 194) (fA 194) = true := by
  decide +kernel
theorem wA_195_ok : walkOkBG (cA 195) (tgtA 195) (fA 195) = true := by
  decide +kernel
theorem wA_196_ok : walkOkBG (cA 196) (tgtA 196) (fA 196) = true := by
  decide +kernel
theorem wA_197_ok : walkOkBG (cA 197) (tgtA 197) (fA 197) = true := by
  decide +kernel
theorem wA_198_ok : walkOkBG (cA 198) (tgtA 198) (fA 198) = true := by
  decide +kernel
theorem wA_199_ok : walkOkBG (cA 199) (tgtA 199) (fA 199) = true := by
  decide +kernel
theorem wA_200_ok : walkOkBG (cA 200) (tgtA 200) (fA 200) = true := by
  decide +kernel
theorem wA_201_ok : walkOkBG (cA 201) (tgtA 201) (fA 201) = true := by
  decide +kernel
theorem wA_202_ok : walkOkBG (cA 202) (tgtA 202) (fA 202) = true := by
  decide +kernel
theorem wA_203_ok : walkOkBG (cA 203) (tgtA 203) (fA 203) = true := by
  decide +kernel
theorem wA_204_ok : walkOkBG (cA 204) (tgtA 204) (fA 204) = true := by
  decide +kernel
theorem wA_205_ok : walkOkBG (cA 205) (tgtA 205) (fA 205) = true := by
  decide +kernel
theorem wA_206_ok : walkOkBG (cA 206) (tgtA 206) (fA 206) = true := by
  decide +kernel
theorem wA_207_ok : walkOkBG (cA 207) (tgtA 207) (fA 207) = true := by
  decide +kernel
theorem wA_208_ok : walkOkBG (cA 208) (tgtA 208) (fA 208) = true := by
  decide +kernel
theorem wA_209_ok : walkOkBG (cA 209) (tgtA 209) (fA 209) = true := by
  decide +kernel
theorem wA_210_ok : walkOkBG (cA 210) (tgtA 210) (fA 210) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
