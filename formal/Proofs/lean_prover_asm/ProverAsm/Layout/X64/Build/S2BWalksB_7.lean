module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 189 to 209; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_189_ok : walkOkBG (cB (189 + 1)) (tgtB (189 + 1)) (fB (189 + 1)) = true := by
  decide +kernel
theorem wB_190_ok : walkOkBG (cB (190 + 1)) (tgtB (190 + 1)) (fB (190 + 1)) = true := by
  decide +kernel
theorem wB_191_ok : walkOkBG (cB (191 + 1)) (tgtB (191 + 1)) (fB (191 + 1)) = true := by
  decide +kernel
theorem wB_192_ok : walkOkBG (cB (192 + 1)) (tgtB (192 + 1)) (fB (192 + 1)) = true := by
  decide +kernel
theorem wB_193_ok : walkOkBG (cB (193 + 1)) (tgtB (193 + 1)) (fB (193 + 1)) = true := by
  decide +kernel
theorem wB_194_ok : walkOkBG (cB (194 + 1)) (tgtB (194 + 1)) (fB (194 + 1)) = true := by
  decide +kernel
theorem wB_195_ok : walkOkBG (cB (195 + 1)) (tgtB (195 + 1)) (fB (195 + 1)) = true := by
  decide +kernel
theorem wB_196_ok : walkOkBG (cB (196 + 1)) (tgtB (196 + 1)) (fB (196 + 1)) = true := by
  decide +kernel
theorem wB_197_ok : walkOkBG (cB (197 + 1)) (tgtB (197 + 1)) (fB (197 + 1)) = true := by
  decide +kernel
theorem wB_198_ok : walkOkBG (cB (198 + 1)) (tgtB (198 + 1)) (fB (198 + 1)) = true := by
  decide +kernel
theorem wB_199_ok : walkOkBG (cB (199 + 1)) (tgtB (199 + 1)) (fB (199 + 1)) = true := by
  decide +kernel
theorem wB_200_ok : walkOkBG (cB (200 + 1)) (tgtB (200 + 1)) (fB (200 + 1)) = true := by
  decide +kernel
theorem wB_201_ok : walkOkBG (cB (201 + 1)) (tgtB (201 + 1)) (fB (201 + 1)) = true := by
  decide +kernel
theorem wB_202_ok : walkOkBG (cB (202 + 1)) (tgtB (202 + 1)) (fB (202 + 1)) = true := by
  decide +kernel
theorem wB_203_ok : walkOkBG (cB (203 + 1)) (tgtB (203 + 1)) (fB (203 + 1)) = true := by
  decide +kernel
theorem wB_204_ok : walkOkBG (cB (204 + 1)) (tgtB (204 + 1)) (fB (204 + 1)) = true := by
  decide +kernel
theorem wB_205_ok : walkOkBG (cB (205 + 1)) (tgtB (205 + 1)) (fB (205 + 1)) = true := by
  decide +kernel
theorem wB_206_ok : walkOkBG (cB (206 + 1)) (tgtB (206 + 1)) (fB (206 + 1)) = true := by
  decide +kernel
theorem wB_207_ok : walkOkBG (cB (207 + 1)) (tgtB (207 + 1)) (fB (207 + 1)) = true := by
  decide +kernel
theorem wB_208_ok : walkOkBG (cB (208 + 1)) (tgtB (208 + 1)) (fB (208 + 1)) = true := by
  decide +kernel
theorem wB_209_ok : walkOkBG (cB (209 + 1)) (tgtB (209 + 1)) (fB (209 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
