module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 54 to 80; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_54_ok : walkOkBG (cA 54) (tgtA 54) (fA 54) = true := by
  decide +kernel
theorem wA_55_ok : walkOkBG (cA 55) (tgtA 55) (fA 55) = true := by
  decide +kernel
theorem wA_56_ok : walkOkBG (cA 56) (tgtA 56) (fA 56) = true := by
  decide +kernel
theorem wA_57_ok : walkOkBG (cA 57) (tgtA 57) (fA 57) = true := by
  decide +kernel
theorem wA_58_ok : walkOkBG (cA 58) (tgtA 58) (fA 58) = true := by
  decide +kernel
theorem wA_59_ok : walkOkBG (cA 59) (tgtA 59) (fA 59) = true := by
  decide +kernel
theorem wA_60_ok : walkOkBG (cA 60) (tgtA 60) (fA 60) = true := by
  decide +kernel
theorem wA_61_ok : walkOkBG (cA 61) (tgtA 61) (fA 61) = true := by
  decide +kernel
theorem wA_62_ok : walkOkBG (cA 62) (tgtA 62) (fA 62) = true := by
  decide +kernel
theorem wA_63_ok : walkOkBG (cA 63) (tgtA 63) (fA 63) = true := by
  decide +kernel
theorem wA_64_ok : walkOkBG (cA 64) (tgtA 64) (fA 64) = true := by
  decide +kernel
theorem wA_65_ok : walkOkBG (cA 65) (tgtA 65) (fA 65) = true := by
  decide +kernel
theorem wA_66_ok : walkOkBG (cA 66) (tgtA 66) (fA 66) = true := by
  decide +kernel
theorem wA_67_ok : walkOkBG (cA 67) (tgtA 67) (fA 67) = true := by
  decide +kernel
theorem wA_68_ok : walkOkBG (cA 68) (tgtA 68) (fA 68) = true := by
  decide +kernel
theorem wA_69_ok : walkOkBG (cA 69) (tgtA 69) (fA 69) = true := by
  decide +kernel
theorem wA_70_ok : walkOkBG (cA 70) (tgtA 70) (fA 70) = true := by
  decide +kernel
theorem wA_71_ok : walkOkBG (cA 71) (tgtA 71) (fA 71) = true := by
  decide +kernel
theorem wA_72_ok : walkOkBG (cA 72) (tgtA 72) (fA 72) = true := by
  decide +kernel
theorem wA_73_ok : walkOkBG (cA 73) (tgtA 73) (fA 73) = true := by
  decide +kernel
theorem wA_74_ok : walkOkBG (cA 74) (tgtA 74) (fA 74) = true := by
  decide +kernel
theorem wA_75_ok : walkOkBG (cA 75) (tgtA 75) (fA 75) = true := by
  decide +kernel
theorem wA_76_ok : walkOkBG (cA 76) (tgtA 76) (fA 76) = true := by
  decide +kernel
theorem wA_77_ok : walkOkBG (cA 77) (tgtA 77) (fA 77) = true := by
  decide +kernel
theorem wA_78_ok : walkOkBG (cA 78) (tgtA 78) (fA 78) = true := by
  decide +kernel
theorem wA_79_ok : walkOkBG (cA 79) (tgtA 79) (fA 79) = true := by
  decide +kernel
theorem wA_80_ok : walkOkBG (cA 80) (tgtA 80) (fA 80) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
