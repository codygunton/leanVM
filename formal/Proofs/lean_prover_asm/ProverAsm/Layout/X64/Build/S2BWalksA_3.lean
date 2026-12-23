module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 81 to 107; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_81_ok : walkOkBG (cA 81) (tgtA 81) (fA 81) = true := by
  decide +kernel
theorem wA_82_ok : walkOkBG (cA 82) (tgtA 82) (fA 82) = true := by
  decide +kernel
theorem wA_83_ok : walkOkBG (cA 83) (tgtA 83) (fA 83) = true := by
  decide +kernel
theorem wA_84_ok : walkOkBG (cA 84) (tgtA 84) (fA 84) = true := by
  decide +kernel
theorem wA_85_ok : walkOkBG (cA 85) (tgtA 85) (fA 85) = true := by
  decide +kernel
theorem wA_86_ok : walkOkBG (cA 86) (tgtA 86) (fA 86) = true := by
  decide +kernel
theorem wA_87_ok : walkOkBG (cA 87) (tgtA 87) (fA 87) = true := by
  decide +kernel
theorem wA_88_ok : walkOkBG (cA 88) (tgtA 88) (fA 88) = true := by
  decide +kernel
theorem wA_89_ok : walkOkBG (cA 89) (tgtA 89) (fA 89) = true := by
  decide +kernel
theorem wA_90_ok : walkOkBG (cA 90) (tgtA 90) (fA 90) = true := by
  decide +kernel
theorem wA_91_ok : walkOkBG (cA 91) (tgtA 91) (fA 91) = true := by
  decide +kernel
theorem wA_92_ok : walkOkBG (cA 92) (tgtA 92) (fA 92) = true := by
  decide +kernel
theorem wA_93_ok : walkOkBG (cA 93) (tgtA 93) (fA 93) = true := by
  decide +kernel
theorem wA_94_ok : walkOkBG (cA 94) (tgtA 94) (fA 94) = true := by
  decide +kernel
theorem wA_95_ok : walkOkBG (cA 95) (tgtA 95) (fA 95) = true := by
  decide +kernel
theorem wA_96_ok : walkOkBG (cA 96) (tgtA 96) (fA 96) = true := by
  decide +kernel
theorem wA_97_ok : walkOkBG (cA 97) (tgtA 97) (fA 97) = true := by
  decide +kernel
theorem wA_98_ok : walkOkBG (cA 98) (tgtA 98) (fA 98) = true := by
  decide +kernel
theorem wA_99_ok : walkOkBG (cA 99) (tgtA 99) (fA 99) = true := by
  decide +kernel
theorem wA_100_ok : walkOkBG (cA 100) (tgtA 100) (fA 100) = true := by
  decide +kernel
theorem wA_101_ok : walkOkBG (cA 101) (tgtA 101) (fA 101) = true := by
  decide +kernel
theorem wA_102_ok : walkOkBG (cA 102) (tgtA 102) (fA 102) = true := by
  decide +kernel
theorem wA_103_ok : walkOkBG (cA 103) (tgtA 103) (fA 103) = true := by
  decide +kernel
theorem wA_104_ok : walkOkBG (cA 104) (tgtA 104) (fA 104) = true := by
  decide +kernel
theorem wA_105_ok : walkOkBG (cA 105) (tgtA 105) (fA 105) = true := by
  decide +kernel
theorem wA_106_ok : walkOkBG (cA 106) (tgtA 106) (fA 106) = true := by
  decide +kernel
theorem wA_107_ok : walkOkBG (cA 107) (tgtA 107) (fA 107) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
