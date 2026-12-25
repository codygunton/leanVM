module

public import ProverAsm.Layout.X64.Build.S2BChkX

/-!
# `split_stack` (S2), its placements' scan: the scan's heads before the first stacked placement (`cA k`)

The family's members 53 to 105; its check from its members (`all_lt_succ`) is `S2BWalksA`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fA` (`walkOkBG`), in
the form `walkOkBX`, whose calls are checked by one search a word.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wA_53_ok : walkOkBG (cA 53) (tgtA 53) (fA 53) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_54_ok : walkOkBG (cA 54) (tgtA 54) (fA 54) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_55_ok : walkOkBG (cA 55) (tgtA 55) (fA 55) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_56_ok : walkOkBG (cA 56) (tgtA 56) (fA 56) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_57_ok : walkOkBG (cA 57) (tgtA 57) (fA 57) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_58_ok : walkOkBG (cA 58) (tgtA 58) (fA 58) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_59_ok : walkOkBG (cA 59) (tgtA 59) (fA 59) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_60_ok : walkOkBG (cA 60) (tgtA 60) (fA 60) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_61_ok : walkOkBG (cA 61) (tgtA 61) (fA 61) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_62_ok : walkOkBG (cA 62) (tgtA 62) (fA 62) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_63_ok : walkOkBG (cA 63) (tgtA 63) (fA 63) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_64_ok : walkOkBG (cA 64) (tgtA 64) (fA 64) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_65_ok : walkOkBG (cA 65) (tgtA 65) (fA 65) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_66_ok : walkOkBG (cA 66) (tgtA 66) (fA 66) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_67_ok : walkOkBG (cA 67) (tgtA 67) (fA 67) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_68_ok : walkOkBG (cA 68) (tgtA 68) (fA 68) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_69_ok : walkOkBG (cA 69) (tgtA 69) (fA 69) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_70_ok : walkOkBG (cA 70) (tgtA 70) (fA 70) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_71_ok : walkOkBG (cA 71) (tgtA 71) (fA 71) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_72_ok : walkOkBG (cA 72) (tgtA 72) (fA 72) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_73_ok : walkOkBG (cA 73) (tgtA 73) (fA 73) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_74_ok : walkOkBG (cA 74) (tgtA 74) (fA 74) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_75_ok : walkOkBG (cA 75) (tgtA 75) (fA 75) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_76_ok : walkOkBG (cA 76) (tgtA 76) (fA 76) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_77_ok : walkOkBG (cA 77) (tgtA 77) (fA 77) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_78_ok : walkOkBG (cA 78) (tgtA 78) (fA 78) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_79_ok : walkOkBG (cA 79) (tgtA 79) (fA 79) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_80_ok : walkOkBG (cA 80) (tgtA 80) (fA 80) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_81_ok : walkOkBG (cA 81) (tgtA 81) (fA 81) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_82_ok : walkOkBG (cA 82) (tgtA 82) (fA 82) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_83_ok : walkOkBG (cA 83) (tgtA 83) (fA 83) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_84_ok : walkOkBG (cA 84) (tgtA 84) (fA 84) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_85_ok : walkOkBG (cA 85) (tgtA 85) (fA 85) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_86_ok : walkOkBG (cA 86) (tgtA 86) (fA 86) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_87_ok : walkOkBG (cA 87) (tgtA 87) (fA 87) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_88_ok : walkOkBG (cA 88) (tgtA 88) (fA 88) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_89_ok : walkOkBG (cA 89) (tgtA 89) (fA 89) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_90_ok : walkOkBG (cA 90) (tgtA 90) (fA 90) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_91_ok : walkOkBG (cA 91) (tgtA 91) (fA 91) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_92_ok : walkOkBG (cA 92) (tgtA 92) (fA 92) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_93_ok : walkOkBG (cA 93) (tgtA 93) (fA 93) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_94_ok : walkOkBG (cA 94) (tgtA 94) (fA 94) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_95_ok : walkOkBG (cA 95) (tgtA 95) (fA 95) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_96_ok : walkOkBG (cA 96) (tgtA 96) (fA 96) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_97_ok : walkOkBG (cA 97) (tgtA 97) (fA 97) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_98_ok : walkOkBG (cA 98) (tgtA 98) (fA 98) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_99_ok : walkOkBG (cA 99) (tgtA 99) (fA 99) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_100_ok : walkOkBG (cA 100) (tgtA 100) (fA 100) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_101_ok : walkOkBG (cA 101) (tgtA 101) (fA 101) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_102_ok : walkOkBG (cA 102) (tgtA 102) (fA 102) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_103_ok : walkOkBG (cA 103) (tgtA 103) (fA 103) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_104_ok : walkOkBG (cA 104) (tgtA 104) (fA 104) = true :=
  walkOkBG_of_X (by decide +kernel)
theorem wA_105_ok : walkOkBG (cA 105) (tgtA 105) (fA 105) = true :=
  walkOkBG_of_X (by decide +kernel)

end

end ProverAsm.Layout.X64.Build
