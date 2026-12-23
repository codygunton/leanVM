module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 81 to 107; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_81_ok : walkOkBG (cB (81 + 1)) (tgtB (81 + 1)) (fB (81 + 1)) = true := by
  decide +kernel
theorem wB_82_ok : walkOkBG (cB (82 + 1)) (tgtB (82 + 1)) (fB (82 + 1)) = true := by
  decide +kernel
theorem wB_83_ok : walkOkBG (cB (83 + 1)) (tgtB (83 + 1)) (fB (83 + 1)) = true := by
  decide +kernel
theorem wB_84_ok : walkOkBG (cB (84 + 1)) (tgtB (84 + 1)) (fB (84 + 1)) = true := by
  decide +kernel
theorem wB_85_ok : walkOkBG (cB (85 + 1)) (tgtB (85 + 1)) (fB (85 + 1)) = true := by
  decide +kernel
theorem wB_86_ok : walkOkBG (cB (86 + 1)) (tgtB (86 + 1)) (fB (86 + 1)) = true := by
  decide +kernel
theorem wB_87_ok : walkOkBG (cB (87 + 1)) (tgtB (87 + 1)) (fB (87 + 1)) = true := by
  decide +kernel
theorem wB_88_ok : walkOkBG (cB (88 + 1)) (tgtB (88 + 1)) (fB (88 + 1)) = true := by
  decide +kernel
theorem wB_89_ok : walkOkBG (cB (89 + 1)) (tgtB (89 + 1)) (fB (89 + 1)) = true := by
  decide +kernel
theorem wB_90_ok : walkOkBG (cB (90 + 1)) (tgtB (90 + 1)) (fB (90 + 1)) = true := by
  decide +kernel
theorem wB_91_ok : walkOkBG (cB (91 + 1)) (tgtB (91 + 1)) (fB (91 + 1)) = true := by
  decide +kernel
theorem wB_92_ok : walkOkBG (cB (92 + 1)) (tgtB (92 + 1)) (fB (92 + 1)) = true := by
  decide +kernel
theorem wB_93_ok : walkOkBG (cB (93 + 1)) (tgtB (93 + 1)) (fB (93 + 1)) = true := by
  decide +kernel
theorem wB_94_ok : walkOkBG (cB (94 + 1)) (tgtB (94 + 1)) (fB (94 + 1)) = true := by
  decide +kernel
theorem wB_95_ok : walkOkBG (cB (95 + 1)) (tgtB (95 + 1)) (fB (95 + 1)) = true := by
  decide +kernel
theorem wB_96_ok : walkOkBG (cB (96 + 1)) (tgtB (96 + 1)) (fB (96 + 1)) = true := by
  decide +kernel
theorem wB_97_ok : walkOkBG (cB (97 + 1)) (tgtB (97 + 1)) (fB (97 + 1)) = true := by
  decide +kernel
theorem wB_98_ok : walkOkBG (cB (98 + 1)) (tgtB (98 + 1)) (fB (98 + 1)) = true := by
  decide +kernel
theorem wB_99_ok : walkOkBG (cB (99 + 1)) (tgtB (99 + 1)) (fB (99 + 1)) = true := by
  decide +kernel
theorem wB_100_ok : walkOkBG (cB (100 + 1)) (tgtB (100 + 1)) (fB (100 + 1)) = true := by
  decide +kernel
theorem wB_101_ok : walkOkBG (cB (101 + 1)) (tgtB (101 + 1)) (fB (101 + 1)) = true := by
  decide +kernel
theorem wB_102_ok : walkOkBG (cB (102 + 1)) (tgtB (102 + 1)) (fB (102 + 1)) = true := by
  decide +kernel
theorem wB_103_ok : walkOkBG (cB (103 + 1)) (tgtB (103 + 1)) (fB (103 + 1)) = true := by
  decide +kernel
theorem wB_104_ok : walkOkBG (cB (104 + 1)) (tgtB (104 + 1)) (fB (104 + 1)) = true := by
  decide +kernel
theorem wB_105_ok : walkOkBG (cB (105 + 1)) (tgtB (105 + 1)) (fB (105 + 1)) = true := by
  decide +kernel
theorem wB_106_ok : walkOkBG (cB (106 + 1)) (tgtB (106 + 1)) (fB (106 + 1)) = true := by
  decide +kernel
theorem wB_107_ok : walkOkBG (cB (107 + 1)) (tgtB (107 + 1)) (fB (107 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
