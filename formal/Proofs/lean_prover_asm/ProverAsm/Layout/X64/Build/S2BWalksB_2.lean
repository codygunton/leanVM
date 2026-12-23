module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 54 to 80; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_54_ok : walkOkBG (cB (54 + 1)) (tgtB (54 + 1)) (fB (54 + 1)) = true := by
  decide +kernel
theorem wB_55_ok : walkOkBG (cB (55 + 1)) (tgtB (55 + 1)) (fB (55 + 1)) = true := by
  decide +kernel
theorem wB_56_ok : walkOkBG (cB (56 + 1)) (tgtB (56 + 1)) (fB (56 + 1)) = true := by
  decide +kernel
theorem wB_57_ok : walkOkBG (cB (57 + 1)) (tgtB (57 + 1)) (fB (57 + 1)) = true := by
  decide +kernel
theorem wB_58_ok : walkOkBG (cB (58 + 1)) (tgtB (58 + 1)) (fB (58 + 1)) = true := by
  decide +kernel
theorem wB_59_ok : walkOkBG (cB (59 + 1)) (tgtB (59 + 1)) (fB (59 + 1)) = true := by
  decide +kernel
theorem wB_60_ok : walkOkBG (cB (60 + 1)) (tgtB (60 + 1)) (fB (60 + 1)) = true := by
  decide +kernel
theorem wB_61_ok : walkOkBG (cB (61 + 1)) (tgtB (61 + 1)) (fB (61 + 1)) = true := by
  decide +kernel
theorem wB_62_ok : walkOkBG (cB (62 + 1)) (tgtB (62 + 1)) (fB (62 + 1)) = true := by
  decide +kernel
theorem wB_63_ok : walkOkBG (cB (63 + 1)) (tgtB (63 + 1)) (fB (63 + 1)) = true := by
  decide +kernel
theorem wB_64_ok : walkOkBG (cB (64 + 1)) (tgtB (64 + 1)) (fB (64 + 1)) = true := by
  decide +kernel
theorem wB_65_ok : walkOkBG (cB (65 + 1)) (tgtB (65 + 1)) (fB (65 + 1)) = true := by
  decide +kernel
theorem wB_66_ok : walkOkBG (cB (66 + 1)) (tgtB (66 + 1)) (fB (66 + 1)) = true := by
  decide +kernel
theorem wB_67_ok : walkOkBG (cB (67 + 1)) (tgtB (67 + 1)) (fB (67 + 1)) = true := by
  decide +kernel
theorem wB_68_ok : walkOkBG (cB (68 + 1)) (tgtB (68 + 1)) (fB (68 + 1)) = true := by
  decide +kernel
theorem wB_69_ok : walkOkBG (cB (69 + 1)) (tgtB (69 + 1)) (fB (69 + 1)) = true := by
  decide +kernel
theorem wB_70_ok : walkOkBG (cB (70 + 1)) (tgtB (70 + 1)) (fB (70 + 1)) = true := by
  decide +kernel
theorem wB_71_ok : walkOkBG (cB (71 + 1)) (tgtB (71 + 1)) (fB (71 + 1)) = true := by
  decide +kernel
theorem wB_72_ok : walkOkBG (cB (72 + 1)) (tgtB (72 + 1)) (fB (72 + 1)) = true := by
  decide +kernel
theorem wB_73_ok : walkOkBG (cB (73 + 1)) (tgtB (73 + 1)) (fB (73 + 1)) = true := by
  decide +kernel
theorem wB_74_ok : walkOkBG (cB (74 + 1)) (tgtB (74 + 1)) (fB (74 + 1)) = true := by
  decide +kernel
theorem wB_75_ok : walkOkBG (cB (75 + 1)) (tgtB (75 + 1)) (fB (75 + 1)) = true := by
  decide +kernel
theorem wB_76_ok : walkOkBG (cB (76 + 1)) (tgtB (76 + 1)) (fB (76 + 1)) = true := by
  decide +kernel
theorem wB_77_ok : walkOkBG (cB (77 + 1)) (tgtB (77 + 1)) (fB (77 + 1)) = true := by
  decide +kernel
theorem wB_78_ok : walkOkBG (cB (78 + 1)) (tgtB (78 + 1)) (fB (78 + 1)) = true := by
  decide +kernel
theorem wB_79_ok : walkOkBG (cB (79 + 1)) (tgtB (79 + 1)) (fB (79 + 1)) = true := by
  decide +kernel
theorem wB_80_ok : walkOkBG (cB (80 + 1)) (tgtB (80 + 1)) (fB (80 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
