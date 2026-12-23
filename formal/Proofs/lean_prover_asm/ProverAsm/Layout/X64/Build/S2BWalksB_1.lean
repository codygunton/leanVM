module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the scan's heads after the first stacked placement (`cB k`)

The family's members 27 to 53; its check from its members (`all_lt_succ`) is `S2BWalksB`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fB` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wB_27_ok : walkOkBG (cB (27 + 1)) (tgtB (27 + 1)) (fB (27 + 1)) = true := by
  decide +kernel
theorem wB_28_ok : walkOkBG (cB (28 + 1)) (tgtB (28 + 1)) (fB (28 + 1)) = true := by
  decide +kernel
theorem wB_29_ok : walkOkBG (cB (29 + 1)) (tgtB (29 + 1)) (fB (29 + 1)) = true := by
  decide +kernel
theorem wB_30_ok : walkOkBG (cB (30 + 1)) (tgtB (30 + 1)) (fB (30 + 1)) = true := by
  decide +kernel
theorem wB_31_ok : walkOkBG (cB (31 + 1)) (tgtB (31 + 1)) (fB (31 + 1)) = true := by
  decide +kernel
theorem wB_32_ok : walkOkBG (cB (32 + 1)) (tgtB (32 + 1)) (fB (32 + 1)) = true := by
  decide +kernel
theorem wB_33_ok : walkOkBG (cB (33 + 1)) (tgtB (33 + 1)) (fB (33 + 1)) = true := by
  decide +kernel
theorem wB_34_ok : walkOkBG (cB (34 + 1)) (tgtB (34 + 1)) (fB (34 + 1)) = true := by
  decide +kernel
theorem wB_35_ok : walkOkBG (cB (35 + 1)) (tgtB (35 + 1)) (fB (35 + 1)) = true := by
  decide +kernel
theorem wB_36_ok : walkOkBG (cB (36 + 1)) (tgtB (36 + 1)) (fB (36 + 1)) = true := by
  decide +kernel
theorem wB_37_ok : walkOkBG (cB (37 + 1)) (tgtB (37 + 1)) (fB (37 + 1)) = true := by
  decide +kernel
theorem wB_38_ok : walkOkBG (cB (38 + 1)) (tgtB (38 + 1)) (fB (38 + 1)) = true := by
  decide +kernel
theorem wB_39_ok : walkOkBG (cB (39 + 1)) (tgtB (39 + 1)) (fB (39 + 1)) = true := by
  decide +kernel
theorem wB_40_ok : walkOkBG (cB (40 + 1)) (tgtB (40 + 1)) (fB (40 + 1)) = true := by
  decide +kernel
theorem wB_41_ok : walkOkBG (cB (41 + 1)) (tgtB (41 + 1)) (fB (41 + 1)) = true := by
  decide +kernel
theorem wB_42_ok : walkOkBG (cB (42 + 1)) (tgtB (42 + 1)) (fB (42 + 1)) = true := by
  decide +kernel
theorem wB_43_ok : walkOkBG (cB (43 + 1)) (tgtB (43 + 1)) (fB (43 + 1)) = true := by
  decide +kernel
theorem wB_44_ok : walkOkBG (cB (44 + 1)) (tgtB (44 + 1)) (fB (44 + 1)) = true := by
  decide +kernel
theorem wB_45_ok : walkOkBG (cB (45 + 1)) (tgtB (45 + 1)) (fB (45 + 1)) = true := by
  decide +kernel
theorem wB_46_ok : walkOkBG (cB (46 + 1)) (tgtB (46 + 1)) (fB (46 + 1)) = true := by
  decide +kernel
theorem wB_47_ok : walkOkBG (cB (47 + 1)) (tgtB (47 + 1)) (fB (47 + 1)) = true := by
  decide +kernel
theorem wB_48_ok : walkOkBG (cB (48 + 1)) (tgtB (48 + 1)) (fB (48 + 1)) = true := by
  decide +kernel
theorem wB_49_ok : walkOkBG (cB (49 + 1)) (tgtB (49 + 1)) (fB (49 + 1)) = true := by
  decide +kernel
theorem wB_50_ok : walkOkBG (cB (50 + 1)) (tgtB (50 + 1)) (fB (50 + 1)) = true := by
  decide +kernel
theorem wB_51_ok : walkOkBG (cB (51 + 1)) (tgtB (51 + 1)) (fB (51 + 1)) = true := by
  decide +kernel
theorem wB_52_ok : walkOkBG (cB (52 + 1)) (tgtB (52 + 1)) (fB (52 + 1)) = true := by
  decide +kernel
theorem wB_53_ok : walkOkBG (cB (53 + 1)) (tgtB (53 + 1)) (fB (53 + 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
