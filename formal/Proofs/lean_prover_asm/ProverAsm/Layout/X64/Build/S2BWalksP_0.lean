module

public import ProverAsm.Layout.X64.Build.S2BChk
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.S2BCuts
public meta import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cPush k`)

The family's members 0 to 52; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fP` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_0_ok : walkOkBG (cPush (0 + 1)) (tgtP (0 + 1)) (fP (0 + 1)) = true := by
  heavy_decide
theorem wP_1_ok : walkOkBG (cPush (1 + 1)) (tgtP (1 + 1)) (fP (1 + 1)) = true := by
  heavy_decide
theorem wP_2_ok : walkOkBG (cPush (2 + 1)) (tgtP (2 + 1)) (fP (2 + 1)) = true := by
  heavy_decide
theorem wP_3_ok : walkOkBG (cPush (3 + 1)) (tgtP (3 + 1)) (fP (3 + 1)) = true := by
  heavy_decide
theorem wP_4_ok : walkOkBG (cPush (4 + 1)) (tgtP (4 + 1)) (fP (4 + 1)) = true := by
  heavy_decide
theorem wP_5_ok : walkOkBG (cPush (5 + 1)) (tgtP (5 + 1)) (fP (5 + 1)) = true := by
  heavy_decide
theorem wP_6_ok : walkOkBG (cPush (6 + 1)) (tgtP (6 + 1)) (fP (6 + 1)) = true := by
  heavy_decide
theorem wP_7_ok : walkOkBG (cPush (7 + 1)) (tgtP (7 + 1)) (fP (7 + 1)) = true := by
  heavy_decide
theorem wP_8_ok : walkOkBG (cPush (8 + 1)) (tgtP (8 + 1)) (fP (8 + 1)) = true := by
  heavy_decide
theorem wP_9_ok : walkOkBG (cPush (9 + 1)) (tgtP (9 + 1)) (fP (9 + 1)) = true := by
  heavy_decide
theorem wP_10_ok : walkOkBG (cPush (10 + 1)) (tgtP (10 + 1)) (fP (10 + 1)) = true := by
  heavy_decide
theorem wP_11_ok : walkOkBG (cPush (11 + 1)) (tgtP (11 + 1)) (fP (11 + 1)) = true := by
  heavy_decide
theorem wP_12_ok : walkOkBG (cPush (12 + 1)) (tgtP (12 + 1)) (fP (12 + 1)) = true := by
  heavy_decide
theorem wP_13_ok : walkOkBG (cPush (13 + 1)) (tgtP (13 + 1)) (fP (13 + 1)) = true := by
  heavy_decide
theorem wP_14_ok : walkOkBG (cPush (14 + 1)) (tgtP (14 + 1)) (fP (14 + 1)) = true := by
  heavy_decide
theorem wP_15_ok : walkOkBG (cPush (15 + 1)) (tgtP (15 + 1)) (fP (15 + 1)) = true := by
  heavy_decide
theorem wP_16_ok : walkOkBG (cPush (16 + 1)) (tgtP (16 + 1)) (fP (16 + 1)) = true := by
  heavy_decide
theorem wP_17_ok : walkOkBG (cPush (17 + 1)) (tgtP (17 + 1)) (fP (17 + 1)) = true := by
  heavy_decide
theorem wP_18_ok : walkOkBG (cPush (18 + 1)) (tgtP (18 + 1)) (fP (18 + 1)) = true := by
  heavy_decide
theorem wP_19_ok : walkOkBG (cPush (19 + 1)) (tgtP (19 + 1)) (fP (19 + 1)) = true := by
  heavy_decide
theorem wP_20_ok : walkOkBG (cPush (20 + 1)) (tgtP (20 + 1)) (fP (20 + 1)) = true := by
  heavy_decide
theorem wP_21_ok : walkOkBG (cPush (21 + 1)) (tgtP (21 + 1)) (fP (21 + 1)) = true := by
  heavy_decide
theorem wP_22_ok : walkOkBG (cPush (22 + 1)) (tgtP (22 + 1)) (fP (22 + 1)) = true := by
  heavy_decide
theorem wP_23_ok : walkOkBG (cPush (23 + 1)) (tgtP (23 + 1)) (fP (23 + 1)) = true := by
  heavy_decide
theorem wP_24_ok : walkOkBG (cPush (24 + 1)) (tgtP (24 + 1)) (fP (24 + 1)) = true := by
  heavy_decide
theorem wP_25_ok : walkOkBG (cPush (25 + 1)) (tgtP (25 + 1)) (fP (25 + 1)) = true := by
  heavy_decide
theorem wP_26_ok : walkOkBG (cPush (26 + 1)) (tgtP (26 + 1)) (fP (26 + 1)) = true := by
  heavy_decide
theorem wP_27_ok : walkOkBG (cPush (27 + 1)) (tgtP (27 + 1)) (fP (27 + 1)) = true := by
  heavy_decide
theorem wP_28_ok : walkOkBG (cPush (28 + 1)) (tgtP (28 + 1)) (fP (28 + 1)) = true := by
  heavy_decide
theorem wP_29_ok : walkOkBG (cPush (29 + 1)) (tgtP (29 + 1)) (fP (29 + 1)) = true := by
  heavy_decide
theorem wP_30_ok : walkOkBG (cPush (30 + 1)) (tgtP (30 + 1)) (fP (30 + 1)) = true := by
  heavy_decide
theorem wP_31_ok : walkOkBG (cPush (31 + 1)) (tgtP (31 + 1)) (fP (31 + 1)) = true := by
  heavy_decide
theorem wP_32_ok : walkOkBG (cPush (32 + 1)) (tgtP (32 + 1)) (fP (32 + 1)) = true := by
  heavy_decide
theorem wP_33_ok : walkOkBG (cPush (33 + 1)) (tgtP (33 + 1)) (fP (33 + 1)) = true := by
  heavy_decide
theorem wP_34_ok : walkOkBG (cPush (34 + 1)) (tgtP (34 + 1)) (fP (34 + 1)) = true := by
  heavy_decide
theorem wP_35_ok : walkOkBG (cPush (35 + 1)) (tgtP (35 + 1)) (fP (35 + 1)) = true := by
  heavy_decide
theorem wP_36_ok : walkOkBG (cPush (36 + 1)) (tgtP (36 + 1)) (fP (36 + 1)) = true := by
  heavy_decide
theorem wP_37_ok : walkOkBG (cPush (37 + 1)) (tgtP (37 + 1)) (fP (37 + 1)) = true := by
  heavy_decide
theorem wP_38_ok : walkOkBG (cPush (38 + 1)) (tgtP (38 + 1)) (fP (38 + 1)) = true := by
  heavy_decide
theorem wP_39_ok : walkOkBG (cPush (39 + 1)) (tgtP (39 + 1)) (fP (39 + 1)) = true := by
  heavy_decide
theorem wP_40_ok : walkOkBG (cPush (40 + 1)) (tgtP (40 + 1)) (fP (40 + 1)) = true := by
  heavy_decide
theorem wP_41_ok : walkOkBG (cPush (41 + 1)) (tgtP (41 + 1)) (fP (41 + 1)) = true := by
  heavy_decide
theorem wP_42_ok : walkOkBG (cPush (42 + 1)) (tgtP (42 + 1)) (fP (42 + 1)) = true := by
  heavy_decide
theorem wP_43_ok : walkOkBG (cPush (43 + 1)) (tgtP (43 + 1)) (fP (43 + 1)) = true := by
  heavy_decide
theorem wP_44_ok : walkOkBG (cPush (44 + 1)) (tgtP (44 + 1)) (fP (44 + 1)) = true := by
  heavy_decide
theorem wP_45_ok : walkOkBG (cPush (45 + 1)) (tgtP (45 + 1)) (fP (45 + 1)) = true := by
  heavy_decide
theorem wP_46_ok : walkOkBG (cPush (46 + 1)) (tgtP (46 + 1)) (fP (46 + 1)) = true := by
  heavy_decide
theorem wP_47_ok : walkOkBG (cPush (47 + 1)) (tgtP (47 + 1)) (fP (47 + 1)) = true := by
  heavy_decide
theorem wP_48_ok : walkOkBG (cPush (48 + 1)) (tgtP (48 + 1)) (fP (48 + 1)) = true := by
  heavy_decide
theorem wP_49_ok : walkOkBG (cPush (49 + 1)) (tgtP (49 + 1)) (fP (49 + 1)) = true := by
  heavy_decide
theorem wP_50_ok : walkOkBG (cPush (50 + 1)) (tgtP (50 + 1)) (fP (50 + 1)) = true := by
  heavy_decide
theorem wP_51_ok : walkOkBG (cPush (51 + 1)) (tgtP (51 + 1)) (fP (51 + 1)) = true := by
  heavy_decide
theorem wP_52_ok : walkOkBG (cPush (52 + 1)) (tgtP (52 + 1)) (fP (52 + 1)) = true := by
  heavy_decide

end

end ProverAsm.Layout.X64.Build
