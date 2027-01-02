module

public import ProverAsm.Layout.X64.Build.S2BChk
public meta import ProverAsm.Layout.X64.Build.S2BChk
public meta import ProverAsm.Layout.X64.Build.S2BCuts
import ProverAsm.Heavy

/-!
# `split_stack` (S2), its placements' scan: the pushes (`cPush k`)

The family's members 106 to 158; its check from its members (`all_lt_succ`) is `S2BWalksP`'s.

Each member's walk checked once by the kernel for both its leaves' edges (`leafOkBF`) and the family's check
`fP` (`walkOkBG`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

theorem wP_106_ok : walkOkBG (cPush (106 + 1)) (tgtP (106 + 1)) (fP (106 + 1)) = true := by
  heavy_decide
theorem wP_107_ok : walkOkBG (cPush (107 + 1)) (tgtP (107 + 1)) (fP (107 + 1)) = true := by
  heavy_decide
theorem wP_108_ok : walkOkBG (cPush (108 + 1)) (tgtP (108 + 1)) (fP (108 + 1)) = true := by
  heavy_decide
theorem wP_109_ok : walkOkBG (cPush (109 + 1)) (tgtP (109 + 1)) (fP (109 + 1)) = true := by
  heavy_decide
theorem wP_110_ok : walkOkBG (cPush (110 + 1)) (tgtP (110 + 1)) (fP (110 + 1)) = true := by
  heavy_decide
theorem wP_111_ok : walkOkBG (cPush (111 + 1)) (tgtP (111 + 1)) (fP (111 + 1)) = true := by
  heavy_decide
theorem wP_112_ok : walkOkBG (cPush (112 + 1)) (tgtP (112 + 1)) (fP (112 + 1)) = true := by
  heavy_decide
theorem wP_113_ok : walkOkBG (cPush (113 + 1)) (tgtP (113 + 1)) (fP (113 + 1)) = true := by
  heavy_decide
theorem wP_114_ok : walkOkBG (cPush (114 + 1)) (tgtP (114 + 1)) (fP (114 + 1)) = true := by
  heavy_decide
theorem wP_115_ok : walkOkBG (cPush (115 + 1)) (tgtP (115 + 1)) (fP (115 + 1)) = true := by
  heavy_decide
theorem wP_116_ok : walkOkBG (cPush (116 + 1)) (tgtP (116 + 1)) (fP (116 + 1)) = true := by
  heavy_decide
theorem wP_117_ok : walkOkBG (cPush (117 + 1)) (tgtP (117 + 1)) (fP (117 + 1)) = true := by
  heavy_decide
theorem wP_118_ok : walkOkBG (cPush (118 + 1)) (tgtP (118 + 1)) (fP (118 + 1)) = true := by
  heavy_decide
theorem wP_119_ok : walkOkBG (cPush (119 + 1)) (tgtP (119 + 1)) (fP (119 + 1)) = true := by
  heavy_decide
theorem wP_120_ok : walkOkBG (cPush (120 + 1)) (tgtP (120 + 1)) (fP (120 + 1)) = true := by
  heavy_decide
theorem wP_121_ok : walkOkBG (cPush (121 + 1)) (tgtP (121 + 1)) (fP (121 + 1)) = true := by
  heavy_decide
theorem wP_122_ok : walkOkBG (cPush (122 + 1)) (tgtP (122 + 1)) (fP (122 + 1)) = true := by
  heavy_decide
theorem wP_123_ok : walkOkBG (cPush (123 + 1)) (tgtP (123 + 1)) (fP (123 + 1)) = true := by
  heavy_decide
theorem wP_124_ok : walkOkBG (cPush (124 + 1)) (tgtP (124 + 1)) (fP (124 + 1)) = true := by
  heavy_decide
theorem wP_125_ok : walkOkBG (cPush (125 + 1)) (tgtP (125 + 1)) (fP (125 + 1)) = true := by
  heavy_decide
theorem wP_126_ok : walkOkBG (cPush (126 + 1)) (tgtP (126 + 1)) (fP (126 + 1)) = true := by
  heavy_decide
theorem wP_127_ok : walkOkBG (cPush (127 + 1)) (tgtP (127 + 1)) (fP (127 + 1)) = true := by
  heavy_decide
theorem wP_128_ok : walkOkBG (cPush (128 + 1)) (tgtP (128 + 1)) (fP (128 + 1)) = true := by
  heavy_decide
theorem wP_129_ok : walkOkBG (cPush (129 + 1)) (tgtP (129 + 1)) (fP (129 + 1)) = true := by
  heavy_decide
theorem wP_130_ok : walkOkBG (cPush (130 + 1)) (tgtP (130 + 1)) (fP (130 + 1)) = true := by
  heavy_decide
theorem wP_131_ok : walkOkBG (cPush (131 + 1)) (tgtP (131 + 1)) (fP (131 + 1)) = true := by
  heavy_decide
theorem wP_132_ok : walkOkBG (cPush (132 + 1)) (tgtP (132 + 1)) (fP (132 + 1)) = true := by
  heavy_decide
theorem wP_133_ok : walkOkBG (cPush (133 + 1)) (tgtP (133 + 1)) (fP (133 + 1)) = true := by
  heavy_decide
theorem wP_134_ok : walkOkBG (cPush (134 + 1)) (tgtP (134 + 1)) (fP (134 + 1)) = true := by
  heavy_decide
theorem wP_135_ok : walkOkBG (cPush (135 + 1)) (tgtP (135 + 1)) (fP (135 + 1)) = true := by
  heavy_decide
theorem wP_136_ok : walkOkBG (cPush (136 + 1)) (tgtP (136 + 1)) (fP (136 + 1)) = true := by
  heavy_decide
theorem wP_137_ok : walkOkBG (cPush (137 + 1)) (tgtP (137 + 1)) (fP (137 + 1)) = true := by
  heavy_decide
theorem wP_138_ok : walkOkBG (cPush (138 + 1)) (tgtP (138 + 1)) (fP (138 + 1)) = true := by
  heavy_decide
theorem wP_139_ok : walkOkBG (cPush (139 + 1)) (tgtP (139 + 1)) (fP (139 + 1)) = true := by
  heavy_decide
theorem wP_140_ok : walkOkBG (cPush (140 + 1)) (tgtP (140 + 1)) (fP (140 + 1)) = true := by
  heavy_decide
theorem wP_141_ok : walkOkBG (cPush (141 + 1)) (tgtP (141 + 1)) (fP (141 + 1)) = true := by
  heavy_decide
theorem wP_142_ok : walkOkBG (cPush (142 + 1)) (tgtP (142 + 1)) (fP (142 + 1)) = true := by
  heavy_decide
theorem wP_143_ok : walkOkBG (cPush (143 + 1)) (tgtP (143 + 1)) (fP (143 + 1)) = true := by
  heavy_decide
theorem wP_144_ok : walkOkBG (cPush (144 + 1)) (tgtP (144 + 1)) (fP (144 + 1)) = true := by
  heavy_decide
theorem wP_145_ok : walkOkBG (cPush (145 + 1)) (tgtP (145 + 1)) (fP (145 + 1)) = true := by
  heavy_decide
theorem wP_146_ok : walkOkBG (cPush (146 + 1)) (tgtP (146 + 1)) (fP (146 + 1)) = true := by
  heavy_decide
theorem wP_147_ok : walkOkBG (cPush (147 + 1)) (tgtP (147 + 1)) (fP (147 + 1)) = true := by
  heavy_decide
theorem wP_148_ok : walkOkBG (cPush (148 + 1)) (tgtP (148 + 1)) (fP (148 + 1)) = true := by
  heavy_decide
theorem wP_149_ok : walkOkBG (cPush (149 + 1)) (tgtP (149 + 1)) (fP (149 + 1)) = true := by
  heavy_decide
theorem wP_150_ok : walkOkBG (cPush (150 + 1)) (tgtP (150 + 1)) (fP (150 + 1)) = true := by
  heavy_decide
theorem wP_151_ok : walkOkBG (cPush (151 + 1)) (tgtP (151 + 1)) (fP (151 + 1)) = true := by
  heavy_decide
theorem wP_152_ok : walkOkBG (cPush (152 + 1)) (tgtP (152 + 1)) (fP (152 + 1)) = true := by
  heavy_decide
theorem wP_153_ok : walkOkBG (cPush (153 + 1)) (tgtP (153 + 1)) (fP (153 + 1)) = true := by
  heavy_decide
theorem wP_154_ok : walkOkBG (cPush (154 + 1)) (tgtP (154 + 1)) (fP (154 + 1)) = true := by
  heavy_decide
theorem wP_155_ok : walkOkBG (cPush (155 + 1)) (tgtP (155 + 1)) (fP (155 + 1)) = true := by
  heavy_decide
theorem wP_156_ok : walkOkBG (cPush (156 + 1)) (tgtP (156 + 1)) (fP (156 + 1)) = true := by
  heavy_decide
theorem wP_157_ok : walkOkBG (cPush (157 + 1)) (tgtP (157 + 1)) (fP (157 + 1)) = true := by
  heavy_decide
theorem wP_158_ok : walkOkBG (cPush (158 + 1)) (tgtP (158 + 1)) (fP (158 + 1)) = true := by
  heavy_decide

end

end ProverAsm.Layout.X64.Build
