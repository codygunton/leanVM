module

public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s walks, `SplitEq::new` and the frees at the end

A walk from each cut, and each leaf at a cut checked (`edgeOk2`, the next cut's ghosts read off the
leaf, `srcσ`; the leaf's writes' ranges). A walk whose calls return to two places stops at each call
(`Q.calls`), at a cut `snap` of its leaf there, whose walk is the call. A leaf at a panic label is not
checked here; the calls' leaves are checked against their callees' contracts.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

sym_walk wkS0 := run code jumpTargets stops rp.i rp.S
sym_walk wkS1 := run code jumpTargets stops se.i se.S
sym_walk wkS2 := run code jumpTargets (stops ++ calls) et1.i et1.S
@[expose] public section

def snS2_0 : Cut2 := snap et1 wkS2.S0 3154

end

sym_walk wkS2_0 := run code jumpTargets stops snS2_0.i snS2_0.S
@[expose] public section

def snS2_1 : Cut2 := snap et1 wkS2.S1 2806

end

sym_walk wkS2_1 := run code jumpTargets stops snS2_1.i snS2_1.S
sym_walk wkS3 := run code jumpTargets stops pa.i pa.S
sym_walk wkS4 := run code jumpTargets stops l8.i l8.S
sym_walk wkS5 := run code jumpTargets stops et2.i et2.S
sym_walk wkS6 := run code jumpTargets stops (fin 5145).i (fin 5145).S
sym_walk wkS7 := run code jumpTargets stops (fin 5151).i (fin 5151).S
sym_walk wkS8 := run code jumpTargets stops (fin 5157).i (fin 5157).S

public section

theorem okS0_1 :
    edgeOk2 (srcσ wkS0.S1 [(689, (.word 2184))]) rp se 26 wkS0.S1
      [(8, 1192, 2208)] = true := by
  heavy_decide

theorem okS0_2 :
    edgeOk2 (srcσ wkS0.S1 []) rp ch 26 wkS0.S1
      [(8, 1192, 2208)] = true := by
  heavy_decide

theorem okS2_0 :
    edgeOk2 [] et1 snS2_0 26 wkS2.S0 [(8, 128, 296)] = true := by
  heavy_decide

theorem okS2_1 :
    edgeOk2 [] et1 snS2_1 26 wkS2.S1 [(8, 128, 680)] = true := by
  heavy_decide

theorem okS3_2 :
    edgeOk2 (srcσ wkS3.S2 [(253, (.reg .rax)), (254, (.reg .rcx)), (255, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 249) (.lit 160)) (.lit 160)))), (256, (.lit (.bin .sub .W64 (.bin .add .W64 (.var 252) (.lit 160)) (.lit 160))))]) pa l8 26 wkS3.S2
      [] = true := by
  heavy_decide

theorem okS4_0 :
    edgeOk2 (srcσ wkS4.S0 [(253, (.reg .rax)), (254, (.reg .rcx))]) l8 l8 28 wkS4.S0
      [(27, 0, 192)] = true := by
  heavy_decide

theorem okS5_0 :
    edgeOk2 (srcσ wkS5.S0 []) et2 (tl 0) 26 wkS5.S0
      [(8, 272, 1368)] = true := by
  heavy_decide

theorem okS6_0 :
    edgeOk2 (srcσ wkS6.S0 []) (fin 5145) (fin 5151) 26 wkS6.S0
      [] = true := by
  heavy_decide

theorem okS7_0 :
    edgeOk2 (srcσ wkS7.S0 []) (fin 5151) (fin 5157) 26 wkS7.S0
      [] = true := by
  heavy_decide

theorem okS8_0 :
    edgeOk2 (srcσ wkS8.S0 [(280, (.reg .rbx)), (1700, (.word 1808)), (1701, (.word 1816)), (1702, (.word 1824)), (1703, (.word 1880)), (1704, (.word 1888)), (1705, (.word 1896)), (1706, (.word 1904)), (1707, (.word 1856)), (1708, (.word 1864)), (1710, (.word 1912)), (1711, (.word 1920)), (1712, (.word 1928)), (1713, (.word 1984)), (1714, (.word 1992)), (1715, (.word 2000)), (1716, (.word 2008)), (1717, (.word 1960)), (1718, (.word 1968)), (1720, (.word 2016)), (1721, (.word 2024)), (1722, (.word 2032)), (1723, (.word 2088)), (1724, (.word 2096)), (1725, (.word 2104)), (1726, (.word 2112)), (1727, (.word 2064)), (1728, (.word 2072))]) (fin 5157) rl 26 wkS8.S0
      [] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.Q
