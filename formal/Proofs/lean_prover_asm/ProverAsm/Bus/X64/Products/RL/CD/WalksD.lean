module

public import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s vertical message, part d's walks and edges

The walks from part d's cuts (`CD.Cuts`, `stopsCD`), the chunks' `Vec` and the three `coarsen`s,
up to part e's entry `ve`, each leaf at a cut checked: `edgeOk2` under the ghosts the leaf gives
the next cut (`srcσ`), or `callOk2` at `__rust_alloc` and `__rust_realloc` (RAX) and at `coarsen`
(its result at 1344, the range `[1344, 1368)`). Leaves at a panic are not checked.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wd0 := run code jumpTargets stopsCD d0.i d0.S

end

public section

theorem wd0_0 : edgeOk2 (srcσ wd0.S0 gsCc) d0 cc0 25 wd0.S0 lims = true := by heavy_decide

theorem wd0_2 : callOk2 (srcσ wd0.S2 gsAl) [(.rax, 1320)] [] d0 (chA 3) 25 wd0.S2 lims [] [] = true := by heavy_decide

theorem wd0_4 : callOk2 (srcσ wd0.S4 gsAl) [(.rax, 1320)] [] d0 (chA 2) 25 wd0.S4 lims [] [] = true := by heavy_decide

theorem wd0_6 : callOk2 (srcσ wd0.S6 gsAl) [(.rax, 1320)] [] d0 (chA 1) 25 wd0.S6 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wchA1 := run code jumpTargets stopsCD (chA 1).i (chA 1).S

end

public section

theorem wchA1_1 : edgeOk2 (srcσ wchA1.S0 []) (chA 1) (chB 1) 25 wchA1.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchB1 := run code jumpTargets stopsCD (chB 1).i (chB 1).S

end

public section

theorem wchB1_0 : edgeOk2 (srcσ wchB1.S0 gsLp) (chB 1) (chL 1) 25 wchB1.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchL1 := run code jumpTargets stopsCD (chL 1).i (chL 1).S

end

public section

theorem wchL1_0 : edgeOk2 (srcσ wchL1.S0 gsLp) (chL 1) (chL 1) 25 wchL1.S0 lims = true := by heavy_decide

theorem wchL1_3 : callOk2 (srcσ wchL1.S3 gsGr) [(.rax, 1328)] [] (chL 1) (chG 1) 25 wchL1.S3 lims [] [] = true := by heavy_decide

theorem wchL1_5 : callOk2 (srcσ wchL1.S5 gsGr) [(.rax, 1328)] [] (chL 1) (chG 1) 25 wchL1.S5 lims [] [] = true := by heavy_decide

theorem wchL1_6 : edgeOk2 (srcσ wchL1.S6 gsCc) (chL 1) cc0 25 wchL1.S6 lims = true := by heavy_decide

theorem wchL1_7 : edgeOk2 (srcσ wchL1.S7 gsLp) (chL 1) (chL 3) 25 wchL1.S7 lims = true := by heavy_decide

theorem wchL1_10 : callOk2 (srcσ wchL1.S10 gsGr) [(.rax, 1328)] [] (chL 1) (chG 3) 25 wchL1.S10 lims [] [] = true := by heavy_decide

theorem wchL1_12 : callOk2 (srcσ wchL1.S12 gsGr) [(.rax, 1328)] [] (chL 1) (chG 3) 25 wchL1.S12 lims [] [] = true := by heavy_decide

theorem wchL1_13 : edgeOk2 (srcσ wchL1.S13 gsLp) (chL 1) (chL 2) 25 wchL1.S13 lims = true := by heavy_decide

theorem wchL1_16 : callOk2 (srcσ wchL1.S16 gsGr) [(.rax, 1328)] [] (chL 1) (chG 2) 25 wchL1.S16 lims [] [] = true := by heavy_decide

theorem wchL1_18 : callOk2 (srcσ wchL1.S18 gsGr) [(.rax, 1328)] [] (chL 1) (chG 2) 25 wchL1.S18 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wchG1 := run code jumpTargets stopsCD (chG 1).i (chG 1).S

end

public section

theorem wchG1_0 : edgeOk2 (srcσ wchG1.S0 []) (chG 1) (chN 1) 25 wchG1.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchN1 := run code jumpTargets stopsCD (chN 1).i (chN 1).S

end

public section

theorem wchN1_0 : edgeOk2 (srcσ wchN1.S0 gsLp) (chN 1) (chL 1) 25 wchN1.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchA2 := run code jumpTargets stopsCD (chA 2).i (chA 2).S

end

public section

theorem wchA2_1 : edgeOk2 (srcσ wchA2.S0 []) (chA 2) (chB 2) 25 wchA2.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchB2 := run code jumpTargets stopsCD (chB 2).i (chB 2).S

end

public section

theorem wchB2_0 : edgeOk2 (srcσ wchB2.S0 gsLp) (chB 2) (chL 2) 25 wchB2.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchL2 := run code jumpTargets stopsCD (chL 2).i (chL 2).S

end

public section

theorem wchL2_0 : edgeOk2 (srcσ wchL2.S0 gsLp) (chL 2) (chL 2) 25 wchL2.S0 lims = true := by heavy_decide

theorem wchL2_3 : callOk2 (srcσ wchL2.S3 gsGr) [(.rax, 1328)] [] (chL 2) (chG 2) 25 wchL2.S3 lims [] [] = true := by heavy_decide

theorem wchL2_5 : callOk2 (srcσ wchL2.S5 gsGr) [(.rax, 1328)] [] (chL 2) (chG 2) 25 wchL2.S5 lims [] [] = true := by heavy_decide

theorem wchL2_6 : edgeOk2 (srcσ wchL2.S6 gsCc) (chL 2) cc0 25 wchL2.S6 lims = true := by heavy_decide

theorem wchL2_7 : edgeOk2 (srcσ wchL2.S7 gsLp) (chL 2) (chL 3) 25 wchL2.S7 lims = true := by heavy_decide

theorem wchL2_10 : callOk2 (srcσ wchL2.S10 gsGr) [(.rax, 1328)] [] (chL 2) (chG 3) 25 wchL2.S10 lims [] [] = true := by heavy_decide

theorem wchL2_12 : callOk2 (srcσ wchL2.S12 gsGr) [(.rax, 1328)] [] (chL 2) (chG 3) 25 wchL2.S12 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wchG2 := run code jumpTargets stopsCD (chG 2).i (chG 2).S

end

public section

theorem wchG2_0 : edgeOk2 (srcσ wchG2.S0 []) (chG 2) (chN 2) 25 wchG2.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchN2 := run code jumpTargets stopsCD (chN 2).i (chN 2).S

end

public section

theorem wchN2_0 : edgeOk2 (srcσ wchN2.S0 gsLp) (chN 2) (chL 2) 25 wchN2.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchA3 := run code jumpTargets stopsCD (chA 3).i (chA 3).S

end

public section

theorem wchA3_1 : edgeOk2 (srcσ wchA3.S0 []) (chA 3) (chB 3) 25 wchA3.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchB3 := run code jumpTargets stopsCD (chB 3).i (chB 3).S

end

public section

theorem wchB3_0 : edgeOk2 (srcσ wchB3.S0 gsLp) (chB 3) (chL 3) 25 wchB3.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchL3 := run code jumpTargets stopsCD (chL 3).i (chL 3).S

end

public section

theorem wchL3_0 : edgeOk2 (srcσ wchL3.S0 gsLp) (chL 3) (chL 3) 25 wchL3.S0 lims = true := by heavy_decide

theorem wchL3_3 : callOk2 (srcσ wchL3.S3 gsGr) [(.rax, 1328)] [] (chL 3) (chG 3) 25 wchL3.S3 lims [] [] = true := by heavy_decide

theorem wchL3_5 : callOk2 (srcσ wchL3.S5 gsGr) [(.rax, 1328)] [] (chL 3) (chG 3) 25 wchL3.S5 lims [] [] = true := by heavy_decide

theorem wchL3_6 : edgeOk2 (srcσ wchL3.S6 gsCc) (chL 3) cc0 25 wchL3.S6 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchG3 := run code jumpTargets stopsCD (chG 3).i (chG 3).S

end

public section

theorem wchG3_0 : edgeOk2 (srcσ wchG3.S0 []) (chG 3) (chN 3) 25 wchG3.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wchN3 := run code jumpTargets stopsCD (chN 3).i (chN 3).S

end

public section

theorem wchN3_0 : edgeOk2 (srcσ wchN3.S0 gsLp) (chN 3) (chL 3) 25 wchN3.S0 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wcc0 := run code jumpTargets stopsCD cc0.i cc0.S

end

public section

theorem wcc0_0 : callOk2 (srcσ wcc0.S0 gsCo) [] [(8, 1344, 1300), (8, 1352, 1301), (8, 1360, 1302)] cc0 co0 25 wcc0.S0 lims [(8, 1344, 1368)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wco0 := run code jumpTargets stopsCD co0.i co0.S

end

public section

theorem wco0_0 : callOk2 (srcσ wco0.S0 []) [] [(8, 1344, 1303), (8, 1352, 1304), (8, 1360, 1305)] co0 co1 25 wco0.S0 lims [(8, 1344, 1368)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wco1 := run code jumpTargets stopsCD co1.i co1.S

end

public section

theorem wco1_0 : callOk2 (srcσ wco1.S0 []) [] [(8, 1344, 1306), (8, 1352, 1307), (8, 1360, 1308)] co1 co2 25 wco1.S0 lims [(8, 1344, 1368)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wco2 := run code jumpTargets stopsCD co2.i co2.S

end

public section

theorem wco2_0 : edgeOk2 (srcσ wco2.S0 gsVe) co2 ve 25 wco2.S0 lims = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.CD
