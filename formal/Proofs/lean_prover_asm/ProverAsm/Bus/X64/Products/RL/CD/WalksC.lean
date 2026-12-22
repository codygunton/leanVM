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
# `gkr::prove_products_with`: `RL`'s vertical message, part c's walks and edges

The walks from part c's cuts (`CD.Cuts`, `stopsCD`), from the entry `c0` to the groups' blocks
of the three trees, each leaf at a cut checked: `edgeOk2` under the ghosts the leaf gives the next
cut (`srcσ`), or `callOk2` at `free` (no results; its own stops `cf0`, `cf1`, `cf2`) and
`posix_memalign` (EAX, the block at 672, its range `[672, 680)`). Leaves at a panic are not
checked.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wc0 := run code jumpTargets stopsCD c0.i c0.S

end

public section

theorem wc0_0 : edgeOk2 (srcσ wc0.S0 gs721) c0 h721 25 wc0.S0 lims = true := by heavy_decide

theorem wc0_1 : edgeOk2 (srcσ wc0.S1 gs721) c0 h721 25 wc0.S1 lims = true := by heavy_decide

theorem wc0_2 : edgeOk2 (srcσ wc0.S2 gs721) c0 h721 25 wc0.S2 lims = true := by heavy_decide

theorem wc0_3 : edgeOk2 (srcσ wc0.S3 gs721) c0 h721 25 wc0.S3 lims = true := by heavy_decide

theorem wc0_4 : edgeOk2 (srcσ wc0.S4 gs721) c0 h721 25 wc0.S4 lims = true := by heavy_decide

theorem wc0_5 : edgeOk2 (srcσ wc0.S5 gs721) c0 h721 25 wc0.S5 lims = true := by heavy_decide

theorem wc0_6 : edgeOk2 (srcσ wc0.S6 gs721) c0 h721 25 wc0.S6 lims = true := by heavy_decide

theorem wc0_7 : edgeOk2 (srcσ wc0.S7 gs721) c0 h721 25 wc0.S7 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wh721 := run code jumpTargets stopsCD h721.i h721.S

end

public section

theorem wh721_0 : edgeOk2 (srcσ wh721.S0 gsD0) h721 d0 25 wh721.S0 lims = true := by heavy_decide

theorem wh721_1 : edgeOk2 (srcσ wh721.S1 gsFr2) h721 fr2 25 wh721.S1 lims = true := by heavy_decide

theorem wh721_2 : edgeOk2 (srcσ wh721.S2 gsCf2) h721 cf2 25 wh721.S2 lims = true := by heavy_decide

theorem wh721_3 : edgeOk2 (srcσ wh721.S3 gsFr1) h721 fr1 25 wh721.S3 lims = true := by heavy_decide

theorem wh721_4 : edgeOk2 (srcσ wh721.S4 gsCf1) h721 cf1 25 wh721.S4 lims = true := by heavy_decide

theorem wh721_5 : edgeOk2 (srcσ wh721.S5 gsH) h721 fr0 25 wh721.S5 lims = true := by heavy_decide

theorem wh721_6 : edgeOk2 (srcσ wh721.S6 gsCf0) h721 cf0 25 wh721.S6 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wcf0 := run code jumpTargets stopsCD cf0.i cf0.S

end

public section

theorem wcf0_0 : callOk2 (srcσ wcf0.S0 gsH) [] [] cf0 fr0 25 wcf0.S0 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wfr0 := run code jumpTargets stopsCD fr0.i fr0.S

end

public section

theorem wfr0_1 : edgeOk2 (srcσ wfr0.S1 gsD0) fr0 d0 25 wfr0.S1 lims = true := by heavy_decide

theorem wfr0_2 : edgeOk2 (srcσ wfr0.S2 gsFr2) fr0 fr2 25 wfr0.S2 lims = true := by heavy_decide

theorem wfr0_3 : edgeOk2 (srcσ wfr0.S3 gsCf2) fr0 cf2 25 wfr0.S3 lims = true := by heavy_decide

theorem wfr0_4 : edgeOk2 (srcσ wfr0.S4 gsFr1) fr0 fr1 25 wfr0.S4 lims = true := by heavy_decide

theorem wfr0_5 : edgeOk2 (srcσ wfr0.S5 gsCf1) fr0 cf1 25 wfr0.S5 lims = true := by heavy_decide

theorem wfr0_6 : callOk2 (srcσ wfr0.S6 gsPm0) [(.rax, 1230)] [(8, 672, 1231)] fr0 pm0 25 wfr0.S6 lims [(8, 672, 680)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wpm0 := run code jumpTargets stopsCD pm0.i pm0.S

end

public section

theorem wpm0_2 : edgeOk2 (srcσ wpm0.S2 gsD0) pm0 d0 25 wpm0.S2 lims = true := by heavy_decide

theorem wpm0_3 : edgeOk2 (srcσ wpm0.S3 gsFr2) pm0 fr2 25 wpm0.S3 lims = true := by heavy_decide

theorem wpm0_4 : edgeOk2 (srcσ wpm0.S4 gsCf2) pm0 cf2 25 wpm0.S4 lims = true := by heavy_decide

theorem wpm0_5 : edgeOk2 (srcσ wpm0.S5 gsFr1) pm0 fr1 25 wpm0.S5 lims = true := by heavy_decide

theorem wpm0_6 : edgeOk2 (srcσ wpm0.S6 gsCf1) pm0 cf1 25 wpm0.S6 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wcf1 := run code jumpTargets stopsCD cf1.i cf1.S

end

public section

theorem wcf1_0 : callOk2 (srcσ wcf1.S0 gsFr1) [] [] cf1 fr1 25 wcf1.S0 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wfr1 := run code jumpTargets stopsCD fr1.i fr1.S

end

public section

theorem wfr1_1 : edgeOk2 (srcσ wfr1.S1 gsD0) fr1 d0 25 wfr1.S1 lims = true := by heavy_decide

theorem wfr1_2 : edgeOk2 (srcσ wfr1.S2 gsFr2) fr1 fr2 25 wfr1.S2 lims = true := by heavy_decide

theorem wfr1_3 : edgeOk2 (srcσ wfr1.S3 gsCf2) fr1 cf2 25 wfr1.S3 lims = true := by heavy_decide

theorem wfr1_4 : callOk2 (srcσ wfr1.S4 gsPm1) [(.rax, 1230)] [(8, 672, 1231)] fr1 pm1 25 wfr1.S4 lims [(8, 672, 680)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wpm1 := run code jumpTargets stopsCD pm1.i pm1.S

end

public section

theorem wpm1_2 : edgeOk2 (srcσ wpm1.S2 gsD0) pm1 d0 25 wpm1.S2 lims = true := by heavy_decide

theorem wpm1_3 : edgeOk2 (srcσ wpm1.S3 gsFr2) pm1 fr2 25 wpm1.S3 lims = true := by heavy_decide

theorem wpm1_4 : edgeOk2 (srcσ wpm1.S4 gsCf2) pm1 cf2 25 wpm1.S4 lims = true := by heavy_decide

end

@[expose] public section

sym_walk wcf2 := run code jumpTargets stopsCD cf2.i cf2.S

end

public section

theorem wcf2_0 : callOk2 (srcσ wcf2.S0 gsFr2) [] [] cf2 fr2 25 wcf2.S0 lims [] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wfr2 := run code jumpTargets stopsCD fr2.i fr2.S

end

public section

theorem wfr2_1 : edgeOk2 (srcσ wfr2.S1 gsD0) fr2 d0 25 wfr2.S1 lims = true := by heavy_decide

theorem wfr2_2 : callOk2 (srcσ wfr2.S2 gsPm2) [(.rax, 1230)] [(8, 672, 1231)] fr2 pm2 25 wfr2.S2 lims [(8, 672, 680)] [] = true := by heavy_decide

end

@[expose] public section

sym_walk wpm2 := run code jumpTargets stopsCD pm2.i pm2.S

end

public section

theorem wpm2_2 : edgeOk2 (srcσ wpm2.S2 gsD0) pm2 d0 25 wpm2.S2 lims = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.CD
