module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the last round's fold

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), per tree `t`, from `ft t` to the next tree's `ft`, `rl` or `ch` (`stopsF`).
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wFt_0 := run code jumpTargets stopsF (ft 0).i (ft 0).S
sym_walk wLg_0 := run code jumpTargets stopsF (lg 0).i (lg 0).S
sym_walk wAl_0 := run code jumpTargets stopsF (al 0).i (al 0).S
sym_walk wJ613_0 := run code jumpTargets stopsF (j613 0).i (j613 0).S
sym_walk wH1_0 := run code jumpTargets stopsF (h1 0).i (h1 0).S
sym_walk wB1_0 := run code jumpTargets stopsF (b1 0).i (b1 0).S
sym_walk wPm_0 := run code jumpTargets stopsF (pm 0).i (pm 0).S
sym_walk wBk_0 := run code jumpTargets stopsF (bk 0).i (bk 0).S
sym_walk wH2_0 := run code jumpTargets stopsF (h2 0).i (h2 0).S
sym_walk wB2_0 := run code jumpTargets stopsF (b2 0).i (b2 0).S
sym_walk wGr5590_0 := run code jumpTargets stopsF (gr 0 5590).i (gr 0 5590).S
sym_walk wGa_0 := run code jumpTargets stopsF (ga 0).i (ga 0).S
sym_walk wGr5595_0 := run code jumpTargets stopsF (gr 0 5595).i (gr 0 5595).S
sym_walk wSt_0 := run code jumpTargets stopsF (st 0).i (st 0).S
sym_walk wJn_0 := run code jumpTargets stopsF (jn 0).i (jn 0).S
sym_walk wSr5658_0 := run code jumpTargets stopsF (sr 0 5658).i (sr 0 5658).S
sym_walk wSr5897_0 := run code jumpTargets stopsF (sr 0 5897).i (sr 0 5897).S
sym_walk_shared wVt_0 := run code jumpTargets stopsF (vt 0).i (vt 0).S
sym_walk wFr1_0 := run code jumpTargets stopsF (fr1 0).i (fr1 0).S
sym_walk wFr2_0 := run code jumpTargets stopsF (fr2 0).i (fr2 0).S

sym_walk wFt_1 := run code jumpTargets stopsF (ft 1).i (ft 1).S
sym_walk wLg_1 := run code jumpTargets stopsF (lg 1).i (lg 1).S
sym_walk wAl_1 := run code jumpTargets stopsF (al 1).i (al 1).S
sym_walk wJ613_1 := run code jumpTargets stopsF (j613 1).i (j613 1).S
sym_walk wH1_1 := run code jumpTargets stopsF (h1 1).i (h1 1).S
sym_walk wB1_1 := run code jumpTargets stopsF (b1 1).i (b1 1).S
sym_walk wPm_1 := run code jumpTargets stopsF (pm 1).i (pm 1).S
sym_walk wBk_1 := run code jumpTargets stopsF (bk 1).i (bk 1).S
sym_walk wH2_1 := run code jumpTargets stopsF (h2 1).i (h2 1).S
sym_walk wB2_1 := run code jumpTargets stopsF (b2 1).i (b2 1).S
sym_walk wGr5590_1 := run code jumpTargets stopsF (gr 1 5590).i (gr 1 5590).S
sym_walk wGa_1 := run code jumpTargets stopsF (ga 1).i (ga 1).S
sym_walk wGr5595_1 := run code jumpTargets stopsF (gr 1 5595).i (gr 1 5595).S
sym_walk wSt_1 := run code jumpTargets stopsF (st 1).i (st 1).S
sym_walk wJn_1 := run code jumpTargets stopsF (jn 1).i (jn 1).S
sym_walk wSr5658_1 := run code jumpTargets stopsF (sr 1 5658).i (sr 1 5658).S
sym_walk wSr5897_1 := run code jumpTargets stopsF (sr 1 5897).i (sr 1 5897).S
sym_walk_shared wVt_1 := run code jumpTargets stopsF (vt 1).i (vt 1).S
sym_walk wFr1_1 := run code jumpTargets stopsF (fr1 1).i (fr1 1).S
sym_walk wFr2_1 := run code jumpTargets stopsF (fr2 1).i (fr2 1).S

sym_walk wFt_2 := run code jumpTargets stopsF (ft 2).i (ft 2).S
sym_walk wLg_2 := run code jumpTargets stopsF (lg 2).i (lg 2).S
sym_walk wAl_2 := run code jumpTargets stopsF (al 2).i (al 2).S
sym_walk wJ613_2 := run code jumpTargets stopsF (j613 2).i (j613 2).S
sym_walk wH1_2 := run code jumpTargets stopsF (h1 2).i (h1 2).S
sym_walk wB1_2 := run code jumpTargets stopsF (b1 2).i (b1 2).S
sym_walk wPm_2 := run code jumpTargets stopsF (pm 2).i (pm 2).S
sym_walk wBk_2 := run code jumpTargets stopsF (bk 2).i (bk 2).S
sym_walk wH2_2 := run code jumpTargets stopsF (h2 2).i (h2 2).S
sym_walk wB2_2 := run code jumpTargets stopsF (b2 2).i (b2 2).S
sym_walk wGr5590_2 := run code jumpTargets stopsF (gr 2 5590).i (gr 2 5590).S
sym_walk wGa_2 := run code jumpTargets stopsF (ga 2).i (ga 2).S
sym_walk wGr5595_2 := run code jumpTargets stopsF (gr 2 5595).i (gr 2 5595).S
sym_walk wSt_2 := run code jumpTargets stopsF (st 2).i (st 2).S
sym_walk wJn_2 := run code jumpTargets stopsF (jn 2).i (jn 2).S
sym_walk wSr5658_2 := run code jumpTargets stopsF (sr 2 5658).i (sr 2 5658).S
sym_walk wSr5897_2 := run code jumpTargets stopsF (sr 2 5897).i (sr 2 5897).S
sym_walk_shared wVt_2 := run code jumpTargets stopsF (vt 2).i (vt 2).S
sym_walk wFr1_2 := run code jumpTargets stopsF (fr1 2).i (fr1 2).S
sym_walk wFr2_2 := run code jumpTargets stopsF (fr2 2).i (fr2 2).S

end

end ProverAsm.Bus.X64.Products.RL
