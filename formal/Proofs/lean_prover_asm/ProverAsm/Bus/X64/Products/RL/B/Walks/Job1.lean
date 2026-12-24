module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.RL.B.TagCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 1: the serial windows, the slots, the reduction and the frees

Per cut at directive `i`, the walk `w<i>_1` from `cutAt 1 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); the frees' walks `p<i>_1` between `Plain`
cuts (`plainOk`); the slots' walks' checks (`TagCuts`: `tiOk`, `winOk` and `lkOk`, `zOk` and `zLk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6662_1 := run code jumpTargets (stops 1) (cutAt 1 6662).i (cutAt 1 6662).S
sym_walk_shared w6686_1 := run code jumpTargets (stops 1) (cutAt 1 6686).i (cutAt 1 6686).S
sym_walk_shared w6692_1 := run code jumpTargets (stops 1) (cutAt 1 6692).i (cutAt 1 6692).S
sym_walk_shared w7107_1 := run code jumpTargets (stops 1) (cutAt 1 7107).i (cutAt 1 7107).S
sym_walk_shared w6632_1 := run code jumpTargets (stops 1) (cutAt 1 6632).i (cutAt 1 6632).S
sym_walk_shared w6658_1 := run code jumpTargets (stops 1) (cutAt 1 6658).i (cutAt 1 6658).S
sym_walk_shared w6744_1 := run code jumpTargets (stops 1) (cutAt 1 6744).i (cutAt 1 6744).S
sym_walk_shared w6760_1 := run code jumpTargets (stops 1) (cutAt 1 6760).i (cutAt 1 6760).S
sym_walk_shared w6765_1 := run code jumpTargets (stops 1) (cutAt 1 6765).i (cutAt 1 6765).S
sym_walk_shared w6928_1 := run code jumpTargets (stops 1) (cutAt 1 6928).i (cutAt 1 6928).S
sym_walk_shared w7025_1 := run code jumpTargets (stops 1) (cutAt 1 7025).i (cutAt 1 7025).S
sym_walk_shared w7035_1 := run code jumpTargets (stops 1) (cutAt 1 7035).i (cutAt 1 7035).S
sym_walk_shared w7050_1 := run code jumpTargets (stops 1) (cutAt 1 7050).i (cutAt 1 7050).S
sym_walk_shared w7062_1 := run code jumpTargets (stops 1) (cutAt 1 7062).i (cutAt 1 7062).S

theorem e6662_1 : walkOk 1 (cutAt 1 6662) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6662).i (cutAt 1 6662).S) = true := by
  rw [w6662_1]; decide +kernel

theorem e6686_1 : walkOk 1 (cutAt 1 6686) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6686).i (cutAt 1 6686).S) = true := by
  rw [w6686_1]; decide +kernel

theorem e6692_1 : walkOk 1 (cutAt 1 6692) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6692).i (cutAt 1 6692).S) = true := by
  rw [w6692_1]; decide +kernel

theorem e7107_1 : walkOk 1 (cutAt 1 7107) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7107).i (cutAt 1 7107).S) = true := by
  rw [w7107_1]; decide +kernel

theorem e6632_1 : walkOk 1 (cutAt 1 6632) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6632).i (cutAt 1 6632).S) = true := by
  rw [w6632_1]; decide +kernel

theorem e6658_1 : walkOk 1 (cutAt 1 6658) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6658).i (cutAt 1 6658).S) = true := by
  rw [w6658_1]; decide +kernel

theorem e6744_1 : walkOk 1 (cutAt 1 6744) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6744).i (cutAt 1 6744).S) = true := by
  rw [w6744_1]; decide +kernel

theorem e6760_1 : walkOk 1 (cutAt 1 6760) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6760).i (cutAt 1 6760).S) = true := by
  rw [w6760_1]; decide +kernel

theorem e6765_1 : walkOk 1 (cutAt 1 6765) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6765).i (cutAt 1 6765).S) = true := by
  rw [w6765_1]; decide +kernel

theorem e6928_1 : walkOk 1 (cutAt 1 6928) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6928).i (cutAt 1 6928).S) = true := by
  rw [w6928_1]; decide +kernel

theorem e7025_1 : walkOk 1 (cutAt 1 7025) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7025).i (cutAt 1 7025).S) = true := by
  rw [w7025_1]; decide +kernel

theorem e7035_1 : walkOk 1 (cutAt 1 7035) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7035).i (cutAt 1 7035).S) = true := by
  rw [w7035_1]; decide +kernel

theorem e7050_1 : walkOk 1 (cutAt 1 7050) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7050).i (cutAt 1 7050).S) = true := by
  rw [w7050_1]; decide +kernel

theorem e7062_1 : walkOk 1 (cutAt 1 7062) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7062).i (cutAt 1 7062).S) = true := by
  rw [w7062_1]; decide +kernel

theorem p7025_1 : plainOk 1 (cutAt 1 7025) (tgts 1) [7035] (run code jumpTargets (stops 1) (cutAt 1 7025).i (cutAt 1 7025).S) = true := by
  rw [w7025_1]; decide +kernel

theorem p7035_1 : plainOk 1 (cutAt 1 7035) (tgts 1) [7050] (run code jumpTargets (stops 1) (cutAt 1 7035).i (cutAt 1 7035).S) = true := by
  rw [w7035_1]; decide +kernel

theorem p7050_1 : plainOk 1 (cutAt 1 7050) (tgts 1) [7062] (run code jumpTargets (stops 1) (cutAt 1 7050).i (cutAt 1 7050).S) = true := by
  rw [w7050_1]; decide +kernel

theorem p7062_1 : plainOk 1 (cutAt 1 7062) (tgts 1) [(next 1).i] (run code jumpTargets (stops 1) (cutAt 1 7062).i (cutAt 1 7062).S) = true := by
  rw [w7062_1]; decide +kernel

theorem ti6632_1 : tiOk 1 (cutAt 1 6632) (run code jumpTargets (stops 1) (cutAt 1 6632).i (cutAt 1 6632).S) = true := by
  rw [w6632_1]; decide +kernel

theorem wo6658_1 : winOk (cutAt 1 6658) (tgts 1) [6765, 6744, 6760] (run code jumpTargets (stops 1) (cutAt 1 6658).i (cutAt 1 6658).S) = true := by
  rw [w6658_1]; decide +kernel

theorem lk6658_1 : lkOk 1 (cutAt 1 6658) (tgts 1) paSp (run code jumpTargets (stops 1) (cutAt 1 6658).i (cutAt 1 6658).S) = true := by
  rw [w6658_1]; decide +kernel

theorem zo6744_1 : zOk bWs zKeep zHs (cutAt 1 6744) [cutAt 1 6765, cutAt 1 6744, cutAt 1 6760] (run code jumpTargets (stops 1) (cutAt 1 6744).i (cutAt 1 6744).S) = true := by
  rw [w6744_1]; decide +kernel

theorem zl6744_1 : zLk bWs (cutAt 1 6744) (z4Sp 1) (run code jumpTargets (stops 1) (cutAt 1 6744).i (cutAt 1 6744).S) = true := by
  rw [w6744_1]; decide +kernel

theorem zo6760_1 : zOk bWs zKeep zHs (cutAt 1 6760) [cutAt 1 6765, cutAt 1 6760] (run code jumpTargets (stops 1) (cutAt 1 6760).i (cutAt 1 6760).S) = true := by
  rw [w6760_1]; decide +kernel

theorem zl6760_1 : zLk bWs (cutAt 1 6760) (z1Sp 1) (run code jumpTargets (stops 1) (cutAt 1 6760).i (cutAt 1 6760).S) = true := by
  rw [w6760_1]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
