module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.RL.B.TagCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 0: the serial windows, the slots, the reduction and the frees

Per cut at directive `i`, the walk `w<i>_0` from `cutAt 0 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); the frees' walks `p<i>_0` between `Plain`
cuts (`plainOk`); the slots' walks' checks (`TagCuts`: `tiOk`, `winOk` and `lkOk`, `zOk` and `zLk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6662_0 := run code jumpTargets (stops 0) (cutAt 0 6662).i (cutAt 0 6662).S
sym_walk_shared w6686_0 := run code jumpTargets (stops 0) (cutAt 0 6686).i (cutAt 0 6686).S
sym_walk_shared w6692_0 := run code jumpTargets (stops 0) (cutAt 0 6692).i (cutAt 0 6692).S
sym_walk_shared w7107_0 := run code jumpTargets (stops 0) (cutAt 0 7107).i (cutAt 0 7107).S
sym_walk_shared w6632_0 := run code jumpTargets (stops 0) (cutAt 0 6632).i (cutAt 0 6632).S
sym_walk_shared w6658_0 := run code jumpTargets (stops 0) (cutAt 0 6658).i (cutAt 0 6658).S
sym_walk_shared w6744_0 := run code jumpTargets (stops 0) (cutAt 0 6744).i (cutAt 0 6744).S
sym_walk_shared w6760_0 := run code jumpTargets (stops 0) (cutAt 0 6760).i (cutAt 0 6760).S
sym_walk_shared w6765_0 := run code jumpTargets (stops 0) (cutAt 0 6765).i (cutAt 0 6765).S
sym_walk_shared w6928_0 := run code jumpTargets (stops 0) (cutAt 0 6928).i (cutAt 0 6928).S
sym_walk_shared w7025_0 := run code jumpTargets (stops 0) (cutAt 0 7025).i (cutAt 0 7025).S
sym_walk_shared w7035_0 := run code jumpTargets (stops 0) (cutAt 0 7035).i (cutAt 0 7035).S
sym_walk_shared w7050_0 := run code jumpTargets (stops 0) (cutAt 0 7050).i (cutAt 0 7050).S
sym_walk_shared w7062_0 := run code jumpTargets (stops 0) (cutAt 0 7062).i (cutAt 0 7062).S

theorem e6662_0 : walkOk 0 (cutAt 0 6662) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6662).i (cutAt 0 6662).S) = true := by
  rw [w6662_0]; decide +kernel

theorem e6686_0 : walkOk 0 (cutAt 0 6686) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6686).i (cutAt 0 6686).S) = true := by
  rw [w6686_0]; decide +kernel

theorem e6692_0 : walkOk 0 (cutAt 0 6692) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6692).i (cutAt 0 6692).S) = true := by
  rw [w6692_0]; decide +kernel

theorem e7107_0 : walkOk 0 (cutAt 0 7107) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7107).i (cutAt 0 7107).S) = true := by
  rw [w7107_0]; decide +kernel

theorem e6632_0 : walkOk 0 (cutAt 0 6632) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6632).i (cutAt 0 6632).S) = true := by
  rw [w6632_0]; decide +kernel

theorem e6658_0 : walkOk 0 (cutAt 0 6658) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6658).i (cutAt 0 6658).S) = true := by
  rw [w6658_0]; decide +kernel

theorem e6744_0 : walkOk 0 (cutAt 0 6744) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6744).i (cutAt 0 6744).S) = true := by
  rw [w6744_0]; decide +kernel

theorem e6760_0 : walkOk 0 (cutAt 0 6760) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6760).i (cutAt 0 6760).S) = true := by
  rw [w6760_0]; decide +kernel

theorem e6765_0 : walkOk 0 (cutAt 0 6765) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6765).i (cutAt 0 6765).S) = true := by
  rw [w6765_0]; decide +kernel

theorem e6928_0 : walkOk 0 (cutAt 0 6928) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6928).i (cutAt 0 6928).S) = true := by
  rw [w6928_0]; decide +kernel

theorem e7025_0 : walkOk 0 (cutAt 0 7025) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7025).i (cutAt 0 7025).S) = true := by
  rw [w7025_0]; decide +kernel

theorem e7035_0 : walkOk 0 (cutAt 0 7035) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7035).i (cutAt 0 7035).S) = true := by
  rw [w7035_0]; decide +kernel

theorem e7050_0 : walkOk 0 (cutAt 0 7050) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7050).i (cutAt 0 7050).S) = true := by
  rw [w7050_0]; decide +kernel

theorem e7062_0 : walkOk 0 (cutAt 0 7062) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7062).i (cutAt 0 7062).S) = true := by
  rw [w7062_0]; decide +kernel

theorem p7025_0 : plainOk 0 (cutAt 0 7025) (tgts 0) [7035] (run code jumpTargets (stops 0) (cutAt 0 7025).i (cutAt 0 7025).S) = true := by
  rw [w7025_0]; decide +kernel

theorem p7035_0 : plainOk 0 (cutAt 0 7035) (tgts 0) [7050] (run code jumpTargets (stops 0) (cutAt 0 7035).i (cutAt 0 7035).S) = true := by
  rw [w7035_0]; decide +kernel

theorem p7050_0 : plainOk 0 (cutAt 0 7050) (tgts 0) [7062] (run code jumpTargets (stops 0) (cutAt 0 7050).i (cutAt 0 7050).S) = true := by
  rw [w7050_0]; decide +kernel

theorem p7062_0 : plainOk 0 (cutAt 0 7062) (tgts 0) [(next 0).i] (run code jumpTargets (stops 0) (cutAt 0 7062).i (cutAt 0 7062).S) = true := by
  rw [w7062_0]; decide +kernel

theorem ti6632_0 : tiOk 0 (cutAt 0 6632) (run code jumpTargets (stops 0) (cutAt 0 6632).i (cutAt 0 6632).S) = true := by
  rw [w6632_0]; decide +kernel

theorem wo6658_0 : winOk (cutAt 0 6658) (tgts 0) [6765, 6744, 6760] (run code jumpTargets (stops 0) (cutAt 0 6658).i (cutAt 0 6658).S) = true := by
  rw [w6658_0]; decide +kernel

theorem lk6658_0 : lkOk 0 (cutAt 0 6658) (tgts 0) paSp (run code jumpTargets (stops 0) (cutAt 0 6658).i (cutAt 0 6658).S) = true := by
  rw [w6658_0]; decide +kernel

theorem zo6744_0 : zOk bWs zKeep zHs (cutAt 0 6744) [cutAt 0 6765, cutAt 0 6744, cutAt 0 6760] (run code jumpTargets (stops 0) (cutAt 0 6744).i (cutAt 0 6744).S) = true := by
  rw [w6744_0]; decide +kernel

theorem zl6744_0 : zLk bWs (cutAt 0 6744) (z4Sp 0) (run code jumpTargets (stops 0) (cutAt 0 6744).i (cutAt 0 6744).S) = true := by
  rw [w6744_0]; decide +kernel

theorem zo6760_0 : zOk bWs zKeep zHs (cutAt 0 6760) [cutAt 0 6765, cutAt 0 6760] (run code jumpTargets (stops 0) (cutAt 0 6760).i (cutAt 0 6760).S) = true := by
  rw [w6760_0]; decide +kernel

theorem zl6760_0 : zLk bWs (cutAt 0 6760) (z1Sp 0) (run code jumpTargets (stops 0) (cutAt 0 6760).i (cutAt 0 6760).S) = true := by
  rw [w6760_0]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
