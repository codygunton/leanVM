module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.RL.B.TagCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 2: the serial windows, the slots, the reduction and the frees

Per cut at directive `i`, the walk `w<i>_2` from `cutAt 2 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); the frees' walks `p<i>_2` between `Plain`
cuts (`plainOk`); the slots' walks' checks (`TagCuts`: `tiOk`, `winOk` and `lkOk`, `zOk` and `zLk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6662_2 := run code jumpTargets (stops 2) (cutAt 2 6662).i (cutAt 2 6662).S
sym_walk_shared w6686_2 := run code jumpTargets (stops 2) (cutAt 2 6686).i (cutAt 2 6686).S
sym_walk_shared w6692_2 := run code jumpTargets (stops 2) (cutAt 2 6692).i (cutAt 2 6692).S
sym_walk_shared w7107_2 := run code jumpTargets (stops 2) (cutAt 2 7107).i (cutAt 2 7107).S
sym_walk_shared w6632_2 := run code jumpTargets (stops 2) (cutAt 2 6632).i (cutAt 2 6632).S
sym_walk_shared w6658_2 := run code jumpTargets (stops 2) (cutAt 2 6658).i (cutAt 2 6658).S
sym_walk_shared w6744_2 := run code jumpTargets (stops 2) (cutAt 2 6744).i (cutAt 2 6744).S
sym_walk_shared w6760_2 := run code jumpTargets (stops 2) (cutAt 2 6760).i (cutAt 2 6760).S
sym_walk_shared w6765_2 := run code jumpTargets (stops 2) (cutAt 2 6765).i (cutAt 2 6765).S
sym_walk_shared w6928_2 := run code jumpTargets (stops 2) (cutAt 2 6928).i (cutAt 2 6928).S
sym_walk_shared w7025_2 := run code jumpTargets (stops 2) (cutAt 2 7025).i (cutAt 2 7025).S
sym_walk_shared w7035_2 := run code jumpTargets (stops 2) (cutAt 2 7035).i (cutAt 2 7035).S
sym_walk_shared w7050_2 := run code jumpTargets (stops 2) (cutAt 2 7050).i (cutAt 2 7050).S
sym_walk_shared w7062_2 := run code jumpTargets (stops 2) (cutAt 2 7062).i (cutAt 2 7062).S

theorem e6662_2 : walkOk 2 (cutAt 2 6662) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6662).i (cutAt 2 6662).S) = true := by
  rw [w6662_2]; decide +kernel

theorem e6686_2 : walkOk 2 (cutAt 2 6686) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6686).i (cutAt 2 6686).S) = true := by
  rw [w6686_2]; decide +kernel

theorem e6692_2 : walkOk 2 (cutAt 2 6692) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6692).i (cutAt 2 6692).S) = true := by
  rw [w6692_2]; decide +kernel

theorem e7107_2 : walkOk 2 (cutAt 2 7107) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7107).i (cutAt 2 7107).S) = true := by
  rw [w7107_2]; decide +kernel

theorem e6632_2 : walkOk 2 (cutAt 2 6632) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6632).i (cutAt 2 6632).S) = true := by
  rw [w6632_2]; decide +kernel

theorem e6658_2 : walkOk 2 (cutAt 2 6658) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6658).i (cutAt 2 6658).S) = true := by
  rw [w6658_2]; decide +kernel

theorem e6744_2 : walkOk 2 (cutAt 2 6744) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6744).i (cutAt 2 6744).S) = true := by
  rw [w6744_2]; decide +kernel

theorem e6760_2 : walkOk 2 (cutAt 2 6760) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6760).i (cutAt 2 6760).S) = true := by
  rw [w6760_2]; decide +kernel

theorem e6765_2 : walkOk 2 (cutAt 2 6765) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6765).i (cutAt 2 6765).S) = true := by
  rw [w6765_2]; decide +kernel

theorem e6928_2 : walkOk 2 (cutAt 2 6928) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6928).i (cutAt 2 6928).S) = true := by
  rw [w6928_2]; decide +kernel

theorem e7025_2 : walkOk 2 (cutAt 2 7025) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7025).i (cutAt 2 7025).S) = true := by
  rw [w7025_2]; decide +kernel

theorem e7035_2 : walkOk 2 (cutAt 2 7035) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7035).i (cutAt 2 7035).S) = true := by
  rw [w7035_2]; decide +kernel

theorem e7050_2 : walkOk 2 (cutAt 2 7050) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7050).i (cutAt 2 7050).S) = true := by
  rw [w7050_2]; decide +kernel

theorem e7062_2 : walkOk 2 (cutAt 2 7062) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7062).i (cutAt 2 7062).S) = true := by
  rw [w7062_2]; decide +kernel

theorem p7025_2 : plainOk 2 (cutAt 2 7025) (tgts 2) [7035] (run code jumpTargets (stops 2) (cutAt 2 7025).i (cutAt 2 7025).S) = true := by
  rw [w7025_2]; decide +kernel

theorem p7035_2 : plainOk 2 (cutAt 2 7035) (tgts 2) [7050] (run code jumpTargets (stops 2) (cutAt 2 7035).i (cutAt 2 7035).S) = true := by
  rw [w7035_2]; decide +kernel

theorem p7050_2 : plainOk 2 (cutAt 2 7050) (tgts 2) [7062] (run code jumpTargets (stops 2) (cutAt 2 7050).i (cutAt 2 7050).S) = true := by
  rw [w7050_2]; decide +kernel

theorem p7062_2 : plainOk 2 (cutAt 2 7062) (tgts 2) [(next 2).i] (run code jumpTargets (stops 2) (cutAt 2 7062).i (cutAt 2 7062).S) = true := by
  rw [w7062_2]; decide +kernel

theorem ti6632_2 : tiOk 2 (cutAt 2 6632) (run code jumpTargets (stops 2) (cutAt 2 6632).i (cutAt 2 6632).S) = true := by
  rw [w6632_2]; decide +kernel

theorem wo6658_2 : winOk (cutAt 2 6658) (tgts 2) [6765, 6744, 6760] (run code jumpTargets (stops 2) (cutAt 2 6658).i (cutAt 2 6658).S) = true := by
  rw [w6658_2]; decide +kernel

theorem lk6658_2 : lkOk 2 (cutAt 2 6658) (tgts 2) paSp (run code jumpTargets (stops 2) (cutAt 2 6658).i (cutAt 2 6658).S) = true := by
  rw [w6658_2]; decide +kernel

theorem zo6744_2 : zOk bWs zKeep zHs (cutAt 2 6744) [cutAt 2 6765, cutAt 2 6744, cutAt 2 6760] (run code jumpTargets (stops 2) (cutAt 2 6744).i (cutAt 2 6744).S) = true := by
  rw [w6744_2]; decide +kernel

theorem zl6744_2 : zLk bWs (cutAt 2 6744) (z4Sp 2) (run code jumpTargets (stops 2) (cutAt 2 6744).i (cutAt 2 6744).S) = true := by
  rw [w6744_2]; decide +kernel

theorem zo6760_2 : zOk bWs zKeep zHs (cutAt 2 6760) [cutAt 2 6765, cutAt 2 6760] (run code jumpTargets (stops 2) (cutAt 2 6760).i (cutAt 2 6760).S) = true := by
  rw [w6760_2]; decide +kernel

theorem zl6760_2 : zLk bWs (cutAt 2 6760) (z1Sp 2) (run code jumpTargets (stops 2) (cutAt 2 6760).i (cutAt 2 6760).S) = true := by
  rw [w6760_2]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
