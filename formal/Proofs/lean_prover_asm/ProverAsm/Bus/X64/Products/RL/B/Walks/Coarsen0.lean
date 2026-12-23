module

public import ProverAsm.Bus.X64.Products.RL.B.WinOk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.WinOk
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 0: the block and the two inlined `coarsen`s

Per cut at directive `i`, the walk `w<i>_0` from `cutAt 0 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); `p<i>`: the allocations' walks pass
`plainOk`; `v<i>`, `l<i>`: the `coarsen`s' walks into and out of windows pass `winOk`, and give
the loops' cuts what `lkS` names (`lkOk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6371_0 := run code jumpTargets (stops 0) (cutAt 0 6371).i (cutAt 0 6371).S
sym_walk_shared w6394_0 := run code jumpTargets (stops 0) (cutAt 0 6394).i (cutAt 0 6394).S
sym_walk_shared w6399_0 := run code jumpTargets (stops 0) (cutAt 0 6399).i (cutAt 0 6399).S
sym_walk_shared w6413_0 := run code jumpTargets (stops 0) (cutAt 0 6413).i (cutAt 0 6413).S
sym_walk_shared w6416_0 := run code jumpTargets (stops 0) (cutAt 0 6416).i (cutAt 0 6416).S
sym_walk_shared w6427_0 := run code jumpTargets (stops 0) (cutAt 0 6427).i (cutAt 0 6427).S
sym_walk_shared w6431_0 := run code jumpTargets (stops 0) (cutAt 0 6431).i (cutAt 0 6431).S
sym_walk_shared w6433_0 := run code jumpTargets (stops 0) (cutAt 0 6433).i (cutAt 0 6433).S
sym_walk_shared w6438_0 := run code jumpTargets (stops 0) (cutAt 0 6438).i (cutAt 0 6438).S
sym_walk_shared w6441_0 := run code jumpTargets (stops 0) (cutAt 0 6441).i (cutAt 0 6441).S
sym_walk_shared w6453_0 := run code jumpTargets (stops 0) (cutAt 0 6453).i (cutAt 0 6453).S
sym_walk_shared w6475_0 := run code jumpTargets (stops 0) (cutAt 0 6475).i (cutAt 0 6475).S
sym_walk_shared w6476_0 := run code jumpTargets (stops 0) (cutAt 0 6476).i (cutAt 0 6476).S
sym_walk_shared w6480_0 := run code jumpTargets (stops 0) (cutAt 0 6480).i (cutAt 0 6480).S
sym_walk_shared w6486_0 := run code jumpTargets (stops 0) (cutAt 0 6486).i (cutAt 0 6486).S
sym_walk_shared w6498_0 := run code jumpTargets (stops 0) (cutAt 0 6498).i (cutAt 0 6498).S
sym_walk_shared w6504_0 := run code jumpTargets (stops 0) (cutAt 0 6504).i (cutAt 0 6504).S
sym_walk_shared w6507_0 := run code jumpTargets (stops 0) (cutAt 0 6507).i (cutAt 0 6507).S
sym_walk_shared w6518_0 := run code jumpTargets (stops 0) (cutAt 0 6518).i (cutAt 0 6518).S
sym_walk_shared w6522_0 := run code jumpTargets (stops 0) (cutAt 0 6522).i (cutAt 0 6522).S
sym_walk_shared w6524_0 := run code jumpTargets (stops 0) (cutAt 0 6524).i (cutAt 0 6524).S
sym_walk_shared w6529_0 := run code jumpTargets (stops 0) (cutAt 0 6529).i (cutAt 0 6529).S
sym_walk_shared w6532_0 := run code jumpTargets (stops 0) (cutAt 0 6532).i (cutAt 0 6532).S
sym_walk_shared w6544_0 := run code jumpTargets (stops 0) (cutAt 0 6544).i (cutAt 0 6544).S
sym_walk_shared w6566_0 := run code jumpTargets (stops 0) (cutAt 0 6566).i (cutAt 0 6566).S
sym_walk_shared w6567_0 := run code jumpTargets (stops 0) (cutAt 0 6567).i (cutAt 0 6567).S
sym_walk_shared w6571_0 := run code jumpTargets (stops 0) (cutAt 0 6571).i (cutAt 0 6571).S
sym_walk_shared w6577_0 := run code jumpTargets (stops 0) (cutAt 0 6577).i (cutAt 0 6577).S
sym_walk_shared w6589_0 := run code jumpTargets (stops 0) (cutAt 0 6589).i (cutAt 0 6589).S

theorem e6371_0 : walkOk 0 (cutAt 0 6371) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6371).i (cutAt 0 6371).S) = true := by
  rw [w6371_0]; decide +kernel

theorem e6394_0 : walkOk 0 (cutAt 0 6394) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6394).i (cutAt 0 6394).S) = true := by
  rw [w6394_0]; decide +kernel

theorem e6399_0 : walkOk 0 (cutAt 0 6399) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6399).i (cutAt 0 6399).S) = true := by
  rw [w6399_0]; decide +kernel

theorem e6413_0 : walkOk 0 (cutAt 0 6413) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6413).i (cutAt 0 6413).S) = true := by
  rw [w6413_0]; decide +kernel

theorem e6416_0 : walkOk 0 (cutAt 0 6416) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6416).i (cutAt 0 6416).S) = true := by
  rw [w6416_0]; decide +kernel

theorem e6427_0 : walkOk 0 (cutAt 0 6427) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6427).i (cutAt 0 6427).S) = true := by
  rw [w6427_0]; decide +kernel

theorem e6431_0 : walkOk 0 (cutAt 0 6431) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6431).i (cutAt 0 6431).S) = true := by
  rw [w6431_0]; decide +kernel

theorem e6433_0 : walkOk 0 (cutAt 0 6433) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6433).i (cutAt 0 6433).S) = true := by
  rw [w6433_0]; decide +kernel

theorem e6438_0 : walkOk 0 (cutAt 0 6438) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6438).i (cutAt 0 6438).S) = true := by
  rw [w6438_0]; decide +kernel

theorem e6441_0 : walkOk 0 (cutAt 0 6441) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6441).i (cutAt 0 6441).S) = true := by
  rw [w6441_0]; decide +kernel

theorem e6453_0 : walkOk 0 (cutAt 0 6453) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6453).i (cutAt 0 6453).S) = true := by
  rw [w6453_0]; decide +kernel

theorem e6475_0 : walkOk 0 (cutAt 0 6475) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6475).i (cutAt 0 6475).S) = true := by
  rw [w6475_0]; decide +kernel

theorem e6476_0 : walkOk 0 (cutAt 0 6476) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6476).i (cutAt 0 6476).S) = true := by
  rw [w6476_0]; decide +kernel

theorem e6480_0 : walkOk 0 (cutAt 0 6480) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6480).i (cutAt 0 6480).S) = true := by
  rw [w6480_0]; decide +kernel

theorem e6486_0 : walkOk 0 (cutAt 0 6486) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6486).i (cutAt 0 6486).S) = true := by
  rw [w6486_0]; decide +kernel

theorem e6498_0 : walkOk 0 (cutAt 0 6498) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6498).i (cutAt 0 6498).S) = true := by
  rw [w6498_0]; decide +kernel

theorem e6504_0 : walkOk 0 (cutAt 0 6504) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6504).i (cutAt 0 6504).S) = true := by
  rw [w6504_0]; decide +kernel

theorem e6507_0 : walkOk 0 (cutAt 0 6507) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6507).i (cutAt 0 6507).S) = true := by
  rw [w6507_0]; decide +kernel

theorem e6518_0 : walkOk 0 (cutAt 0 6518) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6518).i (cutAt 0 6518).S) = true := by
  rw [w6518_0]; decide +kernel

theorem e6522_0 : walkOk 0 (cutAt 0 6522) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6522).i (cutAt 0 6522).S) = true := by
  rw [w6522_0]; decide +kernel

theorem e6524_0 : walkOk 0 (cutAt 0 6524) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6524).i (cutAt 0 6524).S) = true := by
  rw [w6524_0]; decide +kernel

theorem e6529_0 : walkOk 0 (cutAt 0 6529) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6529).i (cutAt 0 6529).S) = true := by
  rw [w6529_0]; decide +kernel

theorem e6532_0 : walkOk 0 (cutAt 0 6532) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6532).i (cutAt 0 6532).S) = true := by
  rw [w6532_0]; decide +kernel

theorem e6544_0 : walkOk 0 (cutAt 0 6544) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6544).i (cutAt 0 6544).S) = true := by
  rw [w6544_0]; decide +kernel

theorem e6566_0 : walkOk 0 (cutAt 0 6566) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6566).i (cutAt 0 6566).S) = true := by
  rw [w6566_0]; decide +kernel

theorem e6567_0 : walkOk 0 (cutAt 0 6567) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6567).i (cutAt 0 6567).S) = true := by
  rw [w6567_0]; decide +kernel

theorem e6571_0 : walkOk 0 (cutAt 0 6571) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6571).i (cutAt 0 6571).S) = true := by
  rw [w6571_0]; decide +kernel

theorem e6577_0 : walkOk 0 (cutAt 0 6577) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6577).i (cutAt 0 6577).S) = true := by
  rw [w6577_0]; decide +kernel

theorem e6589_0 : walkOk 0 (cutAt 0 6589) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6589).i (cutAt 0 6589).S) = true := by
  rw [w6589_0]; decide +kernel

theorem p6371_0 : plainOk 0 (cutAt 0 6371) (tgts 0) [6394, 6399] (run code jumpTargets (stops 0) (cutAt 0 6371).i (cutAt 0 6371).S) = true := by
  rw [w6371_0]; decide +kernel

theorem p6476_0 : plainOk 0 (cutAt 0 6476) (tgts 0) [6480] (run code jumpTargets (stops 0) (cutAt 0 6476).i (cutAt 0 6476).S) = true := by
  rw [w6476_0]; decide +kernel

theorem p6567_0 : plainOk 0 (cutAt 0 6567) (tgts 0) [6571] (run code jumpTargets (stops 0) (cutAt 0 6567).i (cutAt 0 6567).S) = true := by
  rw [w6567_0]; decide +kernel

theorem p6427_0 : plainOk 0 (cutAt 0 6427) (tgts 0) [6431] (run code jumpTargets (stops 0) (cutAt 0 6427).i (cutAt 0 6427).S) = true := by
  rw [w6427_0]; decide +kernel

theorem p6453_0 : plainOk 0 (cutAt 0 6453) (tgts 0) [6475, 6476] (run code jumpTargets (stops 0) (cutAt 0 6453).i (cutAt 0 6453).S) = true := by
  rw [w6453_0]; decide +kernel

theorem p6475_0 : plainOk 0 (cutAt 0 6475) (tgts 0) [6480] (run code jumpTargets (stops 0) (cutAt 0 6475).i (cutAt 0 6475).S) = true := by
  rw [w6475_0]; decide +kernel

theorem p6518_0 : plainOk 0 (cutAt 0 6518) (tgts 0) [6522] (run code jumpTargets (stops 0) (cutAt 0 6518).i (cutAt 0 6518).S) = true := by
  rw [w6518_0]; decide +kernel

theorem p6544_0 : plainOk 0 (cutAt 0 6544) (tgts 0) [6566, 6567] (run code jumpTargets (stops 0) (cutAt 0 6544).i (cutAt 0 6544).S) = true := by
  rw [w6544_0]; decide +kernel

theorem p6566_0 : plainOk 0 (cutAt 0 6566) (tgts 0) [6571] (run code jumpTargets (stops 0) (cutAt 0 6566).i (cutAt 0 6566).S) = true := by
  rw [w6566_0]; decide +kernel

/-! ### The `coarsen`s' windows and loops: `winOk`, `lkOk` -/

theorem v6399_0 : winOk (cutAt 0 6399) (tgts 0) (wOuts 6399) (run code jumpTargets (stops 0) (cutAt 0 6399).i (cutAt 0 6399).S) = true := by
  rw [w6399_0]; decide +kernel

theorem v6413_0 : winOk (cutAt 0 6413) (tgts 0) (wOuts 6413) (run code jumpTargets (stops 0) (cutAt 0 6413).i (cutAt 0 6413).S) = true := by
  rw [w6413_0]; decide +kernel

theorem v6416_0 : winOk (cutAt 0 6416) (tgts 0) (wOuts 6416) (run code jumpTargets (stops 0) (cutAt 0 6416).i (cutAt 0 6416).S) = true := by
  rw [w6416_0]; decide +kernel

theorem v6431_0 : winOk (cutAt 0 6431) (tgts 0) (wOuts 6431) (run code jumpTargets (stops 0) (cutAt 0 6431).i (cutAt 0 6431).S) = true := by
  rw [w6431_0]; decide +kernel

theorem v6433_0 : winOk (cutAt 0 6433) (tgts 0) (wOuts 6433) (run code jumpTargets (stops 0) (cutAt 0 6433).i (cutAt 0 6433).S) = true := by
  rw [w6433_0]; decide +kernel

theorem v6438_0 : winOk (cutAt 0 6438) (tgts 0) (wOuts 6438) (run code jumpTargets (stops 0) (cutAt 0 6438).i (cutAt 0 6438).S) = true := by
  rw [w6438_0]; decide +kernel

theorem v6441_0 : winOk (cutAt 0 6441) (tgts 0) (wOuts 6441) (run code jumpTargets (stops 0) (cutAt 0 6441).i (cutAt 0 6441).S) = true := by
  rw [w6441_0]; decide +kernel

theorem v6480_0 : winOk (cutAt 0 6480) (tgts 0) (wOuts 6480) (run code jumpTargets (stops 0) (cutAt 0 6480).i (cutAt 0 6480).S) = true := by
  rw [w6480_0]; decide +kernel

theorem v6486_0 : winOk (cutAt 0 6486) (tgts 0) (wOuts 6486) (run code jumpTargets (stops 0) (cutAt 0 6486).i (cutAt 0 6486).S) = true := by
  rw [w6486_0]; decide +kernel

theorem v6498_0 : winOk (cutAt 0 6498) (tgts 0) (wOuts 6498) (run code jumpTargets (stops 0) (cutAt 0 6498).i (cutAt 0 6498).S) = true := by
  rw [w6498_0]; decide +kernel

theorem v6504_0 : winOk (cutAt 0 6504) (tgts 0) (wOuts 6504) (run code jumpTargets (stops 0) (cutAt 0 6504).i (cutAt 0 6504).S) = true := by
  rw [w6504_0]; decide +kernel

theorem v6507_0 : winOk (cutAt 0 6507) (tgts 0) (wOuts 6507) (run code jumpTargets (stops 0) (cutAt 0 6507).i (cutAt 0 6507).S) = true := by
  rw [w6507_0]; decide +kernel

theorem v6522_0 : winOk (cutAt 0 6522) (tgts 0) (wOuts 6522) (run code jumpTargets (stops 0) (cutAt 0 6522).i (cutAt 0 6522).S) = true := by
  rw [w6522_0]; decide +kernel

theorem v6524_0 : winOk (cutAt 0 6524) (tgts 0) (wOuts 6524) (run code jumpTargets (stops 0) (cutAt 0 6524).i (cutAt 0 6524).S) = true := by
  rw [w6524_0]; decide +kernel

theorem v6529_0 : winOk (cutAt 0 6529) (tgts 0) (wOuts 6529) (run code jumpTargets (stops 0) (cutAt 0 6529).i (cutAt 0 6529).S) = true := by
  rw [w6529_0]; decide +kernel

theorem v6532_0 : winOk (cutAt 0 6532) (tgts 0) (wOuts 6532) (run code jumpTargets (stops 0) (cutAt 0 6532).i (cutAt 0 6532).S) = true := by
  rw [w6532_0]; decide +kernel

theorem v6571_0 : winOk (cutAt 0 6571) (tgts 0) (wOuts 6571) (run code jumpTargets (stops 0) (cutAt 0 6571).i (cutAt 0 6571).S) = true := by
  rw [w6571_0]; decide +kernel

theorem v6577_0 : winOk (cutAt 0 6577) (tgts 0) (wOuts 6577) (run code jumpTargets (stops 0) (cutAt 0 6577).i (cutAt 0 6577).S) = true := by
  rw [w6577_0]; decide +kernel

theorem l6399_0 : lkOk 0 (cutAt 0 6399) (tgts 0) (lkS 0 6399) (run code jumpTargets (stops 0) (cutAt 0 6399).i (cutAt 0 6399).S) = true := by
  rw [w6399_0]; decide +kernel

theorem l6413_0 : lkOk 0 (cutAt 0 6413) (tgts 0) (lkS 0 6413) (run code jumpTargets (stops 0) (cutAt 0 6413).i (cutAt 0 6413).S) = true := by
  rw [w6413_0]; decide +kernel

theorem l6416_0 : lkOk 0 (cutAt 0 6416) (tgts 0) (lkS 0 6416) (run code jumpTargets (stops 0) (cutAt 0 6416).i (cutAt 0 6416).S) = true := by
  rw [w6416_0]; decide +kernel

theorem l6431_0 : lkOk 0 (cutAt 0 6431) (tgts 0) (lkS 0 6431) (run code jumpTargets (stops 0) (cutAt 0 6431).i (cutAt 0 6431).S) = true := by
  rw [w6431_0]; decide +kernel

theorem l6433_0 : lkOk 0 (cutAt 0 6433) (tgts 0) (lkS 0 6433) (run code jumpTargets (stops 0) (cutAt 0 6433).i (cutAt 0 6433).S) = true := by
  rw [w6433_0]; decide +kernel

theorem l6438_0 : lkOk 0 (cutAt 0 6438) (tgts 0) (lkS 0 6438) (run code jumpTargets (stops 0) (cutAt 0 6438).i (cutAt 0 6438).S) = true := by
  rw [w6438_0]; decide +kernel

theorem l6441_0 : lkOk 0 (cutAt 0 6441) (tgts 0) (lkS 0 6441) (run code jumpTargets (stops 0) (cutAt 0 6441).i (cutAt 0 6441).S) = true := by
  rw [w6441_0]; decide +kernel

theorem l6480_0 : lkOk 0 (cutAt 0 6480) (tgts 0) (lkS 0 6480) (run code jumpTargets (stops 0) (cutAt 0 6480).i (cutAt 0 6480).S) = true := by
  rw [w6480_0]; decide +kernel

theorem l6486_0 : lkOk 0 (cutAt 0 6486) (tgts 0) (lkS 0 6486) (run code jumpTargets (stops 0) (cutAt 0 6486).i (cutAt 0 6486).S) = true := by
  rw [w6486_0]; decide +kernel

theorem l6498_0 : lkOk 0 (cutAt 0 6498) (tgts 0) (lkS 0 6498) (run code jumpTargets (stops 0) (cutAt 0 6498).i (cutAt 0 6498).S) = true := by
  rw [w6498_0]; decide +kernel

theorem l6504_0 : lkOk 0 (cutAt 0 6504) (tgts 0) (lkS 0 6504) (run code jumpTargets (stops 0) (cutAt 0 6504).i (cutAt 0 6504).S) = true := by
  rw [w6504_0]; decide +kernel

theorem l6507_0 : lkOk 0 (cutAt 0 6507) (tgts 0) (lkS 0 6507) (run code jumpTargets (stops 0) (cutAt 0 6507).i (cutAt 0 6507).S) = true := by
  rw [w6507_0]; decide +kernel

theorem l6522_0 : lkOk 0 (cutAt 0 6522) (tgts 0) (lkS 0 6522) (run code jumpTargets (stops 0) (cutAt 0 6522).i (cutAt 0 6522).S) = true := by
  rw [w6522_0]; decide +kernel

theorem l6524_0 : lkOk 0 (cutAt 0 6524) (tgts 0) (lkS 0 6524) (run code jumpTargets (stops 0) (cutAt 0 6524).i (cutAt 0 6524).S) = true := by
  rw [w6524_0]; decide +kernel

theorem l6529_0 : lkOk 0 (cutAt 0 6529) (tgts 0) (lkS 0 6529) (run code jumpTargets (stops 0) (cutAt 0 6529).i (cutAt 0 6529).S) = true := by
  rw [w6529_0]; decide +kernel

theorem l6532_0 : lkOk 0 (cutAt 0 6532) (tgts 0) (lkS 0 6532) (run code jumpTargets (stops 0) (cutAt 0 6532).i (cutAt 0 6532).S) = true := by
  rw [w6532_0]; decide +kernel

theorem l6571_0 : lkOk 0 (cutAt 0 6571) (tgts 0) (lkS 0 6571) (run code jumpTargets (stops 0) (cutAt 0 6571).i (cutAt 0 6571).S) = true := by
  rw [w6571_0]; decide +kernel

theorem l6577_0 : lkOk 0 (cutAt 0 6577) (tgts 0) (lkS 0 6577) (run code jumpTargets (stops 0) (cutAt 0 6577).i (cutAt 0 6577).S) = true := by
  rw [w6577_0]; decide +kernel

theorem l6427_0 : lkOk 0 (cutAt 0 6427) (tgts 0) (lkS 0 6427) (run code jumpTargets (stops 0) (cutAt 0 6427).i (cutAt 0 6427).S) = true := by
  rw [w6427_0]; decide +kernel

theorem l6453_0 : lkOk 0 (cutAt 0 6453) (tgts 0) (lkS 0 6453) (run code jumpTargets (stops 0) (cutAt 0 6453).i (cutAt 0 6453).S) = true := by
  rw [w6453_0]; decide +kernel

theorem l6475_0 : lkOk 0 (cutAt 0 6475) (tgts 0) (lkS 0 6475) (run code jumpTargets (stops 0) (cutAt 0 6475).i (cutAt 0 6475).S) = true := by
  rw [w6475_0]; decide +kernel

theorem l6476_0 : lkOk 0 (cutAt 0 6476) (tgts 0) (lkS 0 6476) (run code jumpTargets (stops 0) (cutAt 0 6476).i (cutAt 0 6476).S) = true := by
  rw [w6476_0]; decide +kernel

theorem l6518_0 : lkOk 0 (cutAt 0 6518) (tgts 0) (lkS 0 6518) (run code jumpTargets (stops 0) (cutAt 0 6518).i (cutAt 0 6518).S) = true := by
  rw [w6518_0]; decide +kernel

theorem l6544_0 : lkOk 0 (cutAt 0 6544) (tgts 0) (lkS 0 6544) (run code jumpTargets (stops 0) (cutAt 0 6544).i (cutAt 0 6544).S) = true := by
  rw [w6544_0]; decide +kernel

theorem l6566_0 : lkOk 0 (cutAt 0 6566) (tgts 0) (lkS 0 6566) (run code jumpTargets (stops 0) (cutAt 0 6566).i (cutAt 0 6566).S) = true := by
  rw [w6566_0]; decide +kernel

theorem l6567_0 : lkOk 0 (cutAt 0 6567) (tgts 0) (lkS 0 6567) (run code jumpTargets (stops 0) (cutAt 0 6567).i (cutAt 0 6567).S) = true := by
  rw [w6567_0]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
