module

public import ProverAsm.Bus.X64.Products.RL.B.WinOk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.WinOk
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 1: the block and the two inlined `coarsen`s

Per cut at directive `i`, the walk `w<i>_1` from `cutAt 1 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); `p<i>`: the allocations' walks pass
`plainOk`; `v<i>`, `l<i>`: the `coarsen`s' walks into and out of windows pass `winOk`, and give
the loops' cuts what `lkS` names (`lkOk`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6371_1 := run code jumpTargets (stops 1) (cutAt 1 6371).i (cutAt 1 6371).S
sym_walk_shared w6394_1 := run code jumpTargets (stops 1) (cutAt 1 6394).i (cutAt 1 6394).S
sym_walk_shared w6399_1 := run code jumpTargets (stops 1) (cutAt 1 6399).i (cutAt 1 6399).S
sym_walk_shared w6413_1 := run code jumpTargets (stops 1) (cutAt 1 6413).i (cutAt 1 6413).S
sym_walk_shared w6416_1 := run code jumpTargets (stops 1) (cutAt 1 6416).i (cutAt 1 6416).S
sym_walk_shared w6427_1 := run code jumpTargets (stops 1) (cutAt 1 6427).i (cutAt 1 6427).S
sym_walk_shared w6431_1 := run code jumpTargets (stops 1) (cutAt 1 6431).i (cutAt 1 6431).S
sym_walk_shared w6433_1 := run code jumpTargets (stops 1) (cutAt 1 6433).i (cutAt 1 6433).S
sym_walk_shared w6438_1 := run code jumpTargets (stops 1) (cutAt 1 6438).i (cutAt 1 6438).S
sym_walk_shared w6441_1 := run code jumpTargets (stops 1) (cutAt 1 6441).i (cutAt 1 6441).S
sym_walk_shared w6453_1 := run code jumpTargets (stops 1) (cutAt 1 6453).i (cutAt 1 6453).S
sym_walk_shared w6475_1 := run code jumpTargets (stops 1) (cutAt 1 6475).i (cutAt 1 6475).S
sym_walk_shared w6476_1 := run code jumpTargets (stops 1) (cutAt 1 6476).i (cutAt 1 6476).S
sym_walk_shared w6480_1 := run code jumpTargets (stops 1) (cutAt 1 6480).i (cutAt 1 6480).S
sym_walk_shared w6486_1 := run code jumpTargets (stops 1) (cutAt 1 6486).i (cutAt 1 6486).S
sym_walk_shared w6498_1 := run code jumpTargets (stops 1) (cutAt 1 6498).i (cutAt 1 6498).S
sym_walk_shared w6504_1 := run code jumpTargets (stops 1) (cutAt 1 6504).i (cutAt 1 6504).S
sym_walk_shared w6507_1 := run code jumpTargets (stops 1) (cutAt 1 6507).i (cutAt 1 6507).S
sym_walk_shared w6518_1 := run code jumpTargets (stops 1) (cutAt 1 6518).i (cutAt 1 6518).S
sym_walk_shared w6522_1 := run code jumpTargets (stops 1) (cutAt 1 6522).i (cutAt 1 6522).S
sym_walk_shared w6524_1 := run code jumpTargets (stops 1) (cutAt 1 6524).i (cutAt 1 6524).S
sym_walk_shared w6529_1 := run code jumpTargets (stops 1) (cutAt 1 6529).i (cutAt 1 6529).S
sym_walk_shared w6532_1 := run code jumpTargets (stops 1) (cutAt 1 6532).i (cutAt 1 6532).S
sym_walk_shared w6544_1 := run code jumpTargets (stops 1) (cutAt 1 6544).i (cutAt 1 6544).S
sym_walk_shared w6566_1 := run code jumpTargets (stops 1) (cutAt 1 6566).i (cutAt 1 6566).S
sym_walk_shared w6567_1 := run code jumpTargets (stops 1) (cutAt 1 6567).i (cutAt 1 6567).S
sym_walk_shared w6571_1 := run code jumpTargets (stops 1) (cutAt 1 6571).i (cutAt 1 6571).S
sym_walk_shared w6577_1 := run code jumpTargets (stops 1) (cutAt 1 6577).i (cutAt 1 6577).S
sym_walk_shared w6589_1 := run code jumpTargets (stops 1) (cutAt 1 6589).i (cutAt 1 6589).S

theorem e6371_1 : walkOk 1 (cutAt 1 6371) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6371).i (cutAt 1 6371).S) = true := by
  rw [w6371_1]; decide +kernel

theorem e6394_1 : walkOk 1 (cutAt 1 6394) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6394).i (cutAt 1 6394).S) = true := by
  rw [w6394_1]; decide +kernel

theorem e6399_1 : walkOk 1 (cutAt 1 6399) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6399).i (cutAt 1 6399).S) = true := by
  rw [w6399_1]; decide +kernel

theorem e6413_1 : walkOk 1 (cutAt 1 6413) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6413).i (cutAt 1 6413).S) = true := by
  rw [w6413_1]; decide +kernel

theorem e6416_1 : walkOk 1 (cutAt 1 6416) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6416).i (cutAt 1 6416).S) = true := by
  rw [w6416_1]; decide +kernel

theorem e6427_1 : walkOk 1 (cutAt 1 6427) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6427).i (cutAt 1 6427).S) = true := by
  rw [w6427_1]; decide +kernel

theorem e6431_1 : walkOk 1 (cutAt 1 6431) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6431).i (cutAt 1 6431).S) = true := by
  rw [w6431_1]; decide +kernel

theorem e6433_1 : walkOk 1 (cutAt 1 6433) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6433).i (cutAt 1 6433).S) = true := by
  rw [w6433_1]; decide +kernel

theorem e6438_1 : walkOk 1 (cutAt 1 6438) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6438).i (cutAt 1 6438).S) = true := by
  rw [w6438_1]; decide +kernel

theorem e6441_1 : walkOk 1 (cutAt 1 6441) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6441).i (cutAt 1 6441).S) = true := by
  rw [w6441_1]; decide +kernel

theorem e6453_1 : walkOk 1 (cutAt 1 6453) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6453).i (cutAt 1 6453).S) = true := by
  rw [w6453_1]; decide +kernel

theorem e6475_1 : walkOk 1 (cutAt 1 6475) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6475).i (cutAt 1 6475).S) = true := by
  rw [w6475_1]; decide +kernel

theorem e6476_1 : walkOk 1 (cutAt 1 6476) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6476).i (cutAt 1 6476).S) = true := by
  rw [w6476_1]; decide +kernel

theorem e6480_1 : walkOk 1 (cutAt 1 6480) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6480).i (cutAt 1 6480).S) = true := by
  rw [w6480_1]; decide +kernel

theorem e6486_1 : walkOk 1 (cutAt 1 6486) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6486).i (cutAt 1 6486).S) = true := by
  rw [w6486_1]; decide +kernel

theorem e6498_1 : walkOk 1 (cutAt 1 6498) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6498).i (cutAt 1 6498).S) = true := by
  rw [w6498_1]; decide +kernel

theorem e6504_1 : walkOk 1 (cutAt 1 6504) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6504).i (cutAt 1 6504).S) = true := by
  rw [w6504_1]; decide +kernel

theorem e6507_1 : walkOk 1 (cutAt 1 6507) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6507).i (cutAt 1 6507).S) = true := by
  rw [w6507_1]; decide +kernel

theorem e6518_1 : walkOk 1 (cutAt 1 6518) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6518).i (cutAt 1 6518).S) = true := by
  rw [w6518_1]; decide +kernel

theorem e6522_1 : walkOk 1 (cutAt 1 6522) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6522).i (cutAt 1 6522).S) = true := by
  rw [w6522_1]; decide +kernel

theorem e6524_1 : walkOk 1 (cutAt 1 6524) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6524).i (cutAt 1 6524).S) = true := by
  rw [w6524_1]; decide +kernel

theorem e6529_1 : walkOk 1 (cutAt 1 6529) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6529).i (cutAt 1 6529).S) = true := by
  rw [w6529_1]; decide +kernel

theorem e6532_1 : walkOk 1 (cutAt 1 6532) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6532).i (cutAt 1 6532).S) = true := by
  rw [w6532_1]; decide +kernel

theorem e6544_1 : walkOk 1 (cutAt 1 6544) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6544).i (cutAt 1 6544).S) = true := by
  rw [w6544_1]; decide +kernel

theorem e6566_1 : walkOk 1 (cutAt 1 6566) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6566).i (cutAt 1 6566).S) = true := by
  rw [w6566_1]; decide +kernel

theorem e6567_1 : walkOk 1 (cutAt 1 6567) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6567).i (cutAt 1 6567).S) = true := by
  rw [w6567_1]; decide +kernel

theorem e6571_1 : walkOk 1 (cutAt 1 6571) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6571).i (cutAt 1 6571).S) = true := by
  rw [w6571_1]; decide +kernel

theorem e6577_1 : walkOk 1 (cutAt 1 6577) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6577).i (cutAt 1 6577).S) = true := by
  rw [w6577_1]; decide +kernel

theorem e6589_1 : walkOk 1 (cutAt 1 6589) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6589).i (cutAt 1 6589).S) = true := by
  rw [w6589_1]; decide +kernel

theorem p6371_1 : plainOk 1 (cutAt 1 6371) (tgts 1) [6394, 6399] (run code jumpTargets (stops 1) (cutAt 1 6371).i (cutAt 1 6371).S) = true := by
  rw [w6371_1]; decide +kernel

theorem p6476_1 : plainOk 1 (cutAt 1 6476) (tgts 1) [6480] (run code jumpTargets (stops 1) (cutAt 1 6476).i (cutAt 1 6476).S) = true := by
  rw [w6476_1]; decide +kernel

theorem p6567_1 : plainOk 1 (cutAt 1 6567) (tgts 1) [6571] (run code jumpTargets (stops 1) (cutAt 1 6567).i (cutAt 1 6567).S) = true := by
  rw [w6567_1]; decide +kernel

theorem p6427_1 : plainOk 1 (cutAt 1 6427) (tgts 1) [6431] (run code jumpTargets (stops 1) (cutAt 1 6427).i (cutAt 1 6427).S) = true := by
  rw [w6427_1]; decide +kernel

theorem p6453_1 : plainOk 1 (cutAt 1 6453) (tgts 1) [6475, 6476] (run code jumpTargets (stops 1) (cutAt 1 6453).i (cutAt 1 6453).S) = true := by
  rw [w6453_1]; decide +kernel

theorem p6475_1 : plainOk 1 (cutAt 1 6475) (tgts 1) [6480] (run code jumpTargets (stops 1) (cutAt 1 6475).i (cutAt 1 6475).S) = true := by
  rw [w6475_1]; decide +kernel

theorem p6518_1 : plainOk 1 (cutAt 1 6518) (tgts 1) [6522] (run code jumpTargets (stops 1) (cutAt 1 6518).i (cutAt 1 6518).S) = true := by
  rw [w6518_1]; decide +kernel

theorem p6544_1 : plainOk 1 (cutAt 1 6544) (tgts 1) [6566, 6567] (run code jumpTargets (stops 1) (cutAt 1 6544).i (cutAt 1 6544).S) = true := by
  rw [w6544_1]; decide +kernel

theorem p6566_1 : plainOk 1 (cutAt 1 6566) (tgts 1) [6571] (run code jumpTargets (stops 1) (cutAt 1 6566).i (cutAt 1 6566).S) = true := by
  rw [w6566_1]; decide +kernel

/-! ### The `coarsen`s' windows and loops: `winOk`, `lkOk` -/

theorem v6399_1 : winOk (cutAt 1 6399) (tgts 1) (wOuts 6399) (run code jumpTargets (stops 1) (cutAt 1 6399).i (cutAt 1 6399).S) = true := by
  rw [w6399_1]; decide +kernel

theorem v6413_1 : winOk (cutAt 1 6413) (tgts 1) (wOuts 6413) (run code jumpTargets (stops 1) (cutAt 1 6413).i (cutAt 1 6413).S) = true := by
  rw [w6413_1]; decide +kernel

theorem v6416_1 : winOk (cutAt 1 6416) (tgts 1) (wOuts 6416) (run code jumpTargets (stops 1) (cutAt 1 6416).i (cutAt 1 6416).S) = true := by
  rw [w6416_1]; decide +kernel

theorem v6431_1 : winOk (cutAt 1 6431) (tgts 1) (wOuts 6431) (run code jumpTargets (stops 1) (cutAt 1 6431).i (cutAt 1 6431).S) = true := by
  rw [w6431_1]; decide +kernel

theorem v6433_1 : winOk (cutAt 1 6433) (tgts 1) (wOuts 6433) (run code jumpTargets (stops 1) (cutAt 1 6433).i (cutAt 1 6433).S) = true := by
  rw [w6433_1]; decide +kernel

theorem v6438_1 : winOk (cutAt 1 6438) (tgts 1) (wOuts 6438) (run code jumpTargets (stops 1) (cutAt 1 6438).i (cutAt 1 6438).S) = true := by
  rw [w6438_1]; decide +kernel

theorem v6441_1 : winOk (cutAt 1 6441) (tgts 1) (wOuts 6441) (run code jumpTargets (stops 1) (cutAt 1 6441).i (cutAt 1 6441).S) = true := by
  rw [w6441_1]; decide +kernel

theorem v6480_1 : winOk (cutAt 1 6480) (tgts 1) (wOuts 6480) (run code jumpTargets (stops 1) (cutAt 1 6480).i (cutAt 1 6480).S) = true := by
  rw [w6480_1]; decide +kernel

theorem v6486_1 : winOk (cutAt 1 6486) (tgts 1) (wOuts 6486) (run code jumpTargets (stops 1) (cutAt 1 6486).i (cutAt 1 6486).S) = true := by
  rw [w6486_1]; decide +kernel

theorem v6498_1 : winOk (cutAt 1 6498) (tgts 1) (wOuts 6498) (run code jumpTargets (stops 1) (cutAt 1 6498).i (cutAt 1 6498).S) = true := by
  rw [w6498_1]; decide +kernel

theorem v6504_1 : winOk (cutAt 1 6504) (tgts 1) (wOuts 6504) (run code jumpTargets (stops 1) (cutAt 1 6504).i (cutAt 1 6504).S) = true := by
  rw [w6504_1]; decide +kernel

theorem v6507_1 : winOk (cutAt 1 6507) (tgts 1) (wOuts 6507) (run code jumpTargets (stops 1) (cutAt 1 6507).i (cutAt 1 6507).S) = true := by
  rw [w6507_1]; decide +kernel

theorem v6522_1 : winOk (cutAt 1 6522) (tgts 1) (wOuts 6522) (run code jumpTargets (stops 1) (cutAt 1 6522).i (cutAt 1 6522).S) = true := by
  rw [w6522_1]; decide +kernel

theorem v6524_1 : winOk (cutAt 1 6524) (tgts 1) (wOuts 6524) (run code jumpTargets (stops 1) (cutAt 1 6524).i (cutAt 1 6524).S) = true := by
  rw [w6524_1]; decide +kernel

theorem v6529_1 : winOk (cutAt 1 6529) (tgts 1) (wOuts 6529) (run code jumpTargets (stops 1) (cutAt 1 6529).i (cutAt 1 6529).S) = true := by
  rw [w6529_1]; decide +kernel

theorem v6532_1 : winOk (cutAt 1 6532) (tgts 1) (wOuts 6532) (run code jumpTargets (stops 1) (cutAt 1 6532).i (cutAt 1 6532).S) = true := by
  rw [w6532_1]; decide +kernel

theorem v6571_1 : winOk (cutAt 1 6571) (tgts 1) (wOuts 6571) (run code jumpTargets (stops 1) (cutAt 1 6571).i (cutAt 1 6571).S) = true := by
  rw [w6571_1]; decide +kernel

theorem v6577_1 : winOk (cutAt 1 6577) (tgts 1) (wOuts 6577) (run code jumpTargets (stops 1) (cutAt 1 6577).i (cutAt 1 6577).S) = true := by
  rw [w6577_1]; decide +kernel

theorem l6399_1 : lkOk 1 (cutAt 1 6399) (tgts 1) (lkS 1 6399) (run code jumpTargets (stops 1) (cutAt 1 6399).i (cutAt 1 6399).S) = true := by
  rw [w6399_1]; decide +kernel

theorem l6413_1 : lkOk 1 (cutAt 1 6413) (tgts 1) (lkS 1 6413) (run code jumpTargets (stops 1) (cutAt 1 6413).i (cutAt 1 6413).S) = true := by
  rw [w6413_1]; decide +kernel

theorem l6416_1 : lkOk 1 (cutAt 1 6416) (tgts 1) (lkS 1 6416) (run code jumpTargets (stops 1) (cutAt 1 6416).i (cutAt 1 6416).S) = true := by
  rw [w6416_1]; decide +kernel

theorem l6431_1 : lkOk 1 (cutAt 1 6431) (tgts 1) (lkS 1 6431) (run code jumpTargets (stops 1) (cutAt 1 6431).i (cutAt 1 6431).S) = true := by
  rw [w6431_1]; decide +kernel

theorem l6433_1 : lkOk 1 (cutAt 1 6433) (tgts 1) (lkS 1 6433) (run code jumpTargets (stops 1) (cutAt 1 6433).i (cutAt 1 6433).S) = true := by
  rw [w6433_1]; decide +kernel

theorem l6438_1 : lkOk 1 (cutAt 1 6438) (tgts 1) (lkS 1 6438) (run code jumpTargets (stops 1) (cutAt 1 6438).i (cutAt 1 6438).S) = true := by
  rw [w6438_1]; decide +kernel

theorem l6441_1 : lkOk 1 (cutAt 1 6441) (tgts 1) (lkS 1 6441) (run code jumpTargets (stops 1) (cutAt 1 6441).i (cutAt 1 6441).S) = true := by
  rw [w6441_1]; decide +kernel

theorem l6480_1 : lkOk 1 (cutAt 1 6480) (tgts 1) (lkS 1 6480) (run code jumpTargets (stops 1) (cutAt 1 6480).i (cutAt 1 6480).S) = true := by
  rw [w6480_1]; decide +kernel

theorem l6486_1 : lkOk 1 (cutAt 1 6486) (tgts 1) (lkS 1 6486) (run code jumpTargets (stops 1) (cutAt 1 6486).i (cutAt 1 6486).S) = true := by
  rw [w6486_1]; decide +kernel

theorem l6498_1 : lkOk 1 (cutAt 1 6498) (tgts 1) (lkS 1 6498) (run code jumpTargets (stops 1) (cutAt 1 6498).i (cutAt 1 6498).S) = true := by
  rw [w6498_1]; decide +kernel

theorem l6504_1 : lkOk 1 (cutAt 1 6504) (tgts 1) (lkS 1 6504) (run code jumpTargets (stops 1) (cutAt 1 6504).i (cutAt 1 6504).S) = true := by
  rw [w6504_1]; decide +kernel

theorem l6507_1 : lkOk 1 (cutAt 1 6507) (tgts 1) (lkS 1 6507) (run code jumpTargets (stops 1) (cutAt 1 6507).i (cutAt 1 6507).S) = true := by
  rw [w6507_1]; decide +kernel

theorem l6522_1 : lkOk 1 (cutAt 1 6522) (tgts 1) (lkS 1 6522) (run code jumpTargets (stops 1) (cutAt 1 6522).i (cutAt 1 6522).S) = true := by
  rw [w6522_1]; decide +kernel

theorem l6524_1 : lkOk 1 (cutAt 1 6524) (tgts 1) (lkS 1 6524) (run code jumpTargets (stops 1) (cutAt 1 6524).i (cutAt 1 6524).S) = true := by
  rw [w6524_1]; decide +kernel

theorem l6529_1 : lkOk 1 (cutAt 1 6529) (tgts 1) (lkS 1 6529) (run code jumpTargets (stops 1) (cutAt 1 6529).i (cutAt 1 6529).S) = true := by
  rw [w6529_1]; decide +kernel

theorem l6532_1 : lkOk 1 (cutAt 1 6532) (tgts 1) (lkS 1 6532) (run code jumpTargets (stops 1) (cutAt 1 6532).i (cutAt 1 6532).S) = true := by
  rw [w6532_1]; decide +kernel

theorem l6571_1 : lkOk 1 (cutAt 1 6571) (tgts 1) (lkS 1 6571) (run code jumpTargets (stops 1) (cutAt 1 6571).i (cutAt 1 6571).S) = true := by
  rw [w6571_1]; decide +kernel

theorem l6577_1 : lkOk 1 (cutAt 1 6577) (tgts 1) (lkS 1 6577) (run code jumpTargets (stops 1) (cutAt 1 6577).i (cutAt 1 6577).S) = true := by
  rw [w6577_1]; decide +kernel

theorem l6427_1 : lkOk 1 (cutAt 1 6427) (tgts 1) (lkS 1 6427) (run code jumpTargets (stops 1) (cutAt 1 6427).i (cutAt 1 6427).S) = true := by
  rw [w6427_1]; decide +kernel

theorem l6453_1 : lkOk 1 (cutAt 1 6453) (tgts 1) (lkS 1 6453) (run code jumpTargets (stops 1) (cutAt 1 6453).i (cutAt 1 6453).S) = true := by
  rw [w6453_1]; decide +kernel

theorem l6475_1 : lkOk 1 (cutAt 1 6475) (tgts 1) (lkS 1 6475) (run code jumpTargets (stops 1) (cutAt 1 6475).i (cutAt 1 6475).S) = true := by
  rw [w6475_1]; decide +kernel

theorem l6476_1 : lkOk 1 (cutAt 1 6476) (tgts 1) (lkS 1 6476) (run code jumpTargets (stops 1) (cutAt 1 6476).i (cutAt 1 6476).S) = true := by
  rw [w6476_1]; decide +kernel

theorem l6518_1 : lkOk 1 (cutAt 1 6518) (tgts 1) (lkS 1 6518) (run code jumpTargets (stops 1) (cutAt 1 6518).i (cutAt 1 6518).S) = true := by
  rw [w6518_1]; decide +kernel

theorem l6544_1 : lkOk 1 (cutAt 1 6544) (tgts 1) (lkS 1 6544) (run code jumpTargets (stops 1) (cutAt 1 6544).i (cutAt 1 6544).S) = true := by
  rw [w6544_1]; decide +kernel

theorem l6566_1 : lkOk 1 (cutAt 1 6566) (tgts 1) (lkS 1 6566) (run code jumpTargets (stops 1) (cutAt 1 6566).i (cutAt 1 6566).S) = true := by
  rw [w6566_1]; decide +kernel

theorem l6567_1 : lkOk 1 (cutAt 1 6567) (tgts 1) (lkS 1 6567) (run code jumpTargets (stops 1) (cutAt 1 6567).i (cutAt 1 6567).S) = true := by
  rw [w6567_1]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
