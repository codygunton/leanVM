module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 2: the block and the two inlined `coarsen`s

Per cut at directive `i`, the walk `w<i>_2` from `cutAt 2 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`); `p<i>`: the allocations' walks pass
`plainOk`.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w6371_2 := run code jumpTargets (stops 2) (cutAt 2 6371).i (cutAt 2 6371).S
sym_walk_shared w6394_2 := run code jumpTargets (stops 2) (cutAt 2 6394).i (cutAt 2 6394).S
sym_walk_shared w6399_2 := run code jumpTargets (stops 2) (cutAt 2 6399).i (cutAt 2 6399).S
sym_walk_shared w6413_2 := run code jumpTargets (stops 2) (cutAt 2 6413).i (cutAt 2 6413).S
sym_walk_shared w6416_2 := run code jumpTargets (stops 2) (cutAt 2 6416).i (cutAt 2 6416).S
sym_walk_shared w6427_2 := run code jumpTargets (stops 2) (cutAt 2 6427).i (cutAt 2 6427).S
sym_walk_shared w6431_2 := run code jumpTargets (stops 2) (cutAt 2 6431).i (cutAt 2 6431).S
sym_walk_shared w6433_2 := run code jumpTargets (stops 2) (cutAt 2 6433).i (cutAt 2 6433).S
sym_walk_shared w6438_2 := run code jumpTargets (stops 2) (cutAt 2 6438).i (cutAt 2 6438).S
sym_walk_shared w6441_2 := run code jumpTargets (stops 2) (cutAt 2 6441).i (cutAt 2 6441).S
sym_walk_shared w6453_2 := run code jumpTargets (stops 2) (cutAt 2 6453).i (cutAt 2 6453).S
sym_walk_shared w6475_2 := run code jumpTargets (stops 2) (cutAt 2 6475).i (cutAt 2 6475).S
sym_walk_shared w6476_2 := run code jumpTargets (stops 2) (cutAt 2 6476).i (cutAt 2 6476).S
sym_walk_shared w6480_2 := run code jumpTargets (stops 2) (cutAt 2 6480).i (cutAt 2 6480).S
sym_walk_shared w6486_2 := run code jumpTargets (stops 2) (cutAt 2 6486).i (cutAt 2 6486).S
sym_walk_shared w6498_2 := run code jumpTargets (stops 2) (cutAt 2 6498).i (cutAt 2 6498).S
sym_walk_shared w6504_2 := run code jumpTargets (stops 2) (cutAt 2 6504).i (cutAt 2 6504).S
sym_walk_shared w6507_2 := run code jumpTargets (stops 2) (cutAt 2 6507).i (cutAt 2 6507).S
sym_walk_shared w6518_2 := run code jumpTargets (stops 2) (cutAt 2 6518).i (cutAt 2 6518).S
sym_walk_shared w6522_2 := run code jumpTargets (stops 2) (cutAt 2 6522).i (cutAt 2 6522).S
sym_walk_shared w6524_2 := run code jumpTargets (stops 2) (cutAt 2 6524).i (cutAt 2 6524).S
sym_walk_shared w6529_2 := run code jumpTargets (stops 2) (cutAt 2 6529).i (cutAt 2 6529).S
sym_walk_shared w6532_2 := run code jumpTargets (stops 2) (cutAt 2 6532).i (cutAt 2 6532).S
sym_walk_shared w6544_2 := run code jumpTargets (stops 2) (cutAt 2 6544).i (cutAt 2 6544).S
sym_walk_shared w6566_2 := run code jumpTargets (stops 2) (cutAt 2 6566).i (cutAt 2 6566).S
sym_walk_shared w6567_2 := run code jumpTargets (stops 2) (cutAt 2 6567).i (cutAt 2 6567).S
sym_walk_shared w6571_2 := run code jumpTargets (stops 2) (cutAt 2 6571).i (cutAt 2 6571).S
sym_walk_shared w6577_2 := run code jumpTargets (stops 2) (cutAt 2 6577).i (cutAt 2 6577).S
sym_walk_shared w6589_2 := run code jumpTargets (stops 2) (cutAt 2 6589).i (cutAt 2 6589).S

theorem e6371_2 : walkOk 2 (cutAt 2 6371) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6371).i (cutAt 2 6371).S) = true := by
  rw [w6371_2]; decide +kernel

theorem e6394_2 : walkOk 2 (cutAt 2 6394) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6394).i (cutAt 2 6394).S) = true := by
  rw [w6394_2]; decide +kernel

theorem e6399_2 : walkOk 2 (cutAt 2 6399) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6399).i (cutAt 2 6399).S) = true := by
  rw [w6399_2]; decide +kernel

theorem e6413_2 : walkOk 2 (cutAt 2 6413) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6413).i (cutAt 2 6413).S) = true := by
  rw [w6413_2]; decide +kernel

theorem e6416_2 : walkOk 2 (cutAt 2 6416) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6416).i (cutAt 2 6416).S) = true := by
  rw [w6416_2]; decide +kernel

theorem e6427_2 : walkOk 2 (cutAt 2 6427) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6427).i (cutAt 2 6427).S) = true := by
  rw [w6427_2]; decide +kernel

theorem e6431_2 : walkOk 2 (cutAt 2 6431) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6431).i (cutAt 2 6431).S) = true := by
  rw [w6431_2]; decide +kernel

theorem e6433_2 : walkOk 2 (cutAt 2 6433) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6433).i (cutAt 2 6433).S) = true := by
  rw [w6433_2]; decide +kernel

theorem e6438_2 : walkOk 2 (cutAt 2 6438) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6438).i (cutAt 2 6438).S) = true := by
  rw [w6438_2]; decide +kernel

theorem e6441_2 : walkOk 2 (cutAt 2 6441) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6441).i (cutAt 2 6441).S) = true := by
  rw [w6441_2]; decide +kernel

theorem e6453_2 : walkOk 2 (cutAt 2 6453) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6453).i (cutAt 2 6453).S) = true := by
  rw [w6453_2]; decide +kernel

theorem e6475_2 : walkOk 2 (cutAt 2 6475) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6475).i (cutAt 2 6475).S) = true := by
  rw [w6475_2]; decide +kernel

theorem e6476_2 : walkOk 2 (cutAt 2 6476) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6476).i (cutAt 2 6476).S) = true := by
  rw [w6476_2]; decide +kernel

theorem e6480_2 : walkOk 2 (cutAt 2 6480) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6480).i (cutAt 2 6480).S) = true := by
  rw [w6480_2]; decide +kernel

theorem e6486_2 : walkOk 2 (cutAt 2 6486) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6486).i (cutAt 2 6486).S) = true := by
  rw [w6486_2]; decide +kernel

theorem e6498_2 : walkOk 2 (cutAt 2 6498) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6498).i (cutAt 2 6498).S) = true := by
  rw [w6498_2]; decide +kernel

theorem e6504_2 : walkOk 2 (cutAt 2 6504) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6504).i (cutAt 2 6504).S) = true := by
  rw [w6504_2]; decide +kernel

theorem e6507_2 : walkOk 2 (cutAt 2 6507) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6507).i (cutAt 2 6507).S) = true := by
  rw [w6507_2]; decide +kernel

theorem e6518_2 : walkOk 2 (cutAt 2 6518) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6518).i (cutAt 2 6518).S) = true := by
  rw [w6518_2]; decide +kernel

theorem e6522_2 : walkOk 2 (cutAt 2 6522) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6522).i (cutAt 2 6522).S) = true := by
  rw [w6522_2]; decide +kernel

theorem e6524_2 : walkOk 2 (cutAt 2 6524) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6524).i (cutAt 2 6524).S) = true := by
  rw [w6524_2]; decide +kernel

theorem e6529_2 : walkOk 2 (cutAt 2 6529) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6529).i (cutAt 2 6529).S) = true := by
  rw [w6529_2]; decide +kernel

theorem e6532_2 : walkOk 2 (cutAt 2 6532) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6532).i (cutAt 2 6532).S) = true := by
  rw [w6532_2]; decide +kernel

theorem e6544_2 : walkOk 2 (cutAt 2 6544) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6544).i (cutAt 2 6544).S) = true := by
  rw [w6544_2]; decide +kernel

theorem e6566_2 : walkOk 2 (cutAt 2 6566) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6566).i (cutAt 2 6566).S) = true := by
  rw [w6566_2]; decide +kernel

theorem e6567_2 : walkOk 2 (cutAt 2 6567) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6567).i (cutAt 2 6567).S) = true := by
  rw [w6567_2]; decide +kernel

theorem e6571_2 : walkOk 2 (cutAt 2 6571) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6571).i (cutAt 2 6571).S) = true := by
  rw [w6571_2]; decide +kernel

theorem e6577_2 : walkOk 2 (cutAt 2 6577) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6577).i (cutAt 2 6577).S) = true := by
  rw [w6577_2]; decide +kernel

theorem e6589_2 : walkOk 2 (cutAt 2 6589) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6589).i (cutAt 2 6589).S) = true := by
  rw [w6589_2]; decide +kernel

theorem p6371_2 : plainOk 2 (cutAt 2 6371) (tgts 2) [6394, 6399] (run code jumpTargets (stops 2) (cutAt 2 6371).i (cutAt 2 6371).S) = true := by
  rw [w6371_2]; decide +kernel

theorem p6476_2 : plainOk 2 (cutAt 2 6476) (tgts 2) [6480] (run code jumpTargets (stops 2) (cutAt 2 6476).i (cutAt 2 6476).S) = true := by
  rw [w6476_2]; decide +kernel

theorem p6567_2 : plainOk 2 (cutAt 2 6567) (tgts 2) [6571] (run code jumpTargets (stops 2) (cutAt 2 6567).i (cutAt 2 6567).S) = true := by
  rw [w6567_2]; decide +kernel

theorem p6427_2 : plainOk 2 (cutAt 2 6427) (tgts 2) [6431] (run code jumpTargets (stops 2) (cutAt 2 6427).i (cutAt 2 6427).S) = true := by
  rw [w6427_2]; decide +kernel

theorem p6453_2 : plainOk 2 (cutAt 2 6453) (tgts 2) [6475, 6476] (run code jumpTargets (stops 2) (cutAt 2 6453).i (cutAt 2 6453).S) = true := by
  rw [w6453_2]; decide +kernel

theorem p6475_2 : plainOk 2 (cutAt 2 6475) (tgts 2) [6480] (run code jumpTargets (stops 2) (cutAt 2 6475).i (cutAt 2 6475).S) = true := by
  rw [w6475_2]; decide +kernel

theorem p6518_2 : plainOk 2 (cutAt 2 6518) (tgts 2) [6522] (run code jumpTargets (stops 2) (cutAt 2 6518).i (cutAt 2 6518).S) = true := by
  rw [w6518_2]; decide +kernel

theorem p6544_2 : plainOk 2 (cutAt 2 6544) (tgts 2) [6566, 6567] (run code jumpTargets (stops 2) (cutAt 2 6544).i (cutAt 2 6544).S) = true := by
  rw [w6544_2]; decide +kernel

theorem p6566_2 : plainOk 2 (cutAt 2 6566) (tgts 2) [6571] (run code jumpTargets (stops 2) (cutAt 2 6566).i (cutAt 2 6566).S) = true := by
  rw [w6566_2]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
