module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 0: the `Pool`'s dispatch

Per cut at directive `i`, the walk `w<i>_0` from `cutAt 0 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w7111_0 := run code jumpTargets (stops 0) (cutAt 0 7111).i (cutAt 0 7111).S
sym_walk_shared w7115_0 := run code jumpTargets (stops 0) (cutAt 0 7115).i (cutAt 0 7115).S
sym_walk_shared w6781_0 := run code jumpTargets (stops 0) (cutAt 0 6781).i (cutAt 0 6781).S
sym_walk_shared w6895_0 := run code jumpTargets (stops 0) (cutAt 0 6895).i (cutAt 0 6895).S
sym_walk_shared w6794_0 := run code jumpTargets (stops 0) (cutAt 0 6794).i (cutAt 0 6794).S
sym_walk_shared w6798_0 := run code jumpTargets (stops 0) (cutAt 0 6798).i (cutAt 0 6798).S
sym_walk_shared w6802_0 := run code jumpTargets (stops 0) (cutAt 0 6802).i (cutAt 0 6802).S
sym_walk_shared w6826_0 := run code jumpTargets (stops 0) (cutAt 0 6826).i (cutAt 0 6826).S
sym_walk_shared w6848_0 := run code jumpTargets (stops 0) (cutAt 0 6848).i (cutAt 0 6848).S
sym_walk_shared w6855_0 := run code jumpTargets (stops 0) (cutAt 0 6855).i (cutAt 0 6855).S
sym_walk_shared w6859_0 := run code jumpTargets (stops 0) (cutAt 0 6859).i (cutAt 0 6859).S
sym_walk_shared w6874_0 := run code jumpTargets (stops 0) (cutAt 0 6874).i (cutAt 0 6874).S
sym_walk_shared w6881_0 := run code jumpTargets (stops 0) (cutAt 0 6881).i (cutAt 0 6881).S
sym_walk_shared w6886_0 := run code jumpTargets (stops 0) (cutAt 0 6886).i (cutAt 0 6886).S
sym_walk_shared w7120_0 := run code jumpTargets (stops 0) (cutAt 0 7120).i (cutAt 0 7120).S
sym_walk_shared w7127_0 := run code jumpTargets (stops 0) (cutAt 0 7127).i (cutAt 0 7127).S
sym_walk_shared w7084_0 := run code jumpTargets (stops 0) (cutAt 0 7084).i (cutAt 0 7084).S
sym_walk_shared w7103_0 := run code jumpTargets (stops 0) (cutAt 0 7103).i (cutAt 0 7103).S
sym_walk_shared w6830_0 := run code jumpTargets (stops 0) (cutAt 0 6830).i (cutAt 0 6830).S
sym_walk_shared w6833_0 := run code jumpTargets (stops 0) (cutAt 0 6833).i (cutAt 0 6833).S
sym_walk_shared w6843_0 := run code jumpTargets (stops 0) (cutAt 0 6843).i (cutAt 0 6843).S
sym_walk_shared w7137_0 := run code jumpTargets (stops 0) (cutAt 0 7137).i (cutAt 0 7137).S
sym_walk_shared w7145_0 := run code jumpTargets (stops 0) (cutAt 0 7145).i (cutAt 0 7145).S
sym_walk_shared w7159_0 := run code jumpTargets (stops 0) (cutAt 0 7159).i (cutAt 0 7159).S
sym_walk_shared w7179_0 := run code jumpTargets (stops 0) (cutAt 0 7179).i (cutAt 0 7179).S
sym_walk_shared w7188_0 := run code jumpTargets (stops 0) (cutAt 0 7188).i (cutAt 0 7188).S
sym_walk_shared w7171_0 := run code jumpTargets (stops 0) (cutAt 0 7171).i (cutAt 0 7171).S
sym_walk_shared w6901_0 := run code jumpTargets (stops 0) (cutAt 0 6901).i (cutAt 0 6901).S

theorem e7111_0 : walkOk 0 (cutAt 0 7111) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7111).i (cutAt 0 7111).S) = true := by
  rw [w7111_0]; decide +kernel

theorem e7115_0 : walkOk 0 (cutAt 0 7115) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7115).i (cutAt 0 7115).S) = true := by
  rw [w7115_0]; decide +kernel

theorem e6781_0 : walkOk 0 (cutAt 0 6781) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6781).i (cutAt 0 6781).S) = true := by
  rw [w6781_0]; decide +kernel

theorem e6895_0 : walkOk 0 (cutAt 0 6895) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6895).i (cutAt 0 6895).S) = true := by
  rw [w6895_0]; decide +kernel

theorem e6794_0 : walkOk 0 (cutAt 0 6794) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6794).i (cutAt 0 6794).S) = true := by
  rw [w6794_0]; decide +kernel

theorem e6798_0 : walkOk 0 (cutAt 0 6798) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6798).i (cutAt 0 6798).S) = true := by
  rw [w6798_0]; decide +kernel

theorem e6802_0 : walkOk 0 (cutAt 0 6802) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6802).i (cutAt 0 6802).S) = true := by
  rw [w6802_0]; decide +kernel

theorem e6826_0 : walkOk 0 (cutAt 0 6826) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6826).i (cutAt 0 6826).S) = true := by
  rw [w6826_0]; decide +kernel

theorem e6848_0 : walkOk 0 (cutAt 0 6848) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6848).i (cutAt 0 6848).S) = true := by
  rw [w6848_0]; decide +kernel

theorem e6855_0 : walkOk 0 (cutAt 0 6855) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6855).i (cutAt 0 6855).S) = true := by
  rw [w6855_0]; decide +kernel

theorem e6859_0 : walkOk 0 (cutAt 0 6859) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6859).i (cutAt 0 6859).S) = true := by
  rw [w6859_0]; decide +kernel

theorem e6874_0 : walkOk 0 (cutAt 0 6874) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6874).i (cutAt 0 6874).S) = true := by
  rw [w6874_0]; decide +kernel

theorem e6881_0 : walkOk 0 (cutAt 0 6881) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6881).i (cutAt 0 6881).S) = true := by
  rw [w6881_0]; decide +kernel

theorem e6886_0 : walkOk 0 (cutAt 0 6886) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6886).i (cutAt 0 6886).S) = true := by
  rw [w6886_0]; decide +kernel

theorem e7120_0 : walkOk 0 (cutAt 0 7120) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7120).i (cutAt 0 7120).S) = true := by
  rw [w7120_0]; decide +kernel

theorem e7127_0 : walkOk 0 (cutAt 0 7127) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7127).i (cutAt 0 7127).S) = true := by
  rw [w7127_0]; decide +kernel

theorem e7084_0 : walkOk 0 (cutAt 0 7084) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7084).i (cutAt 0 7084).S) = true := by
  rw [w7084_0]; decide +kernel

theorem e7103_0 : walkOk 0 (cutAt 0 7103) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7103).i (cutAt 0 7103).S) = true := by
  rw [w7103_0]; decide +kernel

theorem e6830_0 : walkOk 0 (cutAt 0 6830) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6830).i (cutAt 0 6830).S) = true := by
  rw [w6830_0]; decide +kernel

theorem e6833_0 : walkOk 0 (cutAt 0 6833) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6833).i (cutAt 0 6833).S) = true := by
  rw [w6833_0]; decide +kernel

theorem e6843_0 : walkOk 0 (cutAt 0 6843) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6843).i (cutAt 0 6843).S) = true := by
  rw [w6843_0]; decide +kernel

theorem e7137_0 : walkOk 0 (cutAt 0 7137) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7137).i (cutAt 0 7137).S) = true := by
  rw [w7137_0]; decide +kernel

theorem e7145_0 : walkOk 0 (cutAt 0 7145) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7145).i (cutAt 0 7145).S) = true := by
  rw [w7145_0]; decide +kernel

theorem e7159_0 : walkOk 0 (cutAt 0 7159) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7159).i (cutAt 0 7159).S) = true := by
  rw [w7159_0]; decide +kernel

theorem e7179_0 : walkOk 0 (cutAt 0 7179) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7179).i (cutAt 0 7179).S) = true := by
  rw [w7179_0]; decide +kernel

theorem e7188_0 : walkOk 0 (cutAt 0 7188) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7188).i (cutAt 0 7188).S) = true := by
  rw [w7188_0]; decide +kernel

theorem e7171_0 : walkOk 0 (cutAt 0 7171) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 7171).i (cutAt 0 7171).S) = true := by
  rw [w7171_0]; decide +kernel

theorem e6901_0 : walkOk 0 (cutAt 0 6901) (tgts 0) (run code jumpTargets (stops 0) (cutAt 0 6901).i (cutAt 0 6901).S) = true := by
  rw [w6901_0]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
