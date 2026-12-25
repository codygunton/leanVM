module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 1: the `Pool`'s dispatch

Per cut at directive `i`, the walk `w<i>_1` from `cutAt 1 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w7111_1 := run code jumpTargets (stops 1) (cutAt 1 7111).i (cutAt 1 7111).S
sym_walk_shared w7115_1 := run code jumpTargets (stops 1) (cutAt 1 7115).i (cutAt 1 7115).S
sym_walk_shared w6781_1 := run code jumpTargets (stops 1) (cutAt 1 6781).i (cutAt 1 6781).S
sym_walk_shared w6895_1 := run code jumpTargets (stops 1) (cutAt 1 6895).i (cutAt 1 6895).S
sym_walk_shared w6794_1 := run code jumpTargets (stops 1) (cutAt 1 6794).i (cutAt 1 6794).S
sym_walk_shared w6798_1 := run code jumpTargets (stops 1) (cutAt 1 6798).i (cutAt 1 6798).S
sym_walk_shared w6802_1 := run code jumpTargets (stops 1) (cutAt 1 6802).i (cutAt 1 6802).S
sym_walk_shared w6826_1 := run code jumpTargets (stops 1) (cutAt 1 6826).i (cutAt 1 6826).S
sym_walk_shared w6848_1 := run code jumpTargets (stops 1) (cutAt 1 6848).i (cutAt 1 6848).S
sym_walk_shared w6855_1 := run code jumpTargets (stops 1) (cutAt 1 6855).i (cutAt 1 6855).S
sym_walk_shared w6859_1 := run code jumpTargets (stops 1) (cutAt 1 6859).i (cutAt 1 6859).S
sym_walk_shared w6874_1 := run code jumpTargets (stops 1) (cutAt 1 6874).i (cutAt 1 6874).S
sym_walk_shared w6881_1 := run code jumpTargets (stops 1) (cutAt 1 6881).i (cutAt 1 6881).S
sym_walk_shared w6886_1 := run code jumpTargets (stops 1) (cutAt 1 6886).i (cutAt 1 6886).S
sym_walk_shared w7120_1 := run code jumpTargets (stops 1) (cutAt 1 7120).i (cutAt 1 7120).S
sym_walk_shared w7127_1 := run code jumpTargets (stops 1) (cutAt 1 7127).i (cutAt 1 7127).S
sym_walk_shared w7084_1 := run code jumpTargets (stops 1) (cutAt 1 7084).i (cutAt 1 7084).S
sym_walk_shared w7103_1 := run code jumpTargets (stops 1) (cutAt 1 7103).i (cutAt 1 7103).S
sym_walk_shared w6830_1 := run code jumpTargets (stops 1) (cutAt 1 6830).i (cutAt 1 6830).S
sym_walk_shared w6833_1 := run code jumpTargets (stops 1) (cutAt 1 6833).i (cutAt 1 6833).S
sym_walk_shared w6843_1 := run code jumpTargets (stops 1) (cutAt 1 6843).i (cutAt 1 6843).S
sym_walk_shared w7137_1 := run code jumpTargets (stops 1) (cutAt 1 7137).i (cutAt 1 7137).S
sym_walk_shared w7145_1 := run code jumpTargets (stops 1) (cutAt 1 7145).i (cutAt 1 7145).S
sym_walk_shared w7159_1 := run code jumpTargets (stops 1) (cutAt 1 7159).i (cutAt 1 7159).S
sym_walk_shared w7179_1 := run code jumpTargets (stops 1) (cutAt 1 7179).i (cutAt 1 7179).S
sym_walk_shared w7188_1 := run code jumpTargets (stops 1) (cutAt 1 7188).i (cutAt 1 7188).S
sym_walk_shared w7171_1 := run code jumpTargets (stops 1) (cutAt 1 7171).i (cutAt 1 7171).S
sym_walk_shared w6901_1 := run code jumpTargets (stops 1) (cutAt 1 6901).i (cutAt 1 6901).S

theorem e7111_1 : walkOk 1 (cutAt 1 7111) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7111).i (cutAt 1 7111).S) = true := by
  rw [w7111_1]; decide +kernel

theorem e7115_1 : walkOk 1 (cutAt 1 7115) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7115).i (cutAt 1 7115).S) = true := by
  rw [w7115_1]; decide +kernel

theorem e6781_1 : walkOk 1 (cutAt 1 6781) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6781).i (cutAt 1 6781).S) = true := by
  rw [w6781_1]; decide +kernel

theorem e6895_1 : walkOk 1 (cutAt 1 6895) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6895).i (cutAt 1 6895).S) = true := by
  rw [w6895_1]; decide +kernel

theorem e6794_1 : walkOk 1 (cutAt 1 6794) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6794).i (cutAt 1 6794).S) = true := by
  rw [w6794_1]; decide +kernel

theorem e6798_1 : walkOk 1 (cutAt 1 6798) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6798).i (cutAt 1 6798).S) = true := by
  rw [w6798_1]; decide +kernel

theorem e6802_1 : walkOk 1 (cutAt 1 6802) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6802).i (cutAt 1 6802).S) = true := by
  rw [w6802_1]; decide +kernel

theorem e6826_1 : walkOk 1 (cutAt 1 6826) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6826).i (cutAt 1 6826).S) = true := by
  rw [w6826_1]; decide +kernel

theorem e6848_1 : walkOk 1 (cutAt 1 6848) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6848).i (cutAt 1 6848).S) = true := by
  rw [w6848_1]; decide +kernel

theorem e6855_1 : walkOk 1 (cutAt 1 6855) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6855).i (cutAt 1 6855).S) = true := by
  rw [w6855_1]; decide +kernel

theorem e6859_1 : walkOk 1 (cutAt 1 6859) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6859).i (cutAt 1 6859).S) = true := by
  rw [w6859_1]; decide +kernel

theorem e6874_1 : walkOk 1 (cutAt 1 6874) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6874).i (cutAt 1 6874).S) = true := by
  rw [w6874_1]; decide +kernel

theorem e6881_1 : walkOk 1 (cutAt 1 6881) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6881).i (cutAt 1 6881).S) = true := by
  rw [w6881_1]; decide +kernel

theorem e6886_1 : walkOk 1 (cutAt 1 6886) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6886).i (cutAt 1 6886).S) = true := by
  rw [w6886_1]; decide +kernel

theorem e7120_1 : walkOk 1 (cutAt 1 7120) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7120).i (cutAt 1 7120).S) = true := by
  rw [w7120_1]; decide +kernel

theorem e7127_1 : walkOk 1 (cutAt 1 7127) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7127).i (cutAt 1 7127).S) = true := by
  rw [w7127_1]; decide +kernel

theorem e7084_1 : walkOk 1 (cutAt 1 7084) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7084).i (cutAt 1 7084).S) = true := by
  rw [w7084_1]; decide +kernel

theorem e7103_1 : walkOk 1 (cutAt 1 7103) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7103).i (cutAt 1 7103).S) = true := by
  rw [w7103_1]; decide +kernel

theorem e6830_1 : walkOk 1 (cutAt 1 6830) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6830).i (cutAt 1 6830).S) = true := by
  rw [w6830_1]; decide +kernel

theorem e6833_1 : walkOk 1 (cutAt 1 6833) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6833).i (cutAt 1 6833).S) = true := by
  rw [w6833_1]; decide +kernel

theorem e6843_1 : walkOk 1 (cutAt 1 6843) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6843).i (cutAt 1 6843).S) = true := by
  rw [w6843_1]; decide +kernel

theorem e7137_1 : walkOk 1 (cutAt 1 7137) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7137).i (cutAt 1 7137).S) = true := by
  rw [w7137_1]; decide +kernel

theorem e7145_1 : walkOk 1 (cutAt 1 7145) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7145).i (cutAt 1 7145).S) = true := by
  rw [w7145_1]; decide +kernel

theorem e7159_1 : walkOk 1 (cutAt 1 7159) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7159).i (cutAt 1 7159).S) = true := by
  rw [w7159_1]; decide +kernel

theorem e7179_1 : walkOk 1 (cutAt 1 7179) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7179).i (cutAt 1 7179).S) = true := by
  rw [w7179_1]; decide +kernel

theorem e7188_1 : walkOk 1 (cutAt 1 7188) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7188).i (cutAt 1 7188).S) = true := by
  rw [w7188_1]; decide +kernel

theorem e7171_1 : walkOk 1 (cutAt 1 7171) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 7171).i (cutAt 1 7171).S) = true := by
  rw [w7171_1]; decide +kernel

theorem e6901_1 : walkOk 1 (cutAt 1 6901) (tgts 1) (run code jumpTargets (stops 1) (cutAt 1 6901).i (cutAt 1 6901).S) = true := by
  rw [w6901_1]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
