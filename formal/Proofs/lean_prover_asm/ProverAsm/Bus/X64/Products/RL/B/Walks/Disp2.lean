module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.B.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `RL`'s scalar message, tree 2: the `Pool`'s dispatch

Per cut at directive `i`, the walk `w<i>_2` from `cutAt 2 i` and the check of its leaves
(`walkOk`), decided on the compiled walk (`sym_walk_shared`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w7111_2 := run code jumpTargets (stops 2) (cutAt 2 7111).i (cutAt 2 7111).S
sym_walk_shared w7115_2 := run code jumpTargets (stops 2) (cutAt 2 7115).i (cutAt 2 7115).S
sym_walk_shared w6781_2 := run code jumpTargets (stops 2) (cutAt 2 6781).i (cutAt 2 6781).S
sym_walk_shared w6895_2 := run code jumpTargets (stops 2) (cutAt 2 6895).i (cutAt 2 6895).S
sym_walk_shared w6794_2 := run code jumpTargets (stops 2) (cutAt 2 6794).i (cutAt 2 6794).S
sym_walk_shared w6798_2 := run code jumpTargets (stops 2) (cutAt 2 6798).i (cutAt 2 6798).S
sym_walk_shared w6802_2 := run code jumpTargets (stops 2) (cutAt 2 6802).i (cutAt 2 6802).S
sym_walk_shared w6826_2 := run code jumpTargets (stops 2) (cutAt 2 6826).i (cutAt 2 6826).S
sym_walk_shared w6848_2 := run code jumpTargets (stops 2) (cutAt 2 6848).i (cutAt 2 6848).S
sym_walk_shared w6855_2 := run code jumpTargets (stops 2) (cutAt 2 6855).i (cutAt 2 6855).S
sym_walk_shared w6859_2 := run code jumpTargets (stops 2) (cutAt 2 6859).i (cutAt 2 6859).S
sym_walk_shared w6874_2 := run code jumpTargets (stops 2) (cutAt 2 6874).i (cutAt 2 6874).S
sym_walk_shared w6881_2 := run code jumpTargets (stops 2) (cutAt 2 6881).i (cutAt 2 6881).S
sym_walk_shared w6886_2 := run code jumpTargets (stops 2) (cutAt 2 6886).i (cutAt 2 6886).S
sym_walk_shared w7120_2 := run code jumpTargets (stops 2) (cutAt 2 7120).i (cutAt 2 7120).S
sym_walk_shared w7127_2 := run code jumpTargets (stops 2) (cutAt 2 7127).i (cutAt 2 7127).S
sym_walk_shared w7084_2 := run code jumpTargets (stops 2) (cutAt 2 7084).i (cutAt 2 7084).S
sym_walk_shared w7103_2 := run code jumpTargets (stops 2) (cutAt 2 7103).i (cutAt 2 7103).S
sym_walk_shared w6830_2 := run code jumpTargets (stops 2) (cutAt 2 6830).i (cutAt 2 6830).S
sym_walk_shared w6833_2 := run code jumpTargets (stops 2) (cutAt 2 6833).i (cutAt 2 6833).S
sym_walk_shared w6843_2 := run code jumpTargets (stops 2) (cutAt 2 6843).i (cutAt 2 6843).S
sym_walk_shared w7137_2 := run code jumpTargets (stops 2) (cutAt 2 7137).i (cutAt 2 7137).S
sym_walk_shared w7145_2 := run code jumpTargets (stops 2) (cutAt 2 7145).i (cutAt 2 7145).S
sym_walk_shared w7159_2 := run code jumpTargets (stops 2) (cutAt 2 7159).i (cutAt 2 7159).S
sym_walk_shared w7179_2 := run code jumpTargets (stops 2) (cutAt 2 7179).i (cutAt 2 7179).S
sym_walk_shared w7188_2 := run code jumpTargets (stops 2) (cutAt 2 7188).i (cutAt 2 7188).S
sym_walk_shared w7171_2 := run code jumpTargets (stops 2) (cutAt 2 7171).i (cutAt 2 7171).S
sym_walk_shared w6901_2 := run code jumpTargets (stops 2) (cutAt 2 6901).i (cutAt 2 6901).S

theorem e7111_2 : walkOk 2 (cutAt 2 7111) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7111).i (cutAt 2 7111).S) = true := by
  rw [w7111_2]; decide +kernel

theorem e7115_2 : walkOk 2 (cutAt 2 7115) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7115).i (cutAt 2 7115).S) = true := by
  rw [w7115_2]; decide +kernel

theorem e6781_2 : walkOk 2 (cutAt 2 6781) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6781).i (cutAt 2 6781).S) = true := by
  rw [w6781_2]; decide +kernel

theorem e6895_2 : walkOk 2 (cutAt 2 6895) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6895).i (cutAt 2 6895).S) = true := by
  rw [w6895_2]; decide +kernel

theorem e6794_2 : walkOk 2 (cutAt 2 6794) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6794).i (cutAt 2 6794).S) = true := by
  rw [w6794_2]; decide +kernel

theorem e6798_2 : walkOk 2 (cutAt 2 6798) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6798).i (cutAt 2 6798).S) = true := by
  rw [w6798_2]; decide +kernel

theorem e6802_2 : walkOk 2 (cutAt 2 6802) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6802).i (cutAt 2 6802).S) = true := by
  rw [w6802_2]; decide +kernel

theorem e6826_2 : walkOk 2 (cutAt 2 6826) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6826).i (cutAt 2 6826).S) = true := by
  rw [w6826_2]; decide +kernel

theorem e6848_2 : walkOk 2 (cutAt 2 6848) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6848).i (cutAt 2 6848).S) = true := by
  rw [w6848_2]; decide +kernel

theorem e6855_2 : walkOk 2 (cutAt 2 6855) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6855).i (cutAt 2 6855).S) = true := by
  rw [w6855_2]; decide +kernel

theorem e6859_2 : walkOk 2 (cutAt 2 6859) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6859).i (cutAt 2 6859).S) = true := by
  rw [w6859_2]; decide +kernel

theorem e6874_2 : walkOk 2 (cutAt 2 6874) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6874).i (cutAt 2 6874).S) = true := by
  rw [w6874_2]; decide +kernel

theorem e6881_2 : walkOk 2 (cutAt 2 6881) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6881).i (cutAt 2 6881).S) = true := by
  rw [w6881_2]; decide +kernel

theorem e6886_2 : walkOk 2 (cutAt 2 6886) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6886).i (cutAt 2 6886).S) = true := by
  rw [w6886_2]; decide +kernel

theorem e7120_2 : walkOk 2 (cutAt 2 7120) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7120).i (cutAt 2 7120).S) = true := by
  rw [w7120_2]; decide +kernel

theorem e7127_2 : walkOk 2 (cutAt 2 7127) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7127).i (cutAt 2 7127).S) = true := by
  rw [w7127_2]; decide +kernel

theorem e7084_2 : walkOk 2 (cutAt 2 7084) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7084).i (cutAt 2 7084).S) = true := by
  rw [w7084_2]; decide +kernel

theorem e7103_2 : walkOk 2 (cutAt 2 7103) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7103).i (cutAt 2 7103).S) = true := by
  rw [w7103_2]; decide +kernel

theorem e6830_2 : walkOk 2 (cutAt 2 6830) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6830).i (cutAt 2 6830).S) = true := by
  rw [w6830_2]; decide +kernel

theorem e6833_2 : walkOk 2 (cutAt 2 6833) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6833).i (cutAt 2 6833).S) = true := by
  rw [w6833_2]; decide +kernel

theorem e6843_2 : walkOk 2 (cutAt 2 6843) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6843).i (cutAt 2 6843).S) = true := by
  rw [w6843_2]; decide +kernel

theorem e7137_2 : walkOk 2 (cutAt 2 7137) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7137).i (cutAt 2 7137).S) = true := by
  rw [w7137_2]; decide +kernel

theorem e7145_2 : walkOk 2 (cutAt 2 7145) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7145).i (cutAt 2 7145).S) = true := by
  rw [w7145_2]; decide +kernel

theorem e7159_2 : walkOk 2 (cutAt 2 7159) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7159).i (cutAt 2 7159).S) = true := by
  rw [w7159_2]; decide +kernel

theorem e7179_2 : walkOk 2 (cutAt 2 7179) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7179).i (cutAt 2 7179).S) = true := by
  rw [w7179_2]; decide +kernel

theorem e7188_2 : walkOk 2 (cutAt 2 7188) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7188).i (cutAt 2 7188).S) = true := by
  rw [w7188_2]; decide +kernel

theorem e7171_2 : walkOk 2 (cutAt 2 7171) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 7171).i (cutAt 2 7171).S) = true := by
  rw [w7171_2]; decide +kernel

theorem e6901_2 : walkOk 2 (cutAt 2 6901) (tgts 2) (run code jumpTargets (stops 2) (cutAt 2 6901).i (cutAt 2 6901).S) = true := by
  rw [w6901_2]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.B
