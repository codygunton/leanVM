module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The swap loop for `j = 2` (`277 → 308`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks srcOk)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk w2 := run code (jumpTable code) [s1At] s2At (sS 192)

theorem w2_next : Transpose.NextOk blT w2.S0 (stageRegs 160) [] 128 640 = true := by heavy_decide

theorem w2_b0 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 0 = true := by heavy_decide
theorem w2_b1 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 1 = true := by heavy_decide
theorem w2_b2 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 2 = true := by heavy_decide
theorem w2_b3 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 3 = true := by heavy_decide
theorem w2_b4 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 4 = true := by heavy_decide
theorem w2_b5 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 5 = true := by heavy_decide
theorem w2_b6 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 6 = true := by heavy_decide
theorem w2_b7 : MapBlock (srcOk w2.S0 128 128) (srcW w2.S0) map2 7 = true := by heavy_decide
theorem w2_map : MapOk (srcOk w2.S0 128 128) (srcW w2.S0) map2 = true :=
  mapOk_of_blocks w2_b0 w2_b1 w2_b2 w2_b3 w2_b4 w2_b5 w2_b6 w2_b7

theorem w2_src : Transpose.SrcAll w2.S0 128 128 = true := Transpose.srcAll_of_map w2_map

theorem w2_keeps : Transpose.Keeps w2.S0 stageKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
