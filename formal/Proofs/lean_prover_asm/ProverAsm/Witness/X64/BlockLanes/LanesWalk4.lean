module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The swap loop for `j = 4` (`235 → 277`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks srcOk)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk w4 := run code (jumpTable code) [s2At] s4At (sS 256)

theorem w4_next : Transpose.NextOk blT w4.S0 (stageRegs 192) [] 128 640 = true := by heavy_decide

theorem w4_b0 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 0 = true := by heavy_decide
theorem w4_b1 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 1 = true := by heavy_decide
theorem w4_b2 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 2 = true := by heavy_decide
theorem w4_b3 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 3 = true := by heavy_decide
theorem w4_b4 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 4 = true := by heavy_decide
theorem w4_b5 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 5 = true := by heavy_decide
theorem w4_b6 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 6 = true := by heavy_decide
theorem w4_b7 : MapBlock (srcOk w4.S0 128 128) (srcW w4.S0) map4 7 = true := by heavy_decide
theorem w4_map : MapOk (srcOk w4.S0 128 128) (srcW w4.S0) map4 = true :=
  mapOk_of_blocks w4_b0 w4_b1 w4_b2 w4_b3 w4_b4 w4_b5 w4_b6 w4_b7

theorem w4_src : Transpose.SrcAll w4.S0 128 128 = true := Transpose.srcAll_of_map w4_map

theorem w4_keeps : Transpose.Keeps w4.S0 stageKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
