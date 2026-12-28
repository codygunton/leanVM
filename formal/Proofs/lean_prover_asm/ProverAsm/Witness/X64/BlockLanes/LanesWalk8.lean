module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The swap loop for `j = 8` (`206 → 235`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks srcOk)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk w8 := run code (jumpTable code) [s4At] s8At (sS 384 vregs8)

theorem w8_next : Transpose.NextOk blT w8.S0 (stageRegs 256) [] 128 640 = true := by heavy_decide

theorem w8_b0 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 0 = true := by heavy_decide
theorem w8_b1 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 1 = true := by heavy_decide
theorem w8_b2 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 2 = true := by heavy_decide
theorem w8_b3 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 3 = true := by heavy_decide
theorem w8_b4 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 4 = true := by heavy_decide
theorem w8_b5 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 5 = true := by heavy_decide
theorem w8_b6 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 6 = true := by heavy_decide
theorem w8_b7 : MapBlock (srcOk w8.S0 128 128) (srcW w8.S0) map8 7 = true := by heavy_decide
theorem w8_map : MapOk (srcOk w8.S0 128 128) (srcW w8.S0) map8 = true :=
  mapOk_of_blocks w8_b0 w8_b1 w8_b2 w8_b3 w8_b4 w8_b5 w8_b6 w8_b7

theorem w8_src : Transpose.SrcAll w8.S0 128 128 = true := Transpose.srcAll_of_map w8_map

theorem w8_keeps : Transpose.Keeps w8.S0 stageKeep = true := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
