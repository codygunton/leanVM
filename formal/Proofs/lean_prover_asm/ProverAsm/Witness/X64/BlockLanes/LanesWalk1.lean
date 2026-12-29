module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The swap loop for `j = 1` (`308 → 317`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks srcOk)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk w1 := run code (jumpTable code) [fixAt] s1At (sS 160)

theorem w1_end : Transpose.EndOk blT w1.S0 128 640 = true := by heavy_decide

theorem w1_b0 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 0 = true := by heavy_decide
theorem w1_b1 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 1 = true := by heavy_decide
theorem w1_b2 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 2 = true := by heavy_decide
theorem w1_b3 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 3 = true := by heavy_decide
theorem w1_b4 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 4 = true := by heavy_decide
theorem w1_b5 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 5 = true := by heavy_decide
theorem w1_b6 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 6 = true := by heavy_decide
theorem w1_b7 : MapBlock (srcOk w1.S0 128 128) (srcW w1.S0) map1 7 = true := by heavy_decide
theorem w1_map : MapOk (srcOk w1.S0 128 128) (srcW w1.S0) map1 = true :=
  mapOk_of_blocks w1_b0 w1_b1 w1_b2 w1_b3 w1_b4 w1_b5 w1_b6 w1_b7

theorem w1_src : Transpose.SrcAll w1.S0 128 128 = true := Transpose.srcAll_of_map w1_map

theorem w1_keeps : Transpose.Keeps w1.S0 stageKeep = true ∧
    ∀ p ∈ ptrRegs, w1.S0.reg p.1 = some p.2 := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
