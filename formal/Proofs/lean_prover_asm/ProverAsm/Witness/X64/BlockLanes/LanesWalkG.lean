module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The gather (`29 → 206`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks map_ok)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wG := run code (jumpTable code) [s8At] wordAt gS

theorem wG_next : Transpose.NextOk blT wG.S0 (stageRegs 384) vregs8 32 640 = true := by heavy_decide

theorem wG_b0 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 0 = true := by heavy_decide
theorem wG_b1 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 1 = true := by heavy_decide
theorem wG_b2 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 2 = true := by heavy_decide
theorem wG_b3 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 3 = true := by heavy_decide
theorem wG_b4 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 4 = true := by heavy_decide
theorem wG_b5 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 5 = true := by heavy_decide
theorem wG_b6 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 6 = true := by heavy_decide
theorem wG_b7 : MapBlock (gOk wG.S0) (gatherSrc wG.S0) mapG 7 = true := by heavy_decide
theorem wG_map : MapOk (gOk wG.S0) (gatherSrc wG.S0) mapG = true :=
  mapOk_of_blocks wG_b0 wG_b1 wG_b2 wG_b3 wG_b4 wG_b5 wG_b6 wG_b7

theorem wG_src : GSrcAll wG.S0 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok wG_map (List.mem_range.mp hz) (List.mem_range.mp hc)).1

/-- The gather's leaf: RAX, R13 and RCX the ghosts, R9 the next word, the rest kept. -/
theorem wG_regs : wG.S0.reg .rax = some (.var 18) ∧ wG.S0.reg .r13 = some (.var 19) ∧
    wG.S0.reg .rcx = some (.var 27) ∧ wG.S0.reg .r9 = some (.bin .add .W64 (.var 18) (.lit 1)) ∧
    Transpose.Keeps wG.S0 [.rsi, .rdi, .rbp, .r12, .r15] = true := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
