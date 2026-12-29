module

public import ProverAsm.Witness.X64.BlockLanes.LanesStage
public meta import ProverAsm.Witness.X64.BlockLanes.LanesStage
public import ProverAsm.Witness.X64.Transpose.Rows
public meta import ProverAsm.Witness.X64.Transpose.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# The fix, `transpose4` and the stores (`317 → 462`)

In a module of its own, and its map checked in blocks of eight words (`MapBlock`), to bound the
memory of its kernel checks (`ProverAsm.Witness.X64.BlockLanes.LanesWalks`).
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open Transpose (MapOk MapBlock mapOk_of_blocks map_ok)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wFix := run code (jumpTable code) [latchAt, fail1At, fail2At] fixAt fS

theorem wFix_b0 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 0 = true := by heavy_decide
theorem wFix_b1 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 1 = true := by heavy_decide
theorem wFix_b2 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 2 = true := by heavy_decide
theorem wFix_b3 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 3 = true := by heavy_decide
theorem wFix_b4 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 4 = true := by heavy_decide
theorem wFix_b5 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 5 = true := by heavy_decide
theorem wFix_b6 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 6 = true := by heavy_decide
theorem wFix_b7 : MapBlock (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix 7 = true := by heavy_decide
theorem wFix_map : MapOk (dstOk wFix.S2) (dstSrcW wFix.S2) mapFix = true :=
  mapOk_of_blocks wFix_b0 wFix_b1 wFix_b2 wFix_b3 wFix_b4 wFix_b5 wFix_b6 wFix_b7

theorem wFix_src : DstSrcAll wFix.S2 = true :=
  List.all_eq_true.mpr fun _ hz ↦ List.all_eq_true.mpr fun _ hc ↦
    (map_ok wFix_map (List.mem_range.mp hz) (List.mem_range.mp hc)).1

/-- The fix's leaf at the latch: RSP the frame, the registers kept, the writes in the frame's bytes
`[32, 128)` and the destination run. -/
theorem wFix_leaf : wFix.S2.reg .rsp = some (.ptr 0 0) ∧
    Transpose.Keeps wFix.S2 [.rcx, .rbp, .r9, .r13, .r15] = true ∧
    (∀ p ∈ ptrRegs, wFix.S2.reg p.1 = some p.2) ∧ wFix.S2.reg .rsi = some (.var 22) ∧
    wFix.S2.reg .rdi = some (.var 21) ∧ wFix.S2.reg .r12 = some (.var 20) ∧
    writesWithin wFix.S2 [(0, 32, 128), (dstRegion, 0, 512)] = true := by heavy_decide

end

end ProverAsm.Witness.X64.BlockLanes
