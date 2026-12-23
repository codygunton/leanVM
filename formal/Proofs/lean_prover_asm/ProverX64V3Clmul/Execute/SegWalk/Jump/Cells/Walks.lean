module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: the walks from the cuts

Each cell's walk (`wA` from the entry, `wB` from `cutB`, `wC` from `cutC`) has two leaves: the
cell below `MAX_CELLS`, on to the next cut (`S0`), and `ExecError::new` (`S1`, the call's return
slot, the fault's tag `6` at `528(%rsp)`). After the call (`wEA`, `wEB`, `wEC`) the niche test's
two leaves: the error exit (`S0`) and the fall-through the precondition excludes (`S1`). The
edges' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (afterErr exitErr limErr climErr resErr)

set_option Elab.async false

sym_walk wA := run code jt [cutB.i] entry.i entry.S

sym_walk wB := run code jt [cutC.i] cutB.i cutB.S

sym_walk wC := run code jt [exitReads.i] cutC.i cutC.S

sym_walk wEA := run code jt [9593, cutB.i] 4794 (afterErr 4794).S

sym_walk wEB := run code jt [9660, cutC.i] 4810 (afterErr 4810).S

sym_walk wEC := run code jt [10464, exitReads.i] 4826 (afterErr 4826).S

public section

/-! ## `ac` -/

theorem ok_AB : edgeOk2 [] entry cutB 1 wA.S0 [] = true ∧
    entry.dirty.all (covered [] [] entry cutB) = true := by decide +kernel

theorem ok_AErr :
    callOk2 [] [] resErr entry (afterErr 4794) 1 wA.S1 limErr climErr [] = true ∧
    writesWithin wA.S1 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all
      (covered [] (exOf [] resErr) entry (afterErr 4794)) = true ∧
    wA.S1.reg .rsp = some (.ptr 0 0) ∧ wA.S1.reg .rdi = some (.ptr 0 200) ∧
    wA.S1.reg .rcx = some (.ptr 0 536) ∧ wA.S1.reg .rsi = some (.var 31) ∧
    wA.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_AErr_tag : ∀ i < 4, findWrite 0 (536 + i) wA.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_EAExit : edgeOk2 [] (afterErr 4794) (exitErr 9593) 1 wEA.S0 [] = true ∧
    (afterErr 4794).dirty.all (covered [] [] (afterErr 4794) (exitErr 9593)) = true := by
  decide +kernel

theorem ok_EARegs : exitSyms 9593 wEA.S0 = true := by decide +kernel

/-! ## `ad` -/

theorem ok_BC : edgeOk2 [] cutB cutC 1 wB.S0 [] = true ∧
    cutB.dirty.all (covered [] [] cutB cutC) = true := by decide +kernel

theorem ok_BErr : callOk2 [] [] resErr cutB (afterErr 4810) 1 wB.S1 limErr climErr [] = true ∧
    writesWithin wB.S1 limErr = true ∧
    (cutB.dirty ++ limErr ++ climErr).all
      (covered [] (exOf [] resErr) cutB (afterErr 4810)) = true ∧
    wB.S1.reg .rsp = some (.ptr 0 0) ∧ wB.S1.reg .rdi = some (.ptr 0 200) ∧
    wB.S1.reg .rcx = some (.ptr 0 536) ∧ wB.S1.reg .rsi = some (.var 31) ∧
    wB.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_BErr_tag : ∀ i < 4, findWrite 0 (536 + i) wB.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_EBExit : edgeOk2 [] (afterErr 4810) (exitErr 9660) 1 wEB.S0 [] = true ∧
    (afterErr 4810).dirty.all (covered [] [] (afterErr 4810) (exitErr 9660)) = true := by
  decide +kernel

theorem ok_EBRegs : exitSyms 9660 wEB.S0 = true := by decide +kernel

/-! ## `af` -/

theorem ok_CX : edgeOk2 [] cutC exitReads 1 wC.S0 [] = true ∧
    cutC.dirty.all (covered [] [] cutC exitReads) = true := by decide +kernel

theorem ok_CErr :
    callOk2 [] [] resErr cutC (afterErr 4826) 1 wC.S1 limErr climErr [] = true ∧
    writesWithin wC.S1 limErr = true ∧
    (cutC.dirty ++ limErr ++ climErr).all
      (covered [] (exOf [] resErr) cutC (afterErr 4826)) = true ∧
    wC.S1.reg .rsp = some (.ptr 0 0) ∧ wC.S1.reg .rdi = some (.ptr 0 200) ∧
    wC.S1.reg .rcx = some (.ptr 0 536) ∧ wC.S1.reg .rsi = some (.var 31) ∧
    wC.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_CErr_tag : ∀ i < 4, findWrite 0 (536 + i) wC.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_ECExit : edgeOk2 [] (afterErr 4826) (exitErr 10464) 1 wEC.S0 [] = true ∧
    (afterErr 4826).dirty.all (covered [] [] (afterErr 4826) (exitErr 10464)) = true := by
  decide +kernel

theorem ok_ECRegs : exitSyms 10464 wEC.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Cells
