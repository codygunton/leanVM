module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the walks from the cuts

Each cell's walk (`wA` from the entry, `wB` from `cutB`, `wC` from `cutC`) has two leaves: the
cell below `MAX_CELLS`, on to the next cut (`S0`), and `ExecError::new` (`S1`, the call's return
slot, the fault's tag `6` at `528(%rsp)`, its site's capacity the memory result `40`). After the
call (`wEA`, `wEB`, `wEC`) the niche test's two leaves: the error exit (`S0`) and the fall-through
the precondition excludes (`S1`). The edges' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wA := run code jt [cutB.i] entry.i entry.S

sym_walk wB := run code jt [cutC.i] cutB.i cutB.S

sym_walk wC := run code jt [exitBack.i] cutC.i cutC.S

sym_walk wEA := run code jt [9660, cutB.i] 4523 (afterErr 4523).S

sym_walk wEB := run code jt [9927, cutC.i] 4541 (afterErr 4541).S

sym_walk wEC := run code jt [9884, exitBack.i] 4560 (afterErr 4560).S

@[expose] public section

/-- The tag's store to `112(%rsp)`. -/
def limTag : List (Nat × Nat × Nat) := [(0, 120, 121)]

/-- `48(%rsp)`'s store (`ac`, or the error's word on `wEC`'s path). -/
def limAc : List (Nat × Nat × Nat) := [(0, 56, 64)]

/-- `ExecError::new`'s call: the return slot and the fault's tag; the error's 104 bytes. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40)]

end

public section

/-! ## `aa` -/

theorem ok_AB : edgeOk2 [] entry cutB 1 wA.S0 limTag = true ∧
    (entry.dirty ++ limTag).all (covered [] [] entry cutB) = true := by decide +kernel

theorem ok_AErr :
    callOk2 [] [] resErr entry (afterErr 4523) 1 wA.S1 (limErr ++ limTag) climErr [] = true ∧
    writesWithin wA.S1 (limErr ++ limTag) = true ∧
    (entry.dirty ++ (limErr ++ limTag) ++ climErr).all
      (covered [] (exOf [] resErr) entry (afterErr 4523)) = true ∧
    wA.S1.reg .rsp = some (.ptr 0 0) ∧ wA.S1.reg .rdi = some (.ptr 0 200) ∧
    wA.S1.reg .rcx = some (.ptr 0 536) ∧ wA.S1.reg .rsi = some (.var 31) ∧
    wA.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_AErr_tag : ∀ i < 4, findWrite 0 (536 + i) wA.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_EAExit : edgeOk2 [] (afterErr 4523) (exitErr 9660) 1 wEA.S0 [] = true ∧
    (afterErr 4523).dirty.all (covered [] [] (afterErr 4523) (exitErr 9660)) = true := by
  decide +kernel

theorem ok_EARegs : exitSyms 9660 wEA.S0 = true := by decide +kernel

/-! ## `ab` -/

theorem ok_BC : edgeOk2 [] cutB cutC 1 wB.S0 [] = true ∧
    cutB.dirty.all (covered [] [] cutB cutC) = true := by decide +kernel

theorem ok_BErr : callOk2 [] [] resErr cutB (afterErr 4541) 1 wB.S1 limErr climErr [] = true ∧
    writesWithin wB.S1 limErr = true ∧
    (cutB.dirty ++ limErr ++ climErr).all
      (covered [] (exOf [] resErr) cutB (afterErr 4541)) = true ∧
    wB.S1.reg .rsp = some (.ptr 0 0) ∧ wB.S1.reg .rdi = some (.ptr 0 200) ∧
    wB.S1.reg .rcx = some (.ptr 0 536) ∧ wB.S1.reg .rsi = some (.var 31) ∧
    wB.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_BErr_tag : ∀ i < 4, findWrite 0 (536 + i) wB.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_EBExit : edgeOk2 [] (afterErr 4541) (exitErr 9927) 1 wEB.S0 [] = true ∧
    (afterErr 4541).dirty.all (covered [] [] (afterErr 4541) (exitErr 9927)) = true := by
  decide +kernel

theorem ok_EBRegs : exitSyms 9927 wEB.S0 = true := by decide +kernel

/-! ## `ac` -/

theorem ok_CX : edgeOk2 [] cutC exitBack 1 wC.S0 limAc = true ∧
    (cutC.dirty ++ limAc).all (covered [] [] cutC exitBack) = true := by decide +kernel

theorem ok_CErr :
    callOk2 [] [] resErr cutC (afterErr 4560) 1 wC.S1 (limErr ++ limAc) climErr [] = true ∧
    writesWithin wC.S1 (limErr ++ limAc) = true ∧
    (cutC.dirty ++ (limErr ++ limAc) ++ climErr).all
      (covered [] (exOf [] resErr) cutC (afterErr 4560)) = true ∧
    wC.S1.reg .rsp = some (.ptr 0 0) ∧ wC.S1.reg .rdi = some (.ptr 0 200) ∧
    wC.S1.reg .rcx = some (.ptr 0 536) ∧ wC.S1.reg .rsi = some (.var 31) ∧
    wC.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_CErr_tag : ∀ i < 4, findWrite 0 (536 + i) wC.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_ECExit : edgeOk2 [] (afterErr 4560) (exitErr 9884) 1 wEC.S0 limAc = true ∧
    ((afterErr 4560).dirty ++ limAc).all (covered [] [] (afterErr 4560) (exitErr 9884)) = true := by
  decide +kernel

theorem ok_ECRegs : exitSyms 9884 wEC.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
