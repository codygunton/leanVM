module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the walks from the cuts

The cell's walk (`wA` from the entry) has two leaves: the cell below `MAX_CELLS`, on to `put`'s
entry (`S0`), and `ExecError::new` (`S1`, the call's return slot, the fault's tag `6` at
`528(%rsp)`, its site's capacity the memory result `40`). After the call (`wE`) the niche test's
two leaves: the error exit (`S0`) and the fall-through the precondition excludes (`S1`). The
edges' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wA := run code jt [exitPut.i] entry.i entry.S

sym_walk wE := run code jt [10452, exitPut.i] 4663 afterErr.S

@[expose] public section

/-- `64(%rsp)`'s store (`c`, or the error's `u32` on `wE`'s path). -/
def limAc : List (Nat × Nat × Nat) := [(0, 72, 80)]

/-- `ExecError::new`'s call: the return slot and the fault's tag; the error's 104 bytes. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40)]

end

public section

theorem ok_AX : edgeOk2 [] entry exitPut 1 wA.S0 limAc = true ∧
    (entry.dirty ++ limAc).all (covered [] [] entry exitPut) = true := by decide +kernel

theorem ok_AErr :
    callOk2 [] [] resErr entry afterErr 1 wA.S1 (limErr ++ limAc) climErr [] = true ∧
    writesWithin wA.S1 (limErr ++ limAc) = true ∧
    (entry.dirty ++ (limErr ++ limAc) ++ climErr).all
      (covered [] (exOf [] resErr) entry afterErr) = true ∧
    wA.S1.reg .rsp = some (.ptr 0 0) ∧ wA.S1.reg .rdi = some (.ptr 0 200) ∧
    wA.S1.reg .rcx = some (.ptr 0 536) ∧ wA.S1.reg .rsi = some (.var 31) ∧
    wA.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_AErr_tag : ∀ i < 4, findWrite 0 (536 + i) wA.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_EExit : edgeOk2 [] afterErr exitErr 1 wE.S0 limAc = true ∧
    (afterErr.dirty ++ limAc).all (covered [] [] afterErr exitErr) = true := by
  decide +kernel

theorem ok_ERegs : exitSyms wE.S0 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
