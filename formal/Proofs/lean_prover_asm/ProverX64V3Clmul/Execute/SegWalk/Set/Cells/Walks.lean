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
entry (`S0`), and `ExecError::new` (`S1`). After the call (`wE`) the niche test's two leaves: the
error exit (`S0`) and the fall-through the precondition excludes (`S1`). The leaves' checks of
the cells kit (`EdgeOk`, `CallOk`, `ExitOk`) are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr limErr EdgeOk CallOk ExitOk)

set_option Elab.async false

sym_walk wA := run code jt [exitPut.i] entry.i entry.S

sym_walk wE := run code jt [10452, exitPut.i] 4663 (afterErr dirtyRs 4663).S

@[expose] public section

/-- `64(%rsp)`'s store (`c`, or the error's `u32` on `wE`'s path). -/
def limAc : List (Nat × Nat × Nat) := [(0, 72, 80)]

end

public section

theorem ok_AX : EdgeOk cw entry exitPut wA.S0 limAc := by decide +kernel

theorem ok_AErr : CallOk dirtyRs entry 4663 wA.S1 (limErr ++ limAc) := by decide +kernel

theorem ok_E : ExitOk dirtyRs 4663 10452 wE.S0 limAc 64 (.word 64) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
