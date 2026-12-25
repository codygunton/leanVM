module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: the walks from the cuts

Each cell's walk (`wA` from the entry, `wB` from `cutB`, `wC` from `cutC`) has two leaves: the
cell below `MAX_CELLS`, on to the next cut (`S0`), and `ExecError::new` (`S1`). After the call
(`wEA`, `wEB`, `wEC`) the niche test's two leaves: the error exit (`S0`) and the fall-through the
precondition excludes (`S1`). The leaves' checks of the cells kit (`EdgeOk`, `CallOk`, `ExitOk`)
are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (dirtyRs)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr limErr EdgeOk CallOk ExitOk)

set_option Elab.async false

sym_walk wA := run code jt [cutB.i] entry.i entry.S

sym_walk wB := run code jt [cutC.i] cutB.i cutB.S

sym_walk wC := run code jt [exitReads.i] cutC.i cutC.S

sym_walk wEA := run code jt [9593, cutB.i] 4794 (afterErr dirtyRs 4794).S

sym_walk wEB := run code jt [9660, cutC.i] 4810 (afterErr dirtyRs 4810).S

sym_walk wEC := run code jt [10464, exitReads.i] 4826 (afterErr dirtyRs 4826).S

public section

/-! ## `ac` -/

theorem ok_AB : EdgeOk [] entry cutB wA.S0 [] := by decide +kernel

theorem ok_AErr : CallOk dirtyRs entry 4794 wA.S1 limErr := by decide +kernel

theorem ok_EA : ExitOk dirtyRs 4794 9593 wEA.S0 [] 48 (.reg .rbx) := by decide +kernel

/-! ## `ad` -/

theorem ok_BC : EdgeOk [] cutB cutC wB.S0 [] := by decide +kernel

theorem ok_BErr : CallOk dirtyRs cutB 4810 wB.S1 limErr := by decide +kernel

theorem ok_EB : ExitOk dirtyRs 4810 9660 wEB.S0 [] 48 (.reg .r12) := by decide +kernel

/-! ## `af` -/

theorem ok_CX : EdgeOk [] cutC exitReads wC.S0 [] := by decide +kernel

theorem ok_CErr : CallOk dirtyRs cutC 4826 wC.S1 limErr := by decide +kernel

theorem ok_EC : ExitOk dirtyRs 4826 10464 wEC.S0 [] 48 (.reg .r14) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Cells
