module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the walks from the cuts

Each cell's walk (`wA` from the entry, `wB` from `cutB`, `wC` from `cutC`) has two leaves: the
cell below `MAX_CELLS`, on to the next cut (`S0`), and `ExecError::new` (`S1`). After the call
(`wEA`, `wEB`, `wEC`) the niche test's two leaves: the error exit (`S0`) and the fall-through
the precondition excludes (`S1`). The leaves' checks of the cells kit (`EdgeOk`, `CallOk`,
`ExitOk`) are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr limErr EdgeOk CallOk ExitOk)

set_option Elab.async false

sym_walk wA := run code jt [cutB.i] entry.i entry.S

sym_walk wB := run code jt [cutC.i] cutB.i cutB.S

sym_walk wC := run code jt [exitBack.i] cutC.i cutC.S

sym_walk wEA := run code jt [9660, cutB.i] 4523 (afterErr dirtyRs 4523).S

sym_walk wEB := run code jt [9927, cutC.i] 4541 (afterErr dirtyRs 4541).S

sym_walk wEC := run code jt [9884, exitBack.i] 4560 (afterErr dirtyRs 4560).S

@[expose] public section

/-- The tag's store to `112(%rsp)`. -/
def limTag : List (Nat × Nat × Nat) := [(0, 120, 121)]

/-- `48(%rsp)`'s store (`ac`, or the error's `u32` on `wEC`'s path). -/
def limAc : List (Nat × Nat × Nat) := [(0, 56, 64)]

end

public section

/-! ## `aa` -/

theorem ok_AB : EdgeOk cw entry cutB wA.S0 limTag := by decide +kernel

theorem ok_AErr : CallOk dirtyRs entry 4523 wA.S1 (limErr ++ limTag) := by decide +kernel

theorem ok_EA : ExitOk dirtyRs 4523 9660 wEA.S0 [] 48 (.reg .r12) := by decide +kernel

/-! ## `ab` -/

theorem ok_BC : EdgeOk cw cutB cutC wB.S0 [] := by decide +kernel

theorem ok_BErr : CallOk dirtyRs cutB 4541 wB.S1 limErr := by decide +kernel

theorem ok_EB : ExitOk dirtyRs 4541 9927 wEB.S0 [] 48 (.reg .rbp) := by decide +kernel

/-! ## `ac` -/

theorem ok_CX : EdgeOk cw cutC exitBack wC.S0 limAc := by decide +kernel

theorem ok_CErr : CallOk dirtyRs cutC 4560 wC.S1 (limErr ++ limAc) := by decide +kernel

theorem ok_EC : ExitOk dirtyRs 4560 9884 wEC.S0 limAc 48 (.word 48) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
