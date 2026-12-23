module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a3`: the walks and their checks
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr limErr EdgeOk CallOk ExitOk)

set_option Elab.async false

sym_walk wA := run code jt [exitW.i] entry.i entry.S

sym_walk wE := run code jt [9884, exitW.i] 6498 (afterErr dirtyA3 6498).S

@[expose] public section

/-- `48(%rsp)`'s store (`a3`, or the error's `u32` on `wE`'s path). -/
def lim48 : List (Nat × Nat × Nat) := [(0, 56, 64)]

end

public section

theorem ok_AX : EdgeOk cw entry exitW wA.S0 lim48 := by decide +kernel

theorem ok_AErr : CallOk dirtyA3 entry 6498 wA.S1 (limErr ++ lim48) := by decide +kernel

theorem ok_E : ExitOk dirtyA3 6498 9884 wE.S0 lim48 48 (.word 48) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A3
