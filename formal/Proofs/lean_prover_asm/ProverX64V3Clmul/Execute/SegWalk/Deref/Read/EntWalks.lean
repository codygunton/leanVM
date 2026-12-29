module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.EntCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.EntCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the cell `a1`'s walks and checks
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr limErr EdgeOk CallOk ExitOk)

set_option Elab.async false

sym_walk wEnt := run code jt0 [entB.i] ent.i ent.S

sym_walk wEntE := run code jt0 [9660, entB.i] 4615 (afterErr dl0 4615).S

public section

theorem ok_ent : EdgeOk cw0 ent entB wEnt.S0 limMode := by decide +kernel

theorem ok_entErr : CallOk dl0 ent 4615 wEnt.S1 (limErr ++ limMode) := by decide +kernel

theorem ok_entE : ExitOk dl0 4615 9660 wEntE.S0 [] 48 (.reg .r12) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
