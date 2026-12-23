module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s zero error: the walks

`wZ` from `entry` to `ExecError::new`'s call (`S0`, the fault's tag `4` at `528(%rsp)`); `wZE`
after the call to the error exit (`S0`). The edges' checks are here (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (dirtyRs)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (afterErr exitErr limErr climErr resErr)

set_option Elab.async false

sym_walk wZ := run code jt [] entry.i entry.S

sym_walk wZE := run code jt [9807] 10505 (afterErr dirtyRs 10505).S


public section

theorem ok_ZErr :
    callOk2 [] [] resErr entry (afterErr dirtyRs 10505) 1 wZ.S0 limErr climErr [] = true ∧
    writesWithin wZ.S0 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all
      (covered [] (exOf [] resErr) entry (afterErr dirtyRs 10505)) = true ∧
    wZ.S0.reg .rsp = some (.ptr 0 0) ∧ wZ.S0.reg .rdi = some (.ptr 0 200) ∧
    wZ.S0.reg .rcx = some (.ptr 0 536) ∧ wZ.S0.reg .rsi = some (.var 31) := by decide +kernel

theorem ok_ZErr_tag : ∀ i < 4, findWrite 0 (536 + i) wZ.S0.mem = some (.lit 4, i) := by
  decide +kernel

theorem ok_ZExit : edgeOk2 [] (afterErr dirtyRs 10505) (exitErr dirtyRs 9807) 1 wZE.S0 [] = true ∧
    (afterErr dirtyRs 10505).dirty.all
      (covered [] [] (afterErr dirtyRs 10505) (exitErr dirtyRs 9807)) = true ∧
    wZE.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero
