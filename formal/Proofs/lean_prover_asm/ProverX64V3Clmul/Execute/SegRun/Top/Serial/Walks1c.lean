module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): part a1's walks from the stream's step (647) to `predict`'s loop (704 to 752)

The walk from each template (`sym_walk`, the literal jump table `jt`, the stops `stops`), and its
leaves checked (`ok*`: `leafOk`, by `decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wP0 := run code jt stops p0.i p0.S
sym_walk wPl := run code jt stops pl.i pl.S
sym_walk wPc := run code jt stops pc.i pc.S
sym_walk wPc2 := run code jt stops pc2.i pc2.S
sym_walk wPv := run code jt stops pv.i pv.S

/-! ## The leaves at their cuts (`leafOk`) -/

theorem okP0 : ((run code jt stops p0.i p0.S).getD []).all (leafOk p0) = true := by
  rw [wP0]; decide +kernel

theorem okPl : ((run code jt stops pl.i pl.S).getD []).all (leafOk pl) = true := by
  rw [wPl]; decide +kernel

theorem okPc : ((run code jt stops pc.i pc.S).getD []).all (leafOk pc) = true := by
  rw [wPc]; decide +kernel

theorem okPc2 : ((run code jt stops pc2.i pc2.S).getD []).all (leafOk pc2) = true := by
  rw [wPc2]; decide +kernel

theorem okPv : ((run code jt stops pv.i pv.S).getD []).all (leafOk pv) = true := by
  rw [wPv]; decide +kernel

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
