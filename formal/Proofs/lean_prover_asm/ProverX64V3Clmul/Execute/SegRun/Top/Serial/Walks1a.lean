module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): part a1's walks from the loop's head (44) to `frame1` (339, 349)

The walk from each template (`sym_walk`, the literal jump table `jt`, the stops `stops`), and its
leaves checked (`ok*`: `leafOk`, by `decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wHead := run code jt stops head.i head.S
sym_walk wW1 := run code jt stops w1.i w1.S
sym_walk wW1m := run code jt stops w1m.i w1m.S
sym_walk wW1l := run code jt stops w1l.i w1l.S
sym_walk wW1s := run code jt stops w1s.i w1s.S
sym_walk wW2 := run code jt stops w2.i w2.S
sym_walk wA1m := run code jt stops a1m.i a1m.S
sym_walk wA1v := run code jt stops a1v.i a1v.S
sym_walk wA1q := run code jt stops a1q.i a1q.S
sym_walk wA1o := run code jt stops a1o.i a1o.S
sym_walk wA1u := run code jt stops a1u.i a1u.S
sym_walk wA1j := run code jt stops a1j.i a1j.S
sym_walk wF1m := run code jt stops f1m.i f1m.S
sym_walk wF1l := run code jt stops f1l.i f1l.S
sym_walk wF1c := run code jt stops f1c.i f1c.S

/-! ## The leaves at their cuts (`leafOk`) -/

theorem okHead : ((run code jt stops head.i head.S).getD []).all (leafOk head) = true := by
  rw [wHead]; decide +kernel

theorem okW1 : ((run code jt stops w1.i w1.S).getD []).all (leafOk w1) = true := by
  rw [wW1]; decide +kernel

theorem okW1m : ((run code jt stops w1m.i w1m.S).getD []).all (leafOk w1m) = true := by
  rw [wW1m]; decide +kernel

theorem okW1l : ((run code jt stops w1l.i w1l.S).getD []).all (leafOk w1l) = true := by
  rw [wW1l]; decide +kernel

theorem okW1s : ((run code jt stops w1s.i w1s.S).getD []).all (leafOk w1s) = true := by
  rw [wW1s]; decide +kernel

theorem okW2 : ((run code jt stops w2.i w2.S).getD []).all (leafOk w2) = true := by
  rw [wW2]; decide +kernel

theorem okA1m : ((run code jt stops a1m.i a1m.S).getD []).all (leafOk a1m) = true := by
  rw [wA1m]; decide +kernel

theorem okA1v : ((run code jt stops a1v.i a1v.S).getD []).all (leafOk a1v) = true := by
  rw [wA1v]; decide +kernel

theorem okA1q : ((run code jt stops a1q.i a1q.S).getD []).all (leafOk a1q) = true := by
  rw [wA1q]; decide +kernel

theorem okA1o : ((run code jt stops a1o.i a1o.S).getD []).all (leafOk a1o) = true := by
  rw [wA1o]; decide +kernel

theorem okA1u : ((run code jt stops a1u.i a1u.S).getD []).all (leafOk a1u) = true := by
  rw [wA1u]; decide +kernel

theorem okA1j : ((run code jt stops a1j.i a1j.S).getD []).all (leafOk a1j) = true := by
  rw [wA1j]; decide +kernel

theorem okF1m : ((run code jt stops f1m.i f1m.S).getD []).all (leafOk f1m) = true := by
  rw [wF1m]; decide +kernel

theorem okF1l : ((run code jt stops f1l.i f1l.S).getD []).all (leafOk f1l) = true := by
  rw [wF1l]; decide +kernel

theorem okF1c : ((run code jt stops f1c.i f1c.S).getD []).all (leafOk f1c) = true := by
  rw [wF1c]; decide +kernel


end ProverX64V3Clmul.Execute.SegRun.Top.Serial
