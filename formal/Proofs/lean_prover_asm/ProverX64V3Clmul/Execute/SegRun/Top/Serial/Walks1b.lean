module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): part a1's walks from the walk to iteration 2 (373) to the cursors' steps (642)

The walk from each template (`sym_walk`, the literal jump table `jt`, the stops `stops`), and its
leaves checked (`ok*`: `leafOk`, by `decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wW3 := run code jt stops w3.i w3.S
sym_walk wA2m := run code jt stops a2m.i a2m.S
sym_walk wA2v := run code jt stops a2v.i a2v.S
sym_walk wA2q := run code jt stops a2q.i a2q.S
sym_walk wA2o := run code jt stops a2o.i a2o.S
sym_walk wA2u := run code jt stops a2u.i a2u.S
sym_walk wA2j := run code jt stops a2j.i a2j.S
sym_walk wD0 := run code jt stops d0.i d0.S
sym_walk wDm := run code jt stops dm.i dm.S
sym_walk wDm2 := run code jt stops dm2.i dm2.S
sym_walk wDl := run code jt stops dl.i dl.S
sym_walk wDr := run code jt stops dr.i dr.S
sym_walk wDs := run code jt stops ds.i ds.S
sym_walk wDj := run code jt stops dj.i dj.S

/-! ## The leaves at their cuts (`leafOk`) -/

theorem okW3 : ((run code jt stops w3.i w3.S).getD []).all (leafOk w3) = true := by
  rw [wW3]; decide +kernel

theorem okA2m : ((run code jt stops a2m.i a2m.S).getD []).all (leafOk a2m) = true := by
  rw [wA2m]; decide +kernel

theorem okA2v : ((run code jt stops a2v.i a2v.S).getD []).all (leafOk a2v) = true := by
  rw [wA2v]; decide +kernel

theorem okA2q : ((run code jt stops a2q.i a2q.S).getD []).all (leafOk a2q) = true := by
  rw [wA2q]; decide +kernel

theorem okA2o : ((run code jt stops a2o.i a2o.S).getD []).all (leafOk a2o) = true := by
  rw [wA2o]; decide +kernel

theorem okA2u : ((run code jt stops a2u.i a2u.S).getD []).all (leafOk a2u) = true := by
  rw [wA2u]; decide +kernel

theorem okA2j : ((run code jt stops a2j.i a2j.S).getD []).all (leafOk a2j) = true := by
  rw [wA2j]; decide +kernel

theorem okD0 : ((run code jt stops d0.i d0.S).getD []).all (leafOk d0) = true := by
  rw [wD0]; decide +kernel

theorem okDm : ((run code jt stops dm.i dm.S).getD []).all (leafOk dm) = true := by
  rw [wDm]; decide +kernel

theorem okDm2 : ((run code jt stops dm2.i dm2.S).getD []).all (leafOk dm2) = true := by
  rw [wDm2]; decide +kernel

theorem okDl : ((run code jt stops dl.i dl.S).getD []).all (leafOk dl) = true := by
  rw [wDl]; decide +kernel

theorem okDr : ((run code jt stops dr.i dr.S).getD []).all (leafOk dr) = true := by
  rw [wDr]; decide +kernel

theorem okDs : ((run code jt stops ds.i ds.S).getD []).all (leafOk ds) = true := by
  rw [wDs]; decide +kernel

theorem okDj : ((run code jt stops dj.i dj.S).getD []).all (leafOk dj) = true := by
  rw [wDj]; decide +kernel


end ProverX64V3Clmul.Execute.SegRun.Top.Serial
