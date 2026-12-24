module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts2
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): part a1's walks from `predict`'s ratio (798) on

The walk from each template (`sym_walk`, the literal jump table `jt`, the stops `stops`), and its
leaves checked (`ok*`: `leafOk`, by `decide +kernel` in the walk's own module).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wAg := run code jt stops ag.i ag.S
sym_walk wAgG := run code jt stops agG.i agG.S
sym_walk wAp := run code jt stops ap.i ap.S
sym_walk wPe := run code jt stops pe.i pe.S
sym_walk wPn := run code jt stops pn.i pn.S
sym_walk wPn1 := run code jt stops pn1.i pn1.S
sym_walk wPn2 := run code jt stops pn2.i pn2.S
sym_walk wPn3 := run code jt stops pn3.i pn3.S
sym_walk wPn4 := run code jt stops pn4.i pn4.S
sym_walk wPf := run code jt stops pf.i pf.S
sym_walk wPq := run code jt stops pq.i pq.S
sym_walk wQu := run code jt stops qu.i qu.S
sym_walk wQuT := run code jt stops quT.i quT.S
sym_walk wAg1589 := run code jt stops ag1589.i ag1589.S
sym_walk wAg4753 := run code jt stops ag4753.i ag4753.S
sym_walk wFr := run code jt stops fr.i fr.S
sym_walk wFr1 := run code jt stops fr1.i fr1.S
sym_walk wCe1 := run code jt stops ce1.i ce1.S
sym_walk wCe2 := run code jt stops ce2.i ce2.S
sym_walk wCe3 := run code jt stops ce3.i ce3.S
sym_walk wCe4 := run code jt stops ce4.i ce4.S

/-! ## The leaves at their cuts (`leafOk`) -/

theorem okAg : ((run code jt stops ag.i ag.S).getD []).all (leafOk ag) = true := by
  rw [wAg]; decide +kernel

theorem okAgG : ((run code jt stops agG.i agG.S).getD []).all (leafOk agG) = true := by
  rw [wAgG]; decide +kernel

theorem okAp : ((run code jt stops ap.i ap.S).getD []).all (leafOk ap) = true := by
  rw [wAp]; decide +kernel

theorem okPe : ((run code jt stops pe.i pe.S).getD []).all (leafOk pe) = true := by
  rw [wPe]; decide +kernel

theorem okPn : ((run code jt stops pn.i pn.S).getD []).all (leafOk pn) = true := by
  rw [wPn]; decide +kernel

theorem okPn1 : ((run code jt stops pn1.i pn1.S).getD []).all (leafOk pn1) = true := by
  rw [wPn1]; decide +kernel

theorem okPn2 : ((run code jt stops pn2.i pn2.S).getD []).all (leafOk pn2) = true := by
  rw [wPn2]; decide +kernel

theorem okPn3 : ((run code jt stops pn3.i pn3.S).getD []).all (leafOk pn3) = true := by
  rw [wPn3]; decide +kernel

theorem okPn4 : ((run code jt stops pn4.i pn4.S).getD []).all (leafOk pn4) = true := by
  rw [wPn4]; decide +kernel

theorem okPf : ((run code jt stops pf.i pf.S).getD []).all (leafOk pf) = true := by
  rw [wPf]; decide +kernel

theorem okPq : ((run code jt stops pq.i pq.S).getD []).all (leafOk pq) = true := by
  rw [wPq]; decide +kernel

theorem okQu : ((run code jt stops qu.i qu.S).getD []).all (leafOk qu) = true := by
  rw [wQu]; decide +kernel

theorem okQuT : ((run code jt stops quT.i quT.S).getD []).all (leafOk quT) = true := by
  rw [wQuT]; decide +kernel

theorem okAg1589 : ((run code jt stops ag1589.i ag1589.S).getD []).all (leafOk ag1589) = true := by
  rw [wAg1589]; decide +kernel

theorem okAg4753 : ((run code jt stops ag4753.i ag4753.S).getD []).all (leafOk ag4753) = true := by
  rw [wAg4753]; decide +kernel

theorem okFr : ((run code jt stops fr.i fr.S).getD []).all (leafOk fr) = true := by
  rw [wFr]; decide +kernel

theorem okFr1 : ((run code jt stops fr1.i fr1.S).getD []).all (leafOk fr1) = true := by
  rw [wFr1]; decide +kernel

theorem okCe1 : ((run code jt stops ce1.i ce1.S).getD []).all (leafOk ce1) = true := by
  rw [wCe1]; decide +kernel

theorem okCe2 : ((run code jt stops ce2.i ce2.S).getD []).all (leafOk ce2) = true := by
  rw [wCe2]; decide +kernel

theorem okCe3 : ((run code jt stops ce3.i ce3.S).getD []).all (leafOk ce3) = true := by
  rw [wCe3]; decide +kernel

theorem okCe4 : ((run code jt stops ce4.i ce4.S).getD []).all (leafOk ce4) = true := by
  rw [wCe4]; decide +kernel

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
