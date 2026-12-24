module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s part a2 (x86-64): the walks from the templates (`A2.Cuts`)

One walk per template, to the next cuts (`stops`, `stopsD`, `stops2`). A walk that reaches a
division stops there (`stuck`); the walk after it (`…32`, `…64`) goes on from the state the
division leaves (`afterDiv`, its quotient and remainder the template's ghosts 283 to 286). The
walks from `hk` and `hp` stop at `vmovmskpd` (directive 1427), which the executor does not yet
step; `hq` (1428) goes on after it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

set_option Elab.async false

sym_walk wChk := run code jt stops chk.i chk.S
sym_walk wAw := run code jt stops aw.i aw.S
sym_walk wAm := run code jt stops am.i am.S
sym_walk wAv := run code jt stops av.i av.S
sym_walk wAq := run code jt stops aq.i aq.S
sym_walk wAo := run code jt stops ao.i ao.S
sym_walk wBj := run code jt stops bj.i bj.S
sym_walk wBm := run code jt stops bm.i bm.S
sym_walk wBv := run code jt stops bv.i bv.S
sym_walk wBo := run code jt stops bo.i bo.S
sym_walk wCmp := run code jt stops cmp.i cmp.S
sym_walk wBc := run code jt stops bc.i bc.S
sym_walk wF1 := run code jt stops f1.i f1.S
sym_walk wF2 := run code jt stops f2.i f2.S
sym_walk wTa := run code jt stops ta.i ta.S
sym_walk wHl := run code jt stops hl.i hl.S
sym_walk wFr := run code jt stops fr.i fr.S
sym_walk wFe := run code jt stops fe.i fe.S
sym_walk wFe2 := run code jt stops 1455 fe.S
sym_walk wHg := run code jt stops hg.i hg.S
sym_walk wHk := run code jt stops hk.i hk.S
sym_walk wHp := run code jt stops hp.i hp.S
sym_walk wDc := run code jt stops dc.i dc.S
sym_walk wD184 := run code jt stops d184.i d184.S
sym_walk wDp := run code jt stops dp.i dp.S
sym_walk wDp1 := run code jt stops dp1.i dp1.S
sym_walk wDp2 := run code jt stops dp2.i dp2.S
sym_walk wDp3 := run code jt stops dp3.i dp3.S
sym_walk wE0 := run code jt stops e0.i e0.S
sym_walk wE1 := run code jt stops e1.i e1.S
sym_walk wE2 := run code jt stops e2.i e2.S
sym_walk wE3 := run code jt stops e3.i e3.S
sym_walk wH0 := run code jt stops h0.i h0.S
sym_walk wH1 := run code jt stops h1.i h1.S
sym_walk wH2 := run code jt stops h2.i h2.S
sym_walk wH3 := run code jt stops h3.i h3.S
sym_walk wH4 := run code jt stops h4.i h4.S
sym_walk wHq := run code jt stops hq.i hq.S
sym_walk wBa := run code jt stops ba.i ba.S
sym_walk wBl := run code jt stops bl.i bl.S
sym_walk wBz := run code jt stops bz.i bz.S
sym_walk wBw := run code jt stops bw.i bw.S
sym_walk wBl32 := run code jt stopsD 1634 (afterDiv 283 284 wBl.S0)
sym_walk wBl64 := run code jt stopsD 1629 (afterDiv 283 284 wBl.S1)
sym_walk wBz32 := run code jt stopsD 1681 (afterDiv 283 284 wBz.S0)
sym_walk wBz64 := run code jt stopsD 1674 (afterDiv 283 284 wBz.S0)
sym_walk wBzE32 := run code jt stopsD 1703 (afterDiv 285 286 wBz.S1)
sym_walk wBzE64 := run code jt stopsD 1697 (afterDiv 285 286 wBz.S2)
sym_walk wBz32a := run code jt stopsD 1703 (afterDiv 285 286 wBz32.S0)
sym_walk wBz64a := run code jt stopsD 1703 (afterDiv 285 286 wBz64.S0)
sym_walk wBz32b := run code jt stopsD 1697 (afterDiv 285 286 wBz32.S1)
sym_walk wBl32a := run code jt stopsD 1614 (afterDiv 285 286 wBl32.S0)
sym_walk wBl32b := run code jt stopsD 1644 (afterDiv 285 286 wBl32.S0)
sym_walk wBl64a := run code jt stopsD 1614 (afterDiv 285 286 wBl64.S0)
sym_walk wBl64b := run code jt stopsD 1644 (afterDiv 285 286 wBl64.S0)
sym_walk wOw := run code jt stops2 ow.i ow.S
sym_walk wLk := run code jt stops2 lk.i lk.S
sym_walk wLg := run code jt stops2 lg.i lg.S
sym_walk wLb := run code jt stops2 lb.i lb.S
sym_walk wFs := run code jt stops2 fs.i fs.S
sym_walk wFs' := run code jt stops2 fs'.i fs'.S
sym_walk wFc := run code jt stops2 fc.i fc.S
sym_walk wFc' := run code jt stops2 fc'.i fc'.S
sym_walk wFp := run code jt stops2 fp.i fp.S
sym_walk wFp' := run code jt stops2 fp'.i fp'.S
sym_walk wRs0 := run code jt stops2 rs0.i rs0.S
sym_walk wRz := run code jt stops2 rz.i rz.S
sym_walk wEx := run code jt stops2 ex.i ex.S
sym_walk wRc := run code jt stops2 rc.i rc.S
sym_walk wRg := run code jt stops2 rg.i rg.S
sym_walk wRp := run code jt stops2 rp.i rp.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
