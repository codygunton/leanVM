module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.DecideFast

/-!
# `segments::run`'s part a2 (x86-64): the walks from the templates (`A2.Cuts`)

One walk per template, to the next cuts (`stops`, `stopsD`, `stops2`). A walk that reaches a
division stops there (`stuck`); the walk after it (`…32`, `…64`) goes on from the state the
division leaves (`afterDiv`, its quotient and remainder the template's ghosts 283 to 286).

Then each walk's leaves at the next cuts (`ok_…`): a leaf at a template by `edgeOk2` under its
substitution `σ…` (the next template's ghosts over this one's), a call's return by `callOk2` (the
callee's results its ghosts, its ranges `clim`), a leaf at a cut that is no template (`Again` 1589,
`Ret` 4843) by its writes' ranges and RSP. The writes' ranges are the frame below the pushed
registers (`Top.BaseLim`), the base regions and the template's blocks whole; only the base
regions' ranges need cover (a block's bytes are outer memory). The calls without a template
(`handle_error`, `handle_alloc_error`, `capacity_overflow`, `panic_bounds_check`) are stops.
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
sym_walk wTa0 := run code jt stops ta0.i ta0.S
sym_walk wTa := run code jt stops ta.i ta.S
sym_walk wHl := run code jt stops hl.i hl.S
sym_walk wFr := run code jt stops fr.i fr.S
sym_walk wFr1 := run code jt stops fr1.i fr1.S
sym_walk wFe := run code jt stops fe.i fe.S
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
sym_walk wE4 := run code jt stops e4.i e4.S
sym_walk wH0 := run code jt stops h0.i h0.S
sym_walk wH1 := run code jt stops h1.i h1.S
sym_walk wH2 := run code jt stops h2.i h2.S
sym_walk wH3 := run code jt stops h3.i h3.S
sym_walk wH4 := run code jt stops h4.i h4.S
sym_walk wBa := run code jt stops ba.i ba.S
sym_walk wBl := run code jt stops bl.i bl.S
sym_walk wBz := run code jt stops bz.i bz.S
sym_walk wBe := run code jt stops bzE.i bzE.S
sym_walk wBw := run code jt stops bw.i bw.S
sym_walk wBl32 := run code jt stopsD 1634 (afterDiv 283 284 wBl.S0)
sym_walk wBl64 := run code jt stopsD 1629 (afterDiv 283 284 wBl.S1)
sym_walk wBz32 := run code jt stopsD 1681 (afterDiv 283 284 wBz.S0)
sym_walk wBz64 := run code jt stopsD 1674 (afterDiv 283 284 wBz.S0)
sym_walk wBzE32 := run code jt stopsD 1703 (afterDiv 285 286 wBe.S1)
sym_walk wBzE64 := run code jt stopsD 1697 (afterDiv 285 286 wBe.S2)
sym_walk wBz32a := run code jt stopsD 1703 (afterDiv 285 286 wBz32.S0)
sym_walk wBz64a := run code jt stopsD 1703 (afterDiv 285 286 wBz64.S0)
sym_walk wBz32b := run code jt stopsD 1697 (afterDiv 285 286 wBz32.S1)
sym_walk wBz64b := run code jt stopsD 1697 (afterDiv 285 286 wBz64.S1)
sym_walk wBl32a := run code jt stopsD 1614 (afterDiv 285 286 wBl32.S0)
sym_walk wBl32b := run code jt stopsD 1644 (afterDiv 285 286 wBl32.S0)
sym_walk wBl64a := run code jt stopsD 1614 (afterDiv 285 286 wBl64.S0)
sym_walk wBl64b := run code jt stopsD 1644 (afterDiv 285 286 wBl64.S0)
sym_walk wOw0 := run code jt stops2 ow0.i ow0.S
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
sym_walk wPl := run code jt stops2 pl.i pl.S
sym_walk wRc := run code jt stops2 rc.i rc.S
sym_walk wRg := run code jt stops2 rg.i rg.S
sym_walk wRp := run code jt stops2 rp.i rp.S

/-! ## The walks' leaves at the next cuts -/

public section

/-- `wChk`'s leaves at the next cuts. -/
theorem ok_Chk :
    callOk2 [] [] [(0, 1032, 221), (0, 1040, 222), (4, 8, 223), (4, 16, 224), (4, 272, 225), (4, 280, 226)] chk aw
        13 wChk.S0 [(0, 0, 2400)] [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] = true ∧
    (chk.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered [] (exOf [] [(0, 1032, 221), (0, 1040, 222), (4, 8, 223), (4, 16, 224), (4, 272, 225), (4, 280,
          226)]) chk aw) = true ∧
    wChk.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wAw`'s leaf 0, at `e0`. -/
def σAw0 : List (Nat × Sym) :=
  [(271, (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 222))))]

/-- `wAw`'s leaf 2, at `bj`. -/
def σAw2 : List (Nat × Sym) :=
  [(317, (.bin .add .W64 (.un (.bytes 4 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 5 1) .W64
      (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 6 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64
          (.un (.bytes 7 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 0 1) .W64 (.var 226))
          (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 1 1) .W64 (.var 226)) (.bin .shl .W64 (.bin .add .W64 (.un
          (.bytes 2 1) .W64 (.var 226)) (.bin .shl .W64 (.un (.bytes 3 1) .W64 (.var 226)) (.lit 8))) (.lit 8)))
          (.lit 8))) (.lit 8))) (.lit 8))) (.lit 8))) (.lit 8)))),
    (227, (.lit 8))]

/-- `wAw`'s leaf 3, the call's return at `am`. -/
def σAw3 : List (Nat × Sym) :=
  [(317, (.bin .add .W64 (.un (.bytes 4 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 5 1) .W64
      (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 6 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64
          (.un (.bytes 7 1) .W64 (.var 225)) (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 0 1) .W64 (.var 226))
          (.bin .shl .W64 (.bin .add .W64 (.un (.bytes 1 1) .W64 (.var 226)) (.bin .shl .W64 (.bin .add .W64 (.un
          (.bytes 2 1) .W64 (.var 226)) (.bin .shl .W64 (.un (.bytes 3 1) .W64 (.var 226)) (.lit 8))) (.lit 8)))
          (.lit 8))) (.lit 8))) (.lit 8))) (.lit 8))) (.lit 8))))]

/-- `wAw`'s leaves at the next cuts. -/
theorem ok_Aw :
    edgeOk2 σAw0 aw e0 13 wAw.S0 [] = true ∧
    (aw.dirty ++ []).all (covered σAw0 [] aw e0) = true ∧
    edgeOk2 [] aw h0 13 wAw.S1 [] = true ∧
    (aw.dirty ++ []).all (covered [] [] aw h0) = true ∧
    edgeOk2 σAw2 aw bj 13 wAw.S2 [(0, 0, 2400)] = true ∧
    (aw.dirty ++ [(0, 0, 2400)]).all (covered σAw2 [] aw bj) = true ∧
    callOk2 σAw3 [(.rax, 227)] [] aw am 13 wAw.S3 [(0, 0, 2400)] [] [] = true ∧
    (aw.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σAw3 (exOf [(.rax, 227)] []) aw am) = true ∧
    wAw.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wAm`'s leaf 1, at `av`. -/
def σAm1 : List (Nat × Sym) :=
  [(228, (.bin .sub .W64 (.var 224) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15))
      (.lit 0)) (.lit 16) (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15))))),
    (229, (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15)) (.lit 0)) (.lit 16) (.bin
        .and .W32 (.un .trunc .W32 (.var 224)) (.lit 15)))),
    (230, (.bin .add .W64 (.var 223) (.lit 632))),
    (231, (.lit 0)),
    (232, (.bin .sub .W64 (.bin .add .W64 (.var 223) (.lit 632)) (.lit 600))),
    (233, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.lit 0) (.lit 8))))]

/-- `wAm`'s leaf 2, at `aq`. -/
def σAm2 : List (Nat × Sym) :=
  [(234, (.bin .sub .W64 (.var 224) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3))
      (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3))))),
    (235, (.lit 0)),
    (236, (.bin .add .W64 (.lit 152) (.var 223))),
    (237, (.bin .sub .W64 (.bin .add .W64 (.lit 152) (.var 223)) (.lit 120))),
    (238, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.lit 0) (.lit 8))))]

/-- `wAm`'s leaf 3, at `ao`. -/
def σAm3 : List (Nat × Sym) :=
  [(239, (.lit 0)),
    (240, (.bin .add .W64 (.lit 32) (.var 223))),
    (241, (.bin .add .W64 (.lit 32) (.var 223))),
    (242, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.lit 0) (.lit 8))))]

/-- `wAm`'s leaves at the next cuts. -/
theorem ok_Am :
    edgeOk2 σAm1 am av 13 wAm.S1 [] = true ∧
    (am.dirty ++ []).all (covered σAm1 [] am av) = true ∧
    edgeOk2 σAm2 am aq 13 wAm.S2 [] = true ∧
    (am.dirty ++ []).all (covered σAm2 [] am aq) = true ∧
    edgeOk2 σAm3 am ao 13 wAm.S3 [] = true ∧
    (am.dirty ++ []).all (covered σAm3 [] am ao) = true := by
  decide +kernel

/-- `wAv`'s leaf 0, at `av`. -/
def σAv0 : List (Nat × Sym) :=
  [(230, (.bin .add .W64 (.lit 640) (.var 230))),
    (231, (.bin .add .W64 (.lit 16) (.var 231))),
    (232, (.bin .sub .W64 (.bin .add .W64 (.lit 640) (.var 230)) (.lit 600))),
    (233, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.bin .add .W64 (.lit 16) (.var 231)) (.lit 8))))]

/-- `wAv`'s leaf 1, at `ao`. -/
def σAv1 : List (Nat × Sym) :=
  [(239, (.var 228)),
    (240, (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64 (.var 228) (.bin .mul
        .W64 (.var 228) (.lit 4))) (.lit 8))))),
    (241, (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64 (.var 228) (.bin .mul
        .W64 (.var 228) (.lit 4))) (.lit 8))))),
    (242, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 228) (.lit 8))))]

/-- `wAv`'s leaf 2, at `aq`. -/
def σAv2 : List (Nat × Sym) :=
  [(234, (.bin .sub .W64 (.var 224) (.ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3))
      (.lit 0)) (.lit 4) (.bin .and .W32 (.un .trunc .W32 (.var 224)) (.lit 3))))),
    (235, (.var 228)),
    (236, (.bin .add .W64 (.lit 152) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64 (.var 228) (.bin
        .mul .W64 (.var 228) (.lit 4))) (.lit 8))))),
    (237, (.bin .sub .W64 (.bin .add .W64 (.lit 152) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64
        (.var 228) (.bin .mul .W64 (.var 228) (.lit 4))) (.lit 8)))) (.lit 120))),
    (238, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 228) (.lit 8))))]

/-- `wAv`'s leaves at the next cuts. -/
theorem ok_Av :
    edgeOk2 σAv0 av av 13 wAv.S0 [(14, 0, 128)] = true ∧
    (av.dirty ++ []).all (covered σAv0 [] av av) = true ∧
    edgeOk2 σAv1 av ao 13 wAv.S1 [(14, 0, 128)] = true ∧
    (av.dirty ++ []).all (covered σAv1 [] av ao) = true ∧
    edgeOk2 σAv2 av aq 13 wAv.S2 [(14, 0, 128)] = true ∧
    (av.dirty ++ []).all (covered σAv2 [] av aq) = true := by
  decide +kernel

/-- `wAq`'s leaf 0, at `aq`. -/
def σAq0 : List (Nat × Sym) :=
  [(235, (.bin .add .W64 (.lit 4) (.var 235))),
    (236, (.bin .add .W64 (.lit 160) (.var 236))),
    (237, (.bin .sub .W64 (.bin .add .W64 (.lit 160) (.var 236)) (.lit 120))),
    (238, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 235)) (.lit 8))))]

/-- `wAq`'s leaf 1, at `ao`. -/
def σAq1 : List (Nat × Sym) :=
  [(239, (.var 234)),
    (240, (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64 (.var 234) (.bin .mul
        .W64 (.var 234) (.lit 4))) (.lit 8))))),
    (241, (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 223) (.bin .mul .W64 (.bin .add .W64 (.var 234) (.bin .mul
        .W64 (.var 234) (.lit 4))) (.lit 8))))),
    (242, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 234) (.lit 8))))]

/-- `wAq`'s leaves at the next cuts. -/
theorem ok_Aq :
    edgeOk2 σAq0 aq aq 13 wAq.S0 [(14, 0, 32)] = true ∧
    (aq.dirty ++ []).all (covered σAq0 [] aq aq) = true ∧
    edgeOk2 σAq1 aq ao 13 wAq.S1 [(14, 0, 32)] = true ∧
    (aq.dirty ++ []).all (covered σAq1 [] aq ao) = true := by
  decide +kernel

/-- `wAo`'s leaf 0, at `ao`. -/
def σAo0 : List (Nat × Sym) :=
  [(239, (.bin .add .W64 (.var 239) (.lit 1))),
    (240, (.bin .add .W64 (.lit 40) (.var 240))),
    (241, (.bin .add .W64 (.lit 40) (.var 240))),
    (242, (.bin .add .W64 (.var 227) (.bin .mul .W64 (.bin .add .W64 (.var 239) (.lit 1)) (.lit 8))))]

/-- `wAo`'s leaves at the next cuts. -/
theorem ok_Ao :
    edgeOk2 σAo0 ao ao 13 wAo.S0 [(14, 0, 8)] = true ∧
    (ao.dirty ++ []).all (covered σAo0 [] ao ao) = true ∧
    edgeOk2 [] ao bj 13 wAo.S0 [(14, 0, 8)] = true ∧
    (ao.dirty ++ []).all (covered [] [] ao bj) = true := by
  decide +kernel

/-- `wBj`'s leaf 1, at `cmp`. -/
def σBj1 : List (Nat × Sym) :=
  [(243, (.lit 8)),
    (316, (.ite (.cmp .ult .W64 (.var 213) (.var 209)) (.var 213) (.var 209)))]

/-- `wBj`'s leaf 2, the call's return at `bm`. -/
def σBj2 : List (Nat × Sym) :=
  [(316, (.ite (.cmp .ult .W64 (.var 213) (.var 209)) (.var 213) (.var 209)))]

/-- `wBj`'s leaves at the next cuts. -/
theorem ok_Bj :
    edgeOk2 σBj1 bj cmp 13 wBj.S1 [] = true ∧
    (bj.dirty ++ []).all (covered σBj1 [] bj cmp) = true ∧
    callOk2 σBj2 [(.rax, 243)] [] bj bm 13 wBj.S2 [(0, 0, 2400)] [] [] = true ∧
    (bj.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σBj2 (exOf [(.rax, 243)] []) bj bm) = true ∧
    wBj.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wBm`'s leaf 1, at `bv`. -/
def σBm1 : List (Nat × Sym) :=
  [(244, (.lit 0)),
    (245, (.bin .add .W64 (.var 208) (.lit 0))),
    (246, (.bin .add .W64 (.var 212) (.lit 0))),
    (247, (.bin .add .W64 (.var 243) (.lit 0)))]

/-- `wBm`'s leaf 2, at `bo`. -/
def σBm2 : List (Nat × Sym) :=
  [(248, (.lit 0)),
    (249, (.bin .add .W64 (.var 208) (.bin .mul .W64 (.lit 0) (.lit 8)))),
    (250, (.bin .add .W64 (.var 212) (.bin .mul .W64 (.lit 0) (.lit 8)))),
    (251, (.bin .add .W64 (.var 243) (.bin .mul .W64 (.lit 0) (.lit 8))))]

/-- `wBm`'s leaves at the next cuts. -/
theorem ok_Bm :
    edgeOk2 σBm1 bm bv 13 wBm.S1 [] = true ∧
    (bm.dirty ++ []).all (covered σBm1 [] bm bv) = true ∧
    edgeOk2 σBm2 bm bo 13 wBm.S2 [] = true ∧
    (bm.dirty ++ []).all (covered σBm2 [] bm bo) = true := by
  decide +kernel

/-- `wBv`'s leaf 0, at `bv`. -/
def σBv0 : List (Nat × Sym) :=
  [(244, (.bin .add .W64 (.lit 64) (.var 244))),
    (245, (.bin .add .W64 (.var 208) (.bin .add .W64 (.lit 64) (.var 244)))),
    (246, (.bin .add .W64 (.var 212) (.bin .add .W64 (.lit 64) (.var 244)))),
    (247, (.bin .add .W64 (.var 243) (.bin .add .W64 (.lit 64) (.var 244))))]

/-- `wBv`'s leaf 2, at `bo`. -/
def σBv2 : List (Nat × Sym) :=
  [(248, (.reg .rax)),
    (249, (.bin .add .W64 (.var 208) (.bin .mul .W64 (.reg .rax) (.lit 8)))),
    (250, (.bin .add .W64 (.var 212) (.bin .mul .W64 (.reg .rax) (.lit 8)))),
    (251, (.bin .add .W64 (.var 243) (.bin .mul .W64 (.reg .rax) (.lit 8))))]

/-- `wBv`'s leaves at the next cuts. -/
theorem ok_Bv :
    edgeOk2 σBv0 bv bv 13 wBv.S0 [(15, 0, 64)] = true ∧
    (bv.dirty ++ []).all (covered σBv0 [] bv bv) = true ∧
    edgeOk2 [] bv cmp 13 wBv.S1 [(15, 0, 64)] = true ∧
    (bv.dirty ++ []).all (covered [] [] bv cmp) = true ∧
    edgeOk2 σBv2 bv bo 13 wBv.S2 [(15, 0, 64)] = true ∧
    (bv.dirty ++ []).all (covered σBv2 [] bv bo) = true := by
  decide +kernel

/-- `wBo`'s leaf 0, at `bo`. -/
def σBo0 : List (Nat × Sym) :=
  [(248, (.bin .add .W64 (.var 248) (.lit 1))),
    (249, (.bin .add .W64 (.var 208) (.bin .mul .W64 (.bin .add .W64 (.var 248) (.lit 1)) (.lit 8)))),
    (250, (.bin .add .W64 (.var 212) (.bin .mul .W64 (.bin .add .W64 (.var 248) (.lit 1)) (.lit 8)))),
    (251, (.bin .add .W64 (.var 243) (.bin .mul .W64 (.bin .add .W64 (.var 248) (.lit 1)) (.lit 8))))]

/-- `wBo`'s leaves at the next cuts. -/
theorem ok_Bo :
    edgeOk2 σBo0 bo bo 13 wBo.S0 [(15, 0, 8)] = true ∧
    (bo.dirty ++ []).all (covered σBo0 [] bo bo) = true ∧
    edgeOk2 [] bo cmp 13 wBo.S1 [(15, 0, 8)] = true ∧
    (bo.dirty ++ []).all (covered [] [] bo cmp) = true := by
  decide +kernel

/-- `wCmp`'s leaves at the next cuts. -/
theorem ok_Cmp :
    edgeOk2 [] cmp dc 13 wCmp.S0 [] = true ∧
    (cmp.dirty ++ []).all (covered [] [] cmp dc) = true ∧
    callOk2 [] [] [] cmp dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    (cmp.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) cmp dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] cmp dc 13 wCmp.S0 [] = true ∧
    (cmp.dirty ++ []).all (covered [] [] cmp dc) = true ∧
    callOk2 [] [] [] cmp dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    (cmp.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) cmp dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [(.rax, 252)] [] cmp bc 13 wCmp.S2 [(0, 0, 2400)] [] [] = true ∧
    (cmp.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 252)] []) cmp bc) = true ∧
    wCmp.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wBc`'s leaves at the next cuts. -/
theorem ok_Bc :
    edgeOk2 [] bc dc 13 wBc.S0 [] = true ∧
    (bc.dirty ++ []).all (covered [] [] bc dc) = true ∧
    callOk2 [] [] [] bc dc 13 wBc.S1 [(0, 0, 2400)] [] [] = true ∧
    (bc.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) bc dc) = true ∧
    wBc.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] bc f2 13 wBc.S2 [] = true ∧
    (bc.dirty ++ []).all (covered [] [] bc f2) = true ∧
    callOk2 [] [] [] bc f1 13 wBc.S3 [(0, 0, 2400)] [] [] = true ∧
    (bc.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) bc f1) = true ∧
    wBc.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wF1`'s leaves at the next cuts. -/
theorem ok_F1 :
    callOk2 [] [] [] f1 f2 13 wF1.S0 [(0, 0, 2400)] [] [] = true ∧
    (f1.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) f1 f2) = true ∧
    wF1.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wF2`'s leaves at the next cuts. -/
theorem ok_F2 :
    callOk2 [] [] [(0, 1032, 253), (0, 1040, 254), (0, 1056, 255)] f2 ta0 13 wF2.S0 [(0, 0, 2400)] [(0, 1032, 1080)]
        [] = true ∧
    (f2.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1080)]).all
      (covered [] (exOf [] [(0, 1032, 253), (0, 1040, 254), (0, 1056, 255)]) f2 ta0) = true ∧
    wF2.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wTa0`'s leaves at the next cuts. -/
theorem ok_Ta0 :
    edgeOk2 [] ta0 ta 13 wTa0.S0 [(0, 0, 2400)] = true ∧
    (ta0.dirty ++ [(0, 0, 2400)]).all (covered [] [] ta0 ta) = true := by
  decide +kernel

/-- `wTa`'s leaf 0, at `hl`. -/
def σTa0 : List (Nat × Sym) :=
  [(256, (.var 255)),
    (257, (.un .not .W32 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
        (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))))),
    (258, (.bin .add .W64 (.var 253) (.lit 16))),
    (259, (.var 253)),
    (260, (.load 3 736 8)),
    (261, (.load 3 8 8)),
    (262, (.load 3 16 8))]

/-- `wTa`'s leaves at the next cuts. -/
theorem ok_Ta :
    edgeOk2 σTa0 ta hl 13 wTa.S0 [] = true ∧
    (ta.dirty ++ []).all (covered σTa0 [] ta hl) = true := by
  decide +kernel

/-- `wHl`'s leaf 1, at `hk`. -/
def σHl1 : List (Nat × Sym) :=
  [(263, (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.var 257))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32
      (.var 257))) (.lit 4)))),
    (256, (.bin .sub .W64 (.var 256) (.lit 1))),
    (264, (.bin .sub .W64 (.bin .add .W64 (.var 259) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32
        (.var 257))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.var 257))) (.lit 4))) (.lit 8))) (.lit 40)))]

/-- `wHl`'s leaf 2, at `hg`. -/
def σHl2 : List (Nat × Sym) :=
  [(256, (.bin .sub .W64 (.var 256) (.lit 1)))]

/-- `wHl`'s leaves at the next cuts. -/
theorem ok_Hl :
    edgeOk2 [] hl fr 13 wHl.S0 [] = true ∧
    (hl.dirty ++ []).all (covered [] [] hl fr) = true ∧
    edgeOk2 σHl1 hl hk 13 wHl.S1 [] = true ∧
    (hl.dirty ++ []).all (covered σHl1 [] hl hk) = true ∧
    edgeOk2 σHl2 hl hg 13 wHl.S2 [] = true ∧
    (hl.dirty ++ []).all (covered σHl2 [] hl hg) = true := by
  decide +kernel

/-- `wFr`'s leaves at the next cuts. -/
theorem ok_Fr :
    edgeOk2 [] fr fe 13 wFr.S0 [] = true ∧
    (fr.dirty ++ []).all (covered [] [] fr fe) = true ∧
    edgeOk2 [] fr fe 13 wFr.S1 [] = true ∧
    (fr.dirty ++ []).all (covered [] [] fr fe) = true ∧
    callOk2 [] [] [] fr fr1 13 wFr.S2 [(0, 0, 2400)] [] [] = true ∧
    (fr.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) fr fr1) = true ∧
    wFr.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wFr1`'s leaves at the next cuts. -/
theorem ok_Fr1 :
    edgeOk2 [] fr1 fe 13 wFr1.S0 [] = true ∧
    (fr1.dirty ++ []).all (covered [] [] fr1 fe) = true := by
  decide +kernel

/-- `wFe`'s leaf 0, at `chk`. -/
def σFe0 : List (Nat × Sym) :=
  [(220, (.bin .add .W64 (.var 220) (.lit 1))), (319, .var 318), (320, .lit 0), (321, .lit 0), (322, .lit 0),
    (323, .lit 0), (324, .lit 0), (325, .lit 0)]

/-- `wFe`'s leaves at the next cuts. -/
theorem ok_Fe :
    edgeOk2 σFe0 fe chk 13 wFe.S0 [] = true ∧
    (fe.dirty ++ []).all (covered σFe0 [] fe chk) = true ∧
    callOk2 [] [(.rax, 280)] [] fe ba 13 wFe.S2 [(0, 0, 2400)] [] [] = true ∧
    (fe.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 280)] []) fe ba) = true ∧
    wFe.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wHg`'s leaf 0, at `hg`. -/
def σHg0 : List (Nat × Sym) :=
  [(257, (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
      (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
          .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7))
          (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64
          (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
          6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
          (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
          .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
          .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
          .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13
          8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
          12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin
          .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64
          (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615)))),
    (258, (.bin .add .W64 (.lit 16) (.var 258))),
    (259, (.bin .add .W64 (.lit 18446744073709550976) (.var 259)))]

/-- `wHg`'s leaf 1, at `hk`. -/
def σHg1 : List (Nat × Sym) :=
  [(263, (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or
      .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
          (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64
          (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1
          1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load
          13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
          .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13
          8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
          12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin
          .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64
          (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or
          .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
          .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
          .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64
          (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
          4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64
          (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8
          8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7))
          (.lit 15))) (.lit 18446744073709551615))))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge
          .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
          .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
          .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit
          0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64
          (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
          5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64
          (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8
          8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
          (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
          (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0
          1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load
          13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1)
          .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13
          8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
          11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
          .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
          (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
          .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615))))) (.lit
          4)))),
    (257, (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
        .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
            .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1)
            .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load
            13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615)))),
    (258, (.bin .add .W64 (.lit 16) (.var 258))),
    (259, (.bin .add .W64 (.lit 18446744073709550976) (.var 259))),
    (264, (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709550976) (.var 259)) (.bin .mul .W64
        (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1)
            .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load
            13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
            .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
            .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit
            7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit
            3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
            .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load
            13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8))
            (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7))
            (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit
            18446744073709551615))))) (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64
            (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit
            7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64
            (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit
            7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit
            5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            15))) (.lit 18446744073709551615))))) (.lit 4))) (.lit 8))) (.lit 40)))]

/-- `wHg`'s leaves at the next cuts. -/
theorem ok_Hg :
    edgeOk2 σHg0 hg hg 13 wHg.S0 [] = true ∧
    (hg.dirty ++ []).all (covered σHg0 [] hg hg) = true ∧
    edgeOk2 σHg1 hg hk 13 wHg.S1 [] = true ∧
    (hg.dirty ++ []).all (covered σHg1 [] hg hk) = true := by
  decide +kernel

/-- `wHk`'s leaf 2, at `d184`. -/
def σHk2 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHk`'s leaf 5, at `d184`. -/
def σHk5 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHk`'s leaf 8, at `d184`. -/
def σHk8 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHk`'s leaf 11, at `d184`. -/
def σHk11 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHk`'s leaf 12, at `hl`. -/
def σHk12 : List (Nat × Sym) :=
  [(257, (.bin .and .W32 (.var 257) (.bin .sub .W32 (.var 257) (.lit 1))))]

/-- `wHk`'s leaf 15, at `d184`. -/
def σHk15 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHk`'s leaf 17, at `hp`. -/
def σHk17 : List (Nat × Sym) :=
  [(265, (.load 13 0 4)),
    (264, (.bin .sub .W64 (.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8))) (.lit 40))),
    (267, (.bin .add .W64 (.var 261) (.bin .mul .W64 (.bin .shr .W32 (.load 13 0 4) (.lit 16)) (.lit 8))))]

/-- `wHk`'s leaves at the next cuts. -/
theorem ok_Hk :
    edgeOk2 [] hk dp 13 wHk.S0 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 [] hk dp 13 wHk.S1 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 σHk2 hk d184 13 wHk.S2 [] = true ∧
    (hk.dirty ++ []).all (covered σHk2 [] hk d184) = true ∧
    edgeOk2 [] hk dp 13 wHk.S0 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 [] hk dp 13 wHk.S1 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 σHk5 hk d184 13 wHk.S2 [] = true ∧
    (hk.dirty ++ []).all (covered σHk5 [] hk d184) = true ∧
    edgeOk2 [] hk dp 13 wHk.S3 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 [] hk dp 13 wHk.S4 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 σHk8 hk d184 13 wHk.S5 [] = true ∧
    (hk.dirty ++ []).all (covered σHk8 [] hk d184) = true ∧
    edgeOk2 [] hk dp 13 wHk.S6 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 [] hk dp 13 wHk.S7 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 σHk11 hk d184 13 wHk.S8 [] = true ∧
    (hk.dirty ++ []).all (covered σHk11 [] hk d184) = true ∧
    edgeOk2 σHk12 hk hl 13 wHk.S9 [] = true ∧
    (hk.dirty ++ []).all (covered σHk12 [] hk hl) = true ∧
    edgeOk2 [] hk dp 13 wHk.S10 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 [] hk dp 13 wHk.S11 [] = true ∧
    (hk.dirty ++ []).all (covered [] [] hk dp) = true ∧
    edgeOk2 σHk15 hk d184 13 wHk.S12 [] = true ∧
    (hk.dirty ++ []).all (covered σHk15 [] hk d184) = true ∧
    edgeOk2 σHk17 hk hp 13 wHk.S14 [] = true ∧
    (hk.dirty ++ []).all (covered σHk17 [] hk hp) = true := by
  decide +kernel

/-- `wHp`'s leaf 2, at `d184`. -/
def σHp2 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHp`'s leaf 5, at `d184`. -/
def σHp5 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHp`'s leaf 8, at `d184`. -/
def σHp8 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHp`'s leaf 11, at `d184`. -/
def σHp11 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHp`'s leaf 12, at `hl`. -/
def σHp12 : List (Nat × Sym) :=
  [(257, (.bin .and .W32 (.var 257) (.bin .sub .W32 (.var 257) (.lit 1))))]

/-- `wHp`'s leaf 15, at `d184`. -/
def σHp15 : List (Nat × Sym) :=
  [(269, (.bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) (.bin .and .W64 (.bin .add .W64
      (.bin .mul .W64 (.var 254) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit
          18446744073709551600)))))]

/-- `wHp`'s leaves at the next cuts. -/
theorem ok_Hp :
    edgeOk2 [] hp dp 13 wHp.S0 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 [] hp dp 13 wHp.S1 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 σHp2 hp d184 13 wHp.S2 [] = true ∧
    (hp.dirty ++ []).all (covered σHp2 [] hp d184) = true ∧
    edgeOk2 [] hp dp 13 wHp.S0 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 [] hp dp 13 wHp.S1 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 σHp5 hp d184 13 wHp.S2 [] = true ∧
    (hp.dirty ++ []).all (covered σHp5 [] hp d184) = true ∧
    edgeOk2 [] hp dp 13 wHp.S3 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 [] hp dp 13 wHp.S4 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 σHp8 hp d184 13 wHp.S5 [] = true ∧
    (hp.dirty ++ []).all (covered σHp8 [] hp d184) = true ∧
    edgeOk2 [] hp dp 13 wHp.S6 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 [] hp dp 13 wHp.S7 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 σHp11 hp d184 13 wHp.S8 [] = true ∧
    (hp.dirty ++ []).all (covered σHp11 [] hp d184) = true ∧
    edgeOk2 σHp12 hp hl 13 wHp.S9 [] = true ∧
    (hp.dirty ++ []).all (covered σHp12 [] hp hl) = true ∧
    edgeOk2 [] hp dp 13 wHp.S10 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 [] hp dp 13 wHp.S11 [] = true ∧
    (hp.dirty ++ []).all (covered [] [] hp dp) = true ∧
    edgeOk2 σHp15 hp d184 13 wHp.S12 [] = true ∧
    (hp.dirty ++ []).all (covered σHp15 [] hp d184) = true := by
  decide +kernel

/-- `wDc`'s leaf 0, at `d184`. -/
def σDc0 : List (Nat × Sym) :=
  [(269, (.var 227))]

/-- `wDc`'s leaves at the next cuts. -/
theorem ok_Dc :
    edgeOk2 σDc0 dc d184 13 wDc.S0 [] = true ∧
    (dc.dirty ++ []).all (covered σDc0 [] dc d184) = true ∧
    edgeOk2 [] dc dp 13 wDc.S0 [] = true ∧
    (dc.dirty ++ []).all (covered [] [] dc dp) = true := by
  decide +kernel

/-- `wD184`'s leaves at the next cuts. -/
theorem ok_D184 :
    callOk2 [] [] [] d184 dp 13 wD184.S0 [(0, 0, 2400)] [] [] = true ∧
    (d184.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) d184 dp) = true ∧
    wD184.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wDp`'s leaves at the next cuts. -/
theorem ok_Dp :
    edgeOk2 [] dp dp1 13 wDp.S0 [] = true ∧
    (dp.dirty ++ []).all (covered [] [] dp dp1) = true ∧
    callOk2 [] [] [] dp dp1 13 wDp.S1 [(0, 0, 2400)] [] [] = true ∧
    (dp.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) dp dp1) = true ∧
    wDp.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wDp1`'s leaves at the next cuts. -/
theorem ok_Dp1 :
    writesWithin wDp1.S0 [(0, 0, 2400)] = true ∧ wDp1.S0.reg .rsp = some (.ptr 0 8) ∧
    callOk2 [] [] [] dp1 dp3 13 wDp1.S1 [(0, 0, 2400)] [] [] = true ∧
    (dp1.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) dp1 dp3) = true ∧
    wDp1.S1.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [] [] dp1 dp2 13 wDp1.S2 [(0, 0, 2400)] [] [] = true ∧
    (dp1.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) dp1 dp2) = true ∧
    wDp1.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wDp2`'s leaves at the next cuts. -/
theorem ok_Dp2 :
    writesWithin wDp2.S0 [(0, 0, 2400)] = true ∧ wDp2.S0.reg .rsp = some (.ptr 0 8) ∧
    callOk2 [] [] [] dp2 dp3 13 wDp2.S1 [(0, 0, 2400)] [] [] = true ∧
    (dp2.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) dp2 dp3) = true ∧
    wDp2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wDp3`'s leaves at the next cuts. -/
theorem ok_Dp3 :
    writesWithin wDp3.S0 [(0, 0, 2400)] = true ∧ wDp3.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `wE0`'s leaves at the next cuts. -/
theorem ok_E0 :
    edgeOk2 [] e0 e1 13 wE0.S0 [(1, 0, 104)] = true ∧
    (e0.dirty ++ [(1, 0, 104)]).all (covered [] [] e0 e1) = true ∧
    callOk2 [] [] [] e0 e1 13 wE0.S1 [(0, 0, 2400), (1, 0, 104)] [] [] = true ∧
    (e0.dirty ++ [(0, 0, 2400), (1, 0, 104)] ++ []).all
      (covered [] (exOf [] []) e0 e1) = true ∧
    wE0.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wE1`'s leaves at the next cuts. -/
theorem ok_E1 :
    edgeOk2 [] e1 e2 13 wE1.S0 [] = true ∧
    (e1.dirty ++ []).all (covered [] [] e1 e2) = true ∧
    callOk2 [] [] [] e1 e2 13 wE1.S1 [(0, 0, 2400)] [] [] = true ∧
    (e1.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) e1 e2) = true ∧
    wE1.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wE2`'s leaves at the next cuts. -/
theorem ok_E2 :
    edgeOk2 [] e2 e3 13 wE2.S0 [] = true ∧
    (e2.dirty ++ []).all (covered [] [] e2 e3) = true ∧
    callOk2 [] [] [] e2 e3 13 wE2.S1 [(0, 0, 2400)] [] [] = true ∧
    (e2.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) e2 e3) = true ∧
    wE2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wE3`'s leaves at the next cuts. -/
theorem ok_E3 :
    writesWithin wE3.S0 [] = true ∧ wE3.S0.reg .rsp = some (.ptr 0 8) ∧
    callOk2 [] [] [] e3 e4 13 wE3.S1 [(0, 0, 2400)] [] [] = true ∧
    (e3.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) e3 e4) = true ∧
    wE3.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wE4`'s leaves at the next cuts. -/
theorem ok_E4 :
    writesWithin wE4.S0 [] = true ∧ wE4.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `wH0`'s leaves at the next cuts. -/
theorem ok_H0 :
    edgeOk2 [] h0 h1 13 wH0.S0 [] = true ∧
    (h0.dirty ++ []).all (covered [] [] h0 h1) = true ∧
    callOk2 [] [] [] h0 h1 13 wH0.S1 [(0, 0, 2400)] [] [] = true ∧
    (h0.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) h0 h1) = true ∧
    wH0.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wH1`'s leaves at the next cuts. -/
theorem ok_H1 :
    edgeOk2 [] h1 h2 13 wH1.S0 [] = true ∧
    (h1.dirty ++ []).all (covered [] [] h1 h2) = true ∧
    callOk2 [] [] [] h1 h2 13 wH1.S1 [(0, 0, 2400)] [] [] = true ∧
    (h1.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) h1 h2) = true ∧
    wH1.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wH2`'s leaves at the next cuts. -/
theorem ok_H2 :
    edgeOk2 [] h2 h3 13 wH2.S0 [] = true ∧
    (h2.dirty ++ []).all (covered [] [] h2 h3) = true ∧
    callOk2 [] [] [] h2 h3 13 wH2.S1 [(0, 0, 2400)] [] [] = true ∧
    (h2.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) h2 h3) = true ∧
    wH2.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wH3`'s leaves at the next cuts. -/
theorem ok_H3 :
    callOk2 [] [] [] h3 h4 13 wH3.S0 [(0, 0, 2400)] [] [] = true ∧
    (h3.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) h3 h4) = true ∧
    wH3.S0.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] h3 h4 13 wH3.S1 [] = true ∧
    (h3.dirty ++ []).all (covered [] [] h3 h4) = true := by
  decide +kernel

/-- `wH4`'s leaves at the next cuts. -/
theorem ok_H4 :
    writesWithin wH4.S0 [(1, 0, 104)] = true ∧ wH4.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `wBa`'s leaf 1, at `bl`. -/
def σBa1 : List (Nat × Sym) :=
  [(281, (.lit 0)),
    (282, (.lit 0)),
    (287, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.lit 0) (.lit 8))))]

/-- `wBa`'s leaves at the next cuts. -/
theorem ok_Ba :
    edgeOk2 σBa1 ba bl 13 wBa.S1 [] = true ∧
    (ba.dirty ++ []).all (covered σBa1 [] ba bl) = true := by
  decide +kernel

/-- `wBw`'s leaves at the next cuts. -/
theorem ok_Bw :
    callOk2 [] [] [(0, 1032, 291), (0, 1040, 292)] bw ow0 13 wBw.S0 [(0, 0, 2400)] [(0, 1032, 1048)] [] = true ∧
    (bw.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1048)]).all
      (covered [] (exOf [] [(0, 1032, 291), (0, 1040, 292)]) bw ow0) = true ∧
    wBw.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wOw0`'s leaf 0, at `ow`. -/
def σOw00 : List (Nat × Sym) :=
  [(314, (.load 3 696 8)),
    (321, (.load 3 720 8))]

/-- `wOw0`'s leaves at the next cuts. -/
theorem ok_Ow0 :
    edgeOk2 σOw00 ow0 ow 13 wOw0.S0 [] = true ∧
    (ow0.dirty ++ []).all (covered σOw00 [] ow0 ow) = true := by
  decide +kernel

/-- `wOw`'s leaf 0, at `lk`. -/
def σOw0 : List (Nat × Sym) :=
  [(293, (.var 314)),
    (294, (.var 321)),
    (295, (.un .not .W32 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
        (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))))),
    (296, (.bin .add .W64 (.var 314) (.lit 16)))]

/-- `wOw`'s leaves at the next cuts. -/
theorem ok_Ow :
    edgeOk2 σOw0 ow lk 13 wOw.S0 [] = true ∧
    (ow.dirty ++ []).all (covered σOw0 [] ow lk) = true := by
  decide +kernel

/-- `wLk`'s leaf 0, at `rs0`. -/
def σLk0 : List (Nat × Sym) :=
  [(302, (.load 3 16 8))]

/-- `wLk`'s leaf 2, at `fs'`. -/
def σLk2 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 280))),
    (300, (.load 3 736 8)),
    (301, (.load 3 8 8)),
    (302, (.load 3 16 8)),
    (303, (.bin .add .W64 (.lit 8) (.var 280)))]

/-- `wLk`'s leaf 3, at `fs`. -/
def σLk3 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 280))),
    (300, (.load 3 736 8)),
    (301, (.load 3 8 8)),
    (302, (.load 3 16 8)),
    (303, (.bin .add .W64 (.lit 8) (.var 280)))]

/-- `wLk`'s leaf 4, at `lb`. -/
def σLk4 : List (Nat × Sym) :=
  [(297, (.bin .sub .W64 (.var 293) (.bin .shl .W32 (.un .ctz .W32 (.var 295)) (.lit 5)))),
    (294, (.bin .sub .W64 (.var 294) (.lit 1))),
    (298, (.bin .sub .W64 (.bin .sub .W64 (.var 293) (.bin .shl .W32 (.un .ctz .W32 (.var 295)) (.lit 5))) (.lit
        32)))]

/-- `wLk`'s leaf 5, at `lg`. -/
def σLk5 : List (Nat × Sym) :=
  [(294, (.bin .sub .W64 (.var 294) (.lit 1)))]

/-- `wLk`'s leaves at the next cuts. -/
theorem ok_Lk :
    edgeOk2 σLk0 lk rs0 13 wLk.S0 [(0, 0, 2400)] = true ∧
    (lk.dirty ++ [(0, 0, 2400)]).all (covered σLk0 [] lk rs0) = true ∧
    edgeOk2 σLk2 lk fs' 13 wLk.S2 [(0, 0, 2400)] = true ∧
    (lk.dirty ++ [(0, 0, 2400)]).all (covered σLk2 [] lk fs') = true ∧
    edgeOk2 σLk3 lk fs 13 wLk.S2 [(0, 0, 2400)] = true ∧
    (lk.dirty ++ [(0, 0, 2400)]).all (covered σLk3 [] lk fs) = true ∧
    edgeOk2 σLk4 lk lb 13 wLk.S3 [] = true ∧
    (lk.dirty ++ []).all (covered σLk4 [] lk lb) = true ∧
    edgeOk2 σLk5 lk lg 13 wLk.S4 [] = true ∧
    (lk.dirty ++ []).all (covered σLk5 [] lk lg) = true := by
  decide +kernel

/-- `wLg`'s leaf 0, at `lg`. -/
def σLg0 : List (Nat × Sym) :=
  [(293, (.bin .add .W64 (.lit 18446744073709551104) (.var 293))),
    (295, (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
        .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
            .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1)
            .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load
            13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615)))),
    (296, (.bin .add .W64 (.lit 16) (.var 296)))]

/-- `wLg`'s leaf 1, at `lb`. -/
def σLg1 : List (Nat × Sym) :=
  [(297, (.bin .sub .W64 (.bin .add .W64 (.lit 18446744073709551104) (.var 293)) (.bin .shl .W32 (.un .ctz .W32
      (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
          (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
          (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64
          (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
          6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
          (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
          .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
          .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
          .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13
          0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit
          7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4)))
          (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl
          .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin
          .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un
          (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
          .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13
          8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit
          7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
          12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin
          .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64
          (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit
          18446744073709551615)))) (.lit 5)))),
    (293, (.bin .add .W64 (.lit 18446744073709551104) (.var 293))),
    (295, (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
        .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or
            .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8
            8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1)
            .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load
            13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8))
            (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7))
            (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64
            (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615)))),
    (296, (.bin .add .W64 (.lit 16) (.var 296))),
    (298, (.bin .sub .W64 (.bin .sub .W64 (.bin .add .W64 (.lit 18446744073709551104) (.var 293)) (.bin .shl .W32
        (.un .ctz .W32 (.bin .merge .W16 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
            (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64
            (.load 13 0 8)) (.lit 7)) (.lit 0)) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 1))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit
            7)) (.lit 2))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit
            3))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 7 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 0 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1)
            .W64 (.load 13 8 8)) (.lit 7)) (.lit 9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load
            13 8 8)) (.lit 7)) (.lit 10))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8))
            (.lit 7)) (.lit 11))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7))
            (.lit 12))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13)))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.bin .xor .W16 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin
            .or .W64 (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 0))
            (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 1))) (.bin .shl
            .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 2))) (.bin .shl .W64 (.bin
            .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 3))) (.bin .shl .W64 (.bin .shr .W64
            (.un (.bytes 4 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 4))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes
            5 1) .W64 (.load 13 0 8)) (.lit 7)) (.lit 5))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 6 1) .W64
            (.load 13 0 8)) (.lit 7)) (.lit 6))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7 1) .W64 (.load 13 0
            8)) (.lit 7)) (.lit 7))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 0 1) .W64 (.load 13 8 8)) (.lit
            7)) (.lit 8))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 1 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit
            9))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 2 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 10))) (.bin
            .shl .W64 (.bin .shr .W64 (.un (.bytes 3 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 11))) (.bin .shl .W64
            (.bin .shr .W64 (.un (.bytes 4 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 12))) (.bin .shl .W64 (.bin .shr
            .W64 (.un (.bytes 5 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 13))) (.bin .shl .W64 (.bin .shr .W64 (.un
            (.bytes 6 1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 14))) (.bin .shl .W64 (.bin .shr .W64 (.un (.bytes 7
            1) .W64 (.load 13 8 8)) (.lit 7)) (.lit 15))) (.lit 18446744073709551615)))) (.lit 5))) (.lit 32)))]

/-- `wLg`'s leaves at the next cuts. -/
theorem ok_Lg :
    edgeOk2 σLg0 lg lg 13 wLg.S0 [] = true ∧
    (lg.dirty ++ []).all (covered σLg0 [] lg lg) = true ∧
    edgeOk2 σLg1 lg lb 13 wLg.S1 [] = true ∧
    (lg.dirty ++ []).all (covered σLg1 [] lg lb) = true := by
  decide +kernel

/-- `wLb`'s leaf 0, at `lk`. -/
def σLb0 : List (Nat × Sym) :=
  [(295, (.bin .and .W32 (.var 295) (.bin .sub .W32 (.var 295) (.lit 1))))]

/-- `wLb`'s leaf 1, at `lk`. -/
def σLb1 : List (Nat × Sym) :=
  [(295, (.bin .and .W32 (.var 295) (.bin .sub .W32 (.var 295) (.lit 1))))]

/-- `wLb`'s leaf 2, at `d184`. -/
def σLb2 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wLb`'s leaf 3, at `d184`. -/
def σLb3 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wLb`'s leaf 4, at `lk`. -/
def σLb4 : List (Nat × Sym) :=
  [(295, (.bin .and .W32 (.var 295) (.bin .sub .W32 (.var 295) (.lit 1))))]

/-- `wLb`'s leaf 5, at `lk`. -/
def σLb5 : List (Nat × Sym) :=
  [(295, (.bin .and .W32 (.var 295) (.bin .sub .W32 (.var 295) (.lit 1))))]

/-- `wLb`'s leaf 6, at `d184`. -/
def σLb6 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wLb`'s leaves at the next cuts. -/
theorem ok_Lb :
    edgeOk2 σLb0 lb lk 13 wLb.S0 [] = true ∧
    (lb.dirty ++ []).all (covered σLb0 [] lb lk) = true ∧
    edgeOk2 σLb1 lb lk 13 wLb.S1 [] = true ∧
    (lb.dirty ++ []).all (covered σLb1 [] lb lk) = true ∧
    edgeOk2 σLb2 lb d184 13 wLb.S1 [] = true ∧
    (lb.dirty ++ []).all (covered σLb2 [] lb d184) = true ∧
    edgeOk2 σLb3 lb d184 13 wLb.S2 [] = true ∧
    (lb.dirty ++ []).all (covered σLb3 [] lb d184) = true ∧
    edgeOk2 σLb4 lb lk 13 wLb.S0 [] = true ∧
    (lb.dirty ++ []).all (covered σLb4 [] lb lk) = true ∧
    edgeOk2 σLb5 lb lk 13 wLb.S1 [] = true ∧
    (lb.dirty ++ []).all (covered σLb5 [] lb lk) = true ∧
    edgeOk2 σLb6 lb d184 13 wLb.S1 [] = true ∧
    (lb.dirty ++ []).all (covered σLb6 [] lb d184) = true := by
  decide +kernel

/-- `wFs`'s leaf 1, at `fs`. -/
def σFs1 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFs`'s leaf 2, at `fc`. -/
def σFs2 : List (Nat × Sym) :=
  [(304, (.un .trunc .W32 (.ite (.not (.cmp .ult .W32 (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul
      .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit 18446744073709551614))) (.un (.bytes 0 4) .W64
          (.var 218)))) (.lit 65537))) (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.un
          .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit 18446744073709551614))) (.un (.bytes 0 4) .W64 (.var
          218)))) (.lit 65536)))),
    (305, (.bin .sub .W32 (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.bin .sub .W32 (.load
        13 0 4) (.lit 1)) (.un (.bytes 0 4) .W64 (.var 218)))) (.ite (.not (.cmp .ult .W32 (.bin .add .W32 (.un
            (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit
            18446744073709551614))) (.un (.bytes 0 4) .W64 (.var 218)))) (.lit 65537))) (.bin .add .W32 (.un (.bytes
            0 4) .W64 (.var 210)) (.bin .mul .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit
            18446744073709551614))) (.un (.bytes 0 4) .W64 (.var 218)))) (.lit 65536))))]

/-- `wFs`'s leaves at the next cuts. -/
theorem ok_Fs :
    edgeOk2 [] fs rs0 13 wFs.S0 [] = true ∧
    (fs.dirty ++ []).all (covered [] [] fs rs0) = true ∧
    edgeOk2 σFs1 fs fs 13 wFs.S0 [] = true ∧
    (fs.dirty ++ []).all (covered σFs1 [] fs fs) = true ∧
    edgeOk2 σFs2 fs fc 13 wFs.S1 [] = true ∧
    (fs.dirty ++ []).all (covered σFs2 [] fs fc) = true := by
  decide +kernel

/-- `wFs'`'s leaf 1, at `fs'`. -/
def σFs'1 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFs'`'s leaf 2, at `fc'`. -/
def σFs'2 : List (Nat × Sym) :=
  [(304, (.un .trunc .W32 (.ite (.not (.cmp .ult .W32 (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul
      .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit 18446744073709551614))) (.un (.bytes 0 4) .W64
          (.var 218)))) (.lit 65537))) (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.un
          .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit 18446744073709551614))) (.un (.bytes 0 4) .W64 (.var
          218)))) (.lit 65536)))),
    (305, (.bin .sub .W32 (.bin .add .W32 (.un (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.bin .sub .W32 (.load
        13 0 4) (.lit 1)) (.un (.bytes 0 4) .W64 (.var 218)))) (.ite (.not (.cmp .ult .W32 (.bin .add .W32 (.un
            (.bytes 0 4) .W64 (.var 210)) (.bin .mul .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit
            18446744073709551614))) (.un (.bytes 0 4) .W64 (.var 218)))) (.lit 65537))) (.bin .add .W32 (.un (.bytes
            0 4) .W64 (.var 210)) (.bin .mul .W32 (.un .trunc .W32 (.bin .add .W64 (.load 13 0 4) (.lit
            18446744073709551614))) (.un (.bytes 0 4) .W64 (.var 218)))) (.lit 65536))))]

/-- `wFs'`'s leaves at the next cuts. -/
theorem ok_Fs' :
    edgeOk2 [] fs' rs0 13 wFs'.S0 [] = true ∧
    (fs'.dirty ++ []).all (covered [] [] fs' rs0) = true ∧
    edgeOk2 σFs'1 fs' fs' 13 wFs'.S0 [] = true ∧
    (fs'.dirty ++ []).all (covered σFs'1 [] fs' fs') = true ∧
    edgeOk2 σFs'2 fs' fc' 13 wFs'.S1 [] = true ∧
    (fs'.dirty ++ []).all (covered σFs'2 [] fs' fc') = true := by
  decide +kernel

/-- `wFc`'s leaf 1, at `fs`. -/
def σFc1 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFc`'s leaf 2, at `fc`. -/
def σFc2 : List (Nat × Sym) :=
  [(304, (.bin .add .W64 (.var 304) (.lit 1))),
    (305, (.bin .sub .W32 (.var 305) (.lit 1)))]

/-- `wFc`'s leaf 4, at `fp`. -/
def σFc4 : List (Nat × Sym) :=
  [(307, (.bin .add .W64 (.var 301) (.bin .mul .W64 (.bin .shr .W64 (.var 304) (.lit 16)) (.lit 8))))]

/-- `wFc`'s leaves at the next cuts. -/
theorem ok_Fc :
    edgeOk2 [] fc rs0 13 wFc.S0 [] = true ∧
    (fc.dirty ++ []).all (covered [] [] fc rs0) = true ∧
    edgeOk2 σFc1 fc fs 13 wFc.S0 [] = true ∧
    (fc.dirty ++ []).all (covered σFc1 [] fc fs) = true ∧
    edgeOk2 σFc2 fc fc 13 wFc.S1 [] = true ∧
    (fc.dirty ++ []).all (covered σFc2 [] fc fc) = true ∧
    edgeOk2 σFc4 fc fp 13 wFc.S3 [] = true ∧
    (fc.dirty ++ []).all (covered σFc4 [] fc fp) = true := by
  decide +kernel

/-- `wFc'`'s leaf 1, at `fs'`. -/
def σFc'1 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFc'`'s leaf 2, at `fc'`. -/
def σFc'2 : List (Nat × Sym) :=
  [(304, (.bin .add .W64 (.var 304) (.lit 1))),
    (305, (.bin .sub .W32 (.var 305) (.lit 1)))]

/-- `wFc'`'s leaf 4, at `fp'`. -/
def σFc'4 : List (Nat × Sym) :=
  [(307, (.bin .add .W64 (.var 301) (.bin .mul .W64 (.bin .shr .W64 (.var 304) (.lit 16)) (.lit 8))))]

/-- `wFc'`'s leaves at the next cuts. -/
theorem ok_Fc' :
    edgeOk2 [] fc' rs0 13 wFc'.S0 [] = true ∧
    (fc'.dirty ++ []).all (covered [] [] fc' rs0) = true ∧
    edgeOk2 σFc'1 fc' fs' 13 wFc'.S0 [] = true ∧
    (fc'.dirty ++ []).all (covered σFc'1 [] fc' fs') = true ∧
    edgeOk2 σFc'2 fc' fc' 13 wFc'.S1 [] = true ∧
    (fc'.dirty ++ []).all (covered σFc'2 [] fc' fc') = true ∧
    edgeOk2 σFc'4 fc' fp' 13 wFc'.S3 [] = true ∧
    (fc'.dirty ++ []).all (covered σFc'4 [] fc' fp') = true := by
  decide +kernel

/-- `wFp`'s leaf 0, at `d184`. -/
def σFp0 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wFp`'s leaf 2, at `fs`. -/
def σFp2 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFp`'s leaf 3, at `fc`. -/
def σFp3 : List (Nat × Sym) :=
  [(304, (.bin .add .W64 (.var 304) (.lit 1))),
    (305, (.bin .sub .W32 (.var 305) (.lit 1)))]

/-- `wFp`'s leaf 4, at `d184`. -/
def σFp4 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wFp`'s leaves at the next cuts. -/
theorem ok_Fp :
    edgeOk2 σFp0 fp d184 13 wFp.S0 [] = true ∧
    (fp.dirty ++ []).all (covered σFp0 [] fp d184) = true ∧
    edgeOk2 [] fp rs0 13 wFp.S1 [] = true ∧
    (fp.dirty ++ []).all (covered [] [] fp rs0) = true ∧
    edgeOk2 σFp2 fp fs 13 wFp.S1 [] = true ∧
    (fp.dirty ++ []).all (covered σFp2 [] fp fs) = true ∧
    edgeOk2 σFp3 fp fc 13 wFp.S2 [] = true ∧
    (fp.dirty ++ []).all (covered σFp3 [] fp fc) = true ∧
    edgeOk2 σFp4 fp d184 13 wFp.S3 [] = true ∧
    (fp.dirty ++ []).all (covered σFp4 [] fp d184) = true := by
  decide +kernel

/-- `wFp'`'s leaf 0, at `d184`. -/
def σFp'0 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wFp'`'s leaf 2, at `fs'`. -/
def σFp'2 : List (Nat × Sym) :=
  [(299, (.bin .add .W64 (.lit 8) (.var 299))),
    (303, (.bin .add .W64 (.lit 8) (.var 299)))]

/-- `wFp'`'s leaf 3, at `fc'`. -/
def σFp'3 : List (Nat × Sym) :=
  [(304, (.bin .add .W64 (.var 304) (.lit 1))),
    (305, (.bin .sub .W32 (.var 305) (.lit 1)))]

/-- `wFp'`'s leaf 4, at `d184`. -/
def σFp'4 : List (Nat × Sym) :=
  [(269, (.var 280))]

/-- `wFp'`'s leaves at the next cuts. -/
theorem ok_Fp' :
    edgeOk2 σFp'0 fp' d184 13 wFp'.S0 [] = true ∧
    (fp'.dirty ++ []).all (covered σFp'0 [] fp' d184) = true ∧
    edgeOk2 [] fp' rs0 13 wFp'.S1 [] = true ∧
    (fp'.dirty ++ []).all (covered [] [] fp' rs0) = true ∧
    edgeOk2 σFp'2 fp' fs' 13 wFp'.S1 [] = true ∧
    (fp'.dirty ++ []).all (covered σFp'2 [] fp' fs') = true ∧
    edgeOk2 σFp'3 fp' fc' 13 wFp'.S2 [] = true ∧
    (fp'.dirty ++ []).all (covered σFp'3 [] fp' fc') = true ∧
    edgeOk2 σFp'4 fp' d184 13 wFp'.S3 [] = true ∧
    (fp'.dirty ++ []).all (covered σFp'4 [] fp' d184) = true := by
  decide +kernel

/-- `wRs0`'s leaf 0, at `pl`. -/
def σRs00 : List (Nat × Sym) :=
  [(309, (.var 302)),
    (310, (.bin .add .W64 (.bin .shr .W64 (.var 204) (.lit 16)) (.lit 1)))]

/-- `wRs0`'s leaves at the next cuts. -/
theorem ok_Rs0 :
    edgeOk2 σRs00 rs0 pl 13 wRs0.S0 [] = true ∧
    (rs0.dirty ++ []).all (covered σRs00 [] rs0 pl) = true ∧
    edgeOk2 [] rs0 rz 13 wRs0.S1 [] = true ∧
    (rs0.dirty ++ []).all (covered [] [] rs0 rz) = true := by
  decide +kernel

/-- `wRz`'s leaves at the next cuts. -/
theorem ok_Rz :
    callOk2 [] [] [] rz ex 13 wRz.S0 [(0, 0, 2400)] [(3, 48, 696)] [] = true ∧
    (rz.dirty ++ [(0, 0, 2400)] ++ [(3, 48, 696)]).all
      (covered [] (exOf [] []) rz ex) = true ∧
    wRz.S0.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] rz ready 13 wRz.S1 [] = true ∧
    (rz.dirty ++ []).all (covered [] [] rz ready) = true := by
  decide +kernel

/-- `wEx`'s leaves at the next cuts. -/
theorem ok_Ex :
    edgeOk2 [] ex ready 13 wEx.S0 [] = true ∧
    (ex.dirty ++ []).all (covered [] [] ex ready) = true := by
  decide +kernel

/-- `wPl`'s leaves at the next cuts. -/
theorem ok_Pl :
    callOk2 [] [(.rax, 311)] [] pl rc 13 wPl.S0 [(0, 0, 2400)] [] [] = true ∧
    (pl.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 311)] []) pl rc) = true ∧
    wPl.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wRc`'s leaves at the next cuts. -/
theorem ok_Rc :
    edgeOk2 [] rc rp 13 wRc.S1 [] = true ∧
    (rc.dirty ++ []).all (covered [] [] rc rp) = true ∧
    callOk2 [] [] [] rc rg 13 wRc.S2 [(0, 0, 2400)] [(3, 0, 24)] [] = true ∧
    (rc.dirty ++ [(0, 0, 2400)] ++ [(3, 0, 24)]).all
      (covered [] (exOf [] []) rc rg) = true ∧
    wRc.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wRg`'s leaves at the next cuts. -/
theorem ok_Rg :
    edgeOk2 [] rg rp 13 wRg.S0 [] = true ∧
    (rg.dirty ++ []).all (covered [] [] rg rp) = true := by
  decide +kernel

/-- `wRp`'s leaf 1, at `pl`. -/
def σRp1 : List (Nat × Sym) :=
  [(309, (.bin .add .W64 (.var 309) (.lit 1)))]

/-- `wRp`'s leaves at the next cuts. -/
theorem ok_Rp :
    edgeOk2 [] rp rz 13 wRp.S0 [(3, 0, 768), (13, 0, 8)] = true ∧
    (rp.dirty ++ [(3, 0, 768)]).all (covered [] [] rp rz) = true ∧
    edgeOk2 σRp1 rp pl 13 wRp.S0 [(3, 0, 768), (13, 0, 8)] = true ∧
    (rp.dirty ++ [(3, 0, 768)]).all (covered σRp1 [] rp pl) = true := by
  decide +kernel

/-- `wBzE32`'s leaf 0, at `bw`. -/
def σBzE320 : List (Nat × Sym) :=
  [(282, (.bin .sub .W64 (.var 282) (.lit 1))),
    (289, (.bin .add .W64 (.lit 5) (.un .trunc .W32 (.var 285)))),
    (290, (.var 280))]

/-- `wBzE32`'s leaves at the next cuts. -/
theorem ok_BzE32 :
    edgeOk2 σBzE320 bzE bw 13 wBzE32.S0 [(13, 0, 8), (0, 0, 2400)] = true ∧
    (bzE.dirty ++ [(0, 0, 2400)]).all (covered σBzE320 [] bzE bw) = true := by
  decide +kernel

/-- `wBzE64`'s leaf 0, at `bw`. -/
def σBzE640 : List (Nat × Sym) :=
  [(282, (.bin .sub .W64 (.var 282) (.lit 1))),
    (289, (.bin .add .W64 (.lit 5) (.var 285))),
    (290, (.var 280))]

/-- `wBzE64`'s leaves at the next cuts. -/
theorem ok_BzE64 :
    edgeOk2 σBzE640 bzE bw 13 wBzE64.S0 [(13, 0, 8), (0, 0, 2400)] = true ∧
    (bzE.dirty ++ [(0, 0, 2400)]).all (covered σBzE640 [] bzE bw) = true := by
  decide +kernel

/-- `wBz32a`'s leaf 0, at `bw`. -/
def σBz32a0 : List (Nat × Sym) :=
  [(289, (.bin .add .W64 (.lit 5) (.un .trunc .W32 (.var 285)))),
    (290, (.var 280))]

/-- `wBz32a`'s leaves at the next cuts. -/
theorem ok_Bz32a :
    edgeOk2 σBz32a0 bz bw 13 wBz32a.S0 [(14, 0, 8), (13, 0, 8), (0, 0, 2400)] = true ∧
    (bz.dirty ++ [(0, 0, 2400)]).all (covered σBz32a0 [] bz bw) = true := by
  decide +kernel

/-- `wBz64a`'s leaf 0, at `bw`. -/
def σBz64a0 : List (Nat × Sym) :=
  [(289, (.bin .add .W64 (.lit 5) (.un .trunc .W32 (.var 285)))),
    (290, (.var 280))]

/-- `wBz64a`'s leaves at the next cuts. -/
theorem ok_Bz64a :
    edgeOk2 σBz64a0 bz bw 13 wBz64a.S0 [(14, 0, 8), (13, 0, 8), (0, 0, 2400)] = true ∧
    (bz.dirty ++ [(0, 0, 2400)]).all (covered σBz64a0 [] bz bw) = true := by
  decide +kernel

/-- `wBz32b`'s leaf 0, at `bw`. -/
def σBz32b0 : List (Nat × Sym) :=
  [(289, (.bin .add .W64 (.lit 5) (.var 285))),
    (290, (.var 280))]

/-- `wBz32b`'s leaves at the next cuts. -/
theorem ok_Bz32b :
    edgeOk2 σBz32b0 bz bw 13 wBz32b.S0 [(14, 0, 8), (13, 0, 8), (0, 0, 2400)] = true ∧
    (bz.dirty ++ [(0, 0, 2400)]).all (covered σBz32b0 [] bz bw) = true := by
  decide +kernel

/-- `wBz64b`'s leaves at the next cuts. -/
theorem ok_Bz64b :
    edgeOk2 σBz32b0 bz bw 13 wBz64b.S0 [(14, 0, 8), (13, 0, 8), (0, 0, 2400)] = true ∧
    (bz.dirty ++ [(0, 0, 2400)]).all (covered σBz32b0 [] bz bw) = true := by
  decide +kernel

/-- `wBl32a`'s leaf 0, at `bz`. -/
def σBl32a0 : List (Nat × Sym) :=
  [(282, (.bin .add .W64 (.lit 2) (.var 282))),
    (288, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8)))),
    (315, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.var 201) (.lit 8))))]

/-- `wBl32a`'s leaf 1, at `bl`. -/
def σBl32a1 : List (Nat × Sym) :=
  [(281, (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551604) (.bin .mul .W64 (.var 202) (.lit 2))) (.var
      281))),
    (282, (.bin .add .W64 (.lit 2) (.var 282))),
    (287, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8))))]

/-- `wBl32a`'s leaves at the next cuts. -/
theorem ok_Bl32a :
    edgeOk2 σBl32a0 bl bz 13 wBl32a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32a0 [] bl bz) = true ∧
    edgeOk2 σBl32a0 bl bzE 13 wBl32a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32a0 [] bl bzE) = true ∧
    edgeOk2 σBl32a1 bl bl 13 wBl32a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32a1 [] bl bl) = true := by
  decide +kernel

/-- `wBl32b`'s leaf 0, at `bz`. -/
def σBl32b0 : List (Nat × Sym) :=
  [(282, (.bin .add .W64 (.lit 2) (.var 282))),
    (288, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8)))),
    (315, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.var 201) (.lit 8))))]

/-- `wBl32b`'s leaf 1, at `bl`. -/
def σBl32b1 : List (Nat × Sym) :=
  [(281, (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551604) (.bin .mul .W64 (.var 202) (.lit 2))) (.var
      281))),
    (282, (.bin .add .W64 (.lit 2) (.var 282))),
    (287, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8))))]

/-- `wBl32b`'s leaves at the next cuts. -/
theorem ok_Bl32b :
    edgeOk2 σBl32b0 bl bz 13 wBl32b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32b0 [] bl bz) = true ∧
    edgeOk2 σBl32b0 bl bzE 13 wBl32b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32b0 [] bl bzE) = true ∧
    edgeOk2 σBl32b1 bl bl 13 wBl32b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl32b1 [] bl bl) = true := by
  decide +kernel

/-- `wBl64a`'s leaf 0, at `bz`. -/
def σBl64a0 : List (Nat × Sym) :=
  [(282, (.bin .add .W64 (.lit 2) (.var 282))),
    (288, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8)))),
    (315, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.var 201) (.lit 8))))]

/-- `wBl64a`'s leaf 1, at `bl`. -/
def σBl64a1 : List (Nat × Sym) :=
  [(281, (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551604) (.bin .mul .W64 (.var 202) (.lit 2))) (.var
      281))),
    (282, (.bin .add .W64 (.lit 2) (.var 282))),
    (287, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8))))]

/-- `wBl64a`'s leaves at the next cuts. -/
theorem ok_Bl64a :
    edgeOk2 σBl64a0 bl bz 13 wBl64a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64a0 [] bl bz) = true ∧
    edgeOk2 σBl64a0 bl bzE 13 wBl64a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64a0 [] bl bzE) = true ∧
    edgeOk2 σBl64a1 bl bl 13 wBl64a.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64a1 [] bl bl) = true := by
  decide +kernel

/-- `wBl64b`'s leaf 0, at `bz`. -/
def σBl64b0 : List (Nat × Sym) :=
  [(282, (.bin .add .W64 (.lit 2) (.var 282))),
    (288, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8)))),
    (315, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.var 201) (.lit 8))))]

/-- `wBl64b`'s leaf 1, at `bl`. -/
def σBl64b1 : List (Nat × Sym) :=
  [(281, (.bin .add .W64 (.bin .add .W64 (.lit 18446744073709551604) (.bin .mul .W64 (.var 202) (.lit 2))) (.var
      281))),
    (282, (.bin .add .W64 (.lit 2) (.var 282))),
    (287, (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.lit 2) (.var 282)) (.lit 8))))]

/-- `wBl64b`'s leaves at the next cuts. -/
theorem ok_Bl64b :
    edgeOk2 σBl64b0 bl bz 13 wBl64b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64b0 [] bl bz) = true ∧
    edgeOk2 σBl64b0 bl bzE 13 wBl64b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64b0 [] bl bzE) = true ∧
    edgeOk2 σBl64b1 bl bl 13 wBl64b.S0 [(13, 0, 16)] = true ∧
    (bl.dirty ++ []).all (covered σBl64b1 [] bl bl) = true := by
  decide +kernel

/-! ## The divisions' operands

At each division the walk stops (`stuck`) with RAX the dividend, RDX `0`, R8 the segment count
(ghost 201); `Serial.A2.Div` steps over it. -/

/-- `wBl`'s divisions of `c (n - 6)` (ghost 281): `divl` (leaf 0) and `div` (leaf 1). -/
theorem wBl_regs :
    wBl.S0.reg .rax = some (.un .trunc .W32 (.var 281)) ∧ wBl.S0.reg .rdx = some (.lit 0) ∧
    wBl.S0.reg .r8 = some (.var 201) ∧ wBl.S1.reg .rax = some (.var 281) ∧
    wBl.S1.reg .rdx = some (.lit 0) ∧ wBl.S1.reg .r8 = some (.var 201) := by
  decide +kernel

/-- The bounds' loop's second division, of `n - 6 + c (n - 6)`, after either first. -/
theorem wBl2_regs :
    wBl32.S0.reg .rax = some (.bin .add .W64 (.var 203) (.var 281)) ∧
    wBl32.S0.reg .rdx = some (.lit 0) ∧ wBl32.S0.reg .r8 = some (.var 201) ∧
    wBl64.S0.reg .rax = some (.bin .add .W64 (.var 203) (.var 281)) ∧
    wBl64.S0.reg .rdx = some (.lit 0) ∧ wBl64.S0.reg .r8 = some (.var 201) := by
  decide +kernel

/-- `wBz`'s divisions: of `c (n - 6)` for an odd count (leaves 0, 1), of `segs (n - 6)` for an even
one (leaves 2, 3). -/
theorem wBz_regs :
    wBz.S0.reg .rax = some (.bin .mul .W64 (.var 282) (.var 203)) ∧
    wBz.S0.reg .rdx = some (.lit 0) ∧ wBz.S0.reg .r8 = some (.var 201) ∧
    wBe.S1.reg .rax = some (.un .trunc .W32 (.bin .mul .W64 (.var 203) (.var 201))) ∧
    wBe.S1.reg .rdx = some (.lit 0) ∧ wBe.S1.reg .r8 = some (.var 201) ∧
    wBe.S2.reg .rax = some (.bin .mul .W64 (.var 203) (.var 201)) ∧
    wBe.S2.reg .rdx = some (.lit 0) ∧ wBe.S2.reg .r8 = some (.var 201) := by
  decide +kernel

/-- The last bound's division of `segs (n - 6)`, after an odd count's. -/
theorem wBz2_regs :
    wBz32.S0.reg .rax = some (.un .trunc .W32 (.bin .mul .W64 (.var 203) (.var 201))) ∧
    wBz32.S0.reg .rdx = some (.lit 0) ∧ wBz32.S0.reg .r8 = some (.var 201) ∧
    wBz32.S1.reg .rax = some (.bin .mul .W64 (.var 203) (.var 201)) ∧
    wBz32.S1.reg .rdx = some (.lit 0) ∧ wBz32.S1.reg .r8 = some (.var 201) ∧
    wBz64.S0.reg .rax = some (.un .trunc .W32 (.bin .mul .W64 (.var 203) (.var 201))) ∧
    wBz64.S0.reg .rdx = some (.lit 0) ∧ wBz64.S0.reg .r8 = some (.var 201) ∧
    wBz64.S1.reg .rax = some (.bin .mul .W64 (.var 203) (.var 201)) ∧
    wBz64.S1.reg .rdx = some (.lit 0) ∧ wBz64.S1.reg .r8 = some (.var 201) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
