module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
public import ProverX64V3Clmul.Execute.SegRun.Top.WalkRet
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): the edges from templates whose walks call

A walk with a call goes from the template with the call's return address (`Cut2.withRet`, `At2.walkRet`): its leaves at
the next templates (`A2.Walks`' `ok_…`) from there, and that the template's state does not read the address.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

public section

/-- `ok_Am` with the return address `4923`. -/
theorem ok_Am_4923 :
    edgeOk2 σAm1 (am.withRet 4923) av 13 wAm.S1 [] = true ∧
    ((am.withRet 4923).dirty ++ []).all (covered σAm1 [] (am.withRet 4923) av) = true ∧
    edgeOk2 σAm2 (am.withRet 4923) aq 13 wAm.S2 [] = true ∧
    ((am.withRet 4923).dirty ++ []).all (covered σAm2 [] (am.withRet 4923) aq) = true ∧
    edgeOk2 σAm3 (am.withRet 4923) ao 13 wAm.S3 [] = true ∧
    ((am.withRet 4923).dirty ++ []).all (covered σAm3 [] (am.withRet 4923) ao) = true := by
  decide +kernel

theorem free_Am : stFree none am.S = true := by
  decide +kernel

/-- `ok_Aw` with the return address `1150`. -/
theorem ok_Aw_1150 :
    edgeOk2 σAw0 (aw.withRet 1150) e0 13 wAw.S0 [] = true ∧
    ((aw.withRet 1150).dirty ++ []).all (covered σAw0 [] (aw.withRet 1150) e0) = true ∧
    edgeOk2 [] (aw.withRet 1150) h0 13 wAw.S1 [] = true ∧
    ((aw.withRet 1150).dirty ++ []).all (covered [] [] (aw.withRet 1150) h0) = true ∧
    edgeOk2 σAw2 (aw.withRet 1150) bj 13 wAw.S2 [(0, 0, 2400)] = true ∧
    ((aw.withRet 1150).dirty ++ [(0, 0, 2400)]).all (covered σAw2 [] (aw.withRet 1150) bj) = true ∧
    callOk2 σAw3 [(.rax, 227)] [] (aw.withRet 1150) am 13 wAw.S3 [(0, 0, 2400)] [] [] = true ∧
    ((aw.withRet 1150).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σAw3 (exOf [(.rax, 227)] []) (aw.withRet 1150) am) = true ∧
    wAw.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_Aw : stFree none aw.S = true := by
  decide +kernel

/-- `ok_Bj` with the return address `1274`. -/
theorem ok_Bj_1274 :
    edgeOk2 σBj1 (bj.withRet 1274) cmp 13 wBj.S1 [] = true ∧
    ((bj.withRet 1274).dirty ++ []).all (covered σBj1 [] (bj.withRet 1274) cmp) = true ∧
    callOk2 σBj2 [(.rax, 243)] [] (bj.withRet 1274) bm 13 wBj.S2 [(0, 0, 2400)] [] [] = true ∧
    ((bj.withRet 1274).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σBj2 (exOf [(.rax, 243)] []) (bj.withRet 1274) bm) = true ∧
    wBj.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `ok_Bj` with the return address `5036`. -/
theorem ok_Bj_5036 :
    edgeOk2 σBj1 (bj.withRet 5036) cmp 13 wBj.S1 [] = true ∧
    ((bj.withRet 5036).dirty ++ []).all (covered σBj1 [] (bj.withRet 5036) cmp) = true ∧
    callOk2 σBj2 [(.rax, 243)] [] (bj.withRet 5036) bm 13 wBj.S2 [(0, 0, 2400)] [] [] = true ∧
    ((bj.withRet 5036).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σBj2 (exOf [(.rax, 243)] []) (bj.withRet 5036) bm) = true ∧
    wBj.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_Bj : stFree none bj.S = true := by
  decide +kernel

/-- `ok_Bm` with the return address `5036`. -/
theorem ok_Bm_5036 :
    edgeOk2 σBm1 (bm.withRet 5036) bv 13 wBm.S1 [] = true ∧
    ((bm.withRet 5036).dirty ++ []).all (covered σBm1 [] (bm.withRet 5036) bv) = true ∧
    edgeOk2 σBm2 (bm.withRet 5036) bo 13 wBm.S2 [] = true ∧
    ((bm.withRet 5036).dirty ++ []).all (covered σBm2 [] (bm.withRet 5036) bo) = true := by
  decide +kernel

theorem free_Bm : stFree none bm.S = true := by
  decide +kernel

/-- `ok_Cmp` with the return address `1653`. -/
theorem ok_Cmp_1653 :
    edgeOk2 [] (cmp.withRet 1653) dc 13 wCmp.S0 [] = true ∧
    ((cmp.withRet 1653).dirty ++ []).all (covered [] [] (cmp.withRet 1653) dc) = true ∧
    callOk2 [] [] [] (cmp.withRet 1653) dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1653).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (cmp.withRet 1653) dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] (cmp.withRet 1653) dc 13 wCmp.S0 [] = true ∧
    ((cmp.withRet 1653).dirty ++ []).all (covered [] [] (cmp.withRet 1653) dc) = true ∧
    callOk2 [] [] [] (cmp.withRet 1653) dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1653).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (cmp.withRet 1653) dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [(.rax, 252)] [] (cmp.withRet 1653) bc 13 wCmp.S2 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1653).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 252)] []) (cmp.withRet 1653) bc) = true ∧
    wCmp.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `ok_Cmp` with the return address `1354`. -/
theorem ok_Cmp_1354 :
    edgeOk2 [] (cmp.withRet 1354) dc 13 wCmp.S0 [] = true ∧
    ((cmp.withRet 1354).dirty ++ []).all (covered [] [] (cmp.withRet 1354) dc) = true ∧
    callOk2 [] [] [] (cmp.withRet 1354) dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1354).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (cmp.withRet 1354) dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] (cmp.withRet 1354) dc 13 wCmp.S0 [] = true ∧
    ((cmp.withRet 1354).dirty ++ []).all (covered [] [] (cmp.withRet 1354) dc) = true ∧
    callOk2 [] [] [] (cmp.withRet 1354) dc 13 wCmp.S1 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1354).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (cmp.withRet 1354) dc) = true ∧
    wCmp.S1.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [(.rax, 252)] [] (cmp.withRet 1354) bc 13 wCmp.S2 [(0, 0, 2400)] [] [] = true ∧
    ((cmp.withRet 1354).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 252)] []) (cmp.withRet 1354) bc) = true ∧
    wCmp.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_Cmp : stFree none cmp.S = true := by
  decide +kernel

/-- `ok_Bc` with the return address `1653`. -/
theorem ok_Bc_1653 :
    edgeOk2 [] (bc.withRet 1653) dc 13 wBc.S0 [] = true ∧
    ((bc.withRet 1653).dirty ++ []).all (covered [] [] (bc.withRet 1653) dc) = true ∧
    callOk2 [] [] [] (bc.withRet 1653) dc 13 wBc.S1 [(0, 0, 2400)] [] [] = true ∧
    ((bc.withRet 1653).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (bc.withRet 1653) dc) = true ∧
    wBc.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] (bc.withRet 1653) f2 13 wBc.S2 [] = true ∧
    ((bc.withRet 1653).dirty ++ []).all (covered [] [] (bc.withRet 1653) f2) = true ∧
    callOk2 [] [] [] (bc.withRet 1653) f1 13 wBc.S3 [(0, 0, 2400)] [] [] = true ∧
    ((bc.withRet 1653).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (bc.withRet 1653) f1) = true ∧
    wBc.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `ok_Bc` with the return address `1361`. -/
theorem ok_Bc_1361 :
    edgeOk2 [] (bc.withRet 1361) dc 13 wBc.S0 [] = true ∧
    ((bc.withRet 1361).dirty ++ []).all (covered [] [] (bc.withRet 1361) dc) = true ∧
    callOk2 [] [] [] (bc.withRet 1361) dc 13 wBc.S1 [(0, 0, 2400)] [] [] = true ∧
    ((bc.withRet 1361).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (bc.withRet 1361) dc) = true ∧
    wBc.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 [] (bc.withRet 1361) f2 13 wBc.S2 [] = true ∧
    ((bc.withRet 1361).dirty ++ []).all (covered [] [] (bc.withRet 1361) f2) = true ∧
    callOk2 [] [] [] (bc.withRet 1361) f1 13 wBc.S3 [(0, 0, 2400)] [] [] = true ∧
    ((bc.withRet 1361).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (bc.withRet 1361) f1) = true ∧
    wBc.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_Bc : stFree none bc.S = true := by
  decide +kernel

/-- `ok_F1` with the return address `1363`. -/
theorem ok_F1_1363 :
    callOk2 [] [] [] (f1.withRet 1363) f2 13 wF1.S0 [(0, 0, 2400)] [] [] = true ∧
    ((f1.withRet 1363).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (f1.withRet 1363) f2) = true ∧
    wF1.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_F1 : stFree none f1.S = true := by
  decide +kernel

/-- `ok_F2` with the return address `1368`. -/
theorem ok_F2_1368 :
    callOk2 [] [] [(0, 1032, 253), (0, 1040, 254), (0, 1056, 255)] (f2.withRet 1368) ta0 13 wF2.S0 [(0, 0, 2400)] [(0,
        1032, 1080)] [] = true ∧
    ((f2.withRet 1368).dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1080)]).all
      (covered [] (exOf [] [(0, 1032, 253), (0, 1040, 254), (0, 1056, 255)]) (f2.withRet 1368) ta0) = true ∧
    wF2.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_F2 : stFree none f2.S = true := by
  decide +kernel

/-- `ok_D184` with the return address `1545`. -/
theorem ok_D184_1545 :
    callOk2 [] [] [] (d184.withRet 1545) dp 13 wD184.S0 [(0, 0, 2400)] [] [] = true ∧
    ((d184.withRet 1545).dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) (d184.withRet 1545) dp) = true ∧
    wD184.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem free_D184 : stFree none d184.S = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
