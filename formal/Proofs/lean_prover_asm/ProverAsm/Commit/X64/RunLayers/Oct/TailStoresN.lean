module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the stores' walks without a source

The walks of the stores' cuts, `cO false big` and `cS false k`, each leaf checked refuted or handled (`stLive`): the
`memcpy` of the next output half-row, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wOnn := run code jt (cutsFor (cO false false).ret) (cO false false).i (cO false false).S
sym_walk wObn := run code jt (cutsFor (cO false true).ret) (cO false true).i (cO false true).S
sym_walk wS0n := run code jt (cutsFor (cS false 0).ret) (cS false 0).i (cS false 0).S
sym_walk wS1n := run code jt (cutsFor (cS false 1).ret) (cS false 1).i (cS false 1).S
sym_walk wS2n := run code jt (cutsFor (cS false 2).ret) (cS false 2).i (cS false 2).S
sym_walk wS3n := run code jt (cutsFor (cS false 3).ret) (cS false 3).i (cS false 3).S
sym_walk wS4n := run code jt (cutsFor (cS false 4).ret) (cS false 4).i (cS false 4).S
sym_walk wS5n := run code jt (cutsFor (cS false 5).ret) (cS false 5).i (cS false 5).S
sym_walk wS6n := run code jt (cutsFor (cS false 6).ret) (cS false 6).i (cS false 6).S
sym_walk wS7n := run code jt (cutsFor (cS false 7).ret) (cS false 7).i (cS false 7).S
sym_walk wS8n := run code jt (cutsFor (cS false 8).ret) (cS false 8).i (cS false 8).S
sym_walk wS9n := run code jt (cutsFor (cS false 9).ret) (cS false 9).i (cS false 9).S
sym_walk wS10n := run code jt (cutsFor (cS false 10).ret) (cS false 10).i (cS false 10).S
sym_walk wS11n := run code jt (cutsFor (cS false 11).ret) (cS false 11).i (cS false 11).S
sym_walk wS12n := run code jt (cutsFor (cS false 12).ret) (cS false 12).i (cS false 12).S
sym_walk wS13n := run code jt (cutsFor (cS false 13).ret) (cS false 13).i (cS false 13).S
sym_walk wS14n := run code jt (cutsFor (cS false 14).ret) (cS false 14).i (cS false 14).S
sym_walk wS15n := run code jt (cutsFor (cS false 15).ret) (cS false 15).i (cS false 15).S

theorem kOnn :
    ((run code jt (cutsFor (cO false false).ret) (cO false false).i (cO false false).S).getD []).all
    (fun lf => retB (cO false false) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cO false false) 0 σS len0 [] [] (List.range 8) lf)) = true := by
  rw [wOnn]
  heavy_decide

theorem kObn :
    ((run code jt (cutsFor (cO false true).ret) (cO false true).i (cO false true).S).getD []).all
    (fun lf => retB (cO false true) lf.stop && (Dead false [4, 5, 6, 7] lf.conds ||
      stLive false (cO false true) 1 σS (.var 113) [4] (List.range 8) [5, 6, 7] lf)) = true := by
  rw [wObn]
  heavy_decide

theorem kS0n :
    ((run code jt (cutsFor (cS false 0).ret) (cS false 0).i (cS false 0).S).getD []).all
    (fun lf => retB (cS false 0) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 0) 2 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS0n]
  heavy_decide

theorem kS1n :
    ((run code jt (cutsFor (cS false 1).ret) (cS false 1).i (cS false 1).S).getD []).all
    (fun lf => retB (cS false 1) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 1) 3 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS1n]
  heavy_decide

theorem kS2n :
    ((run code jt (cutsFor (cS false 2).ret) (cS false 2).i (cS false 2).S).getD []).all
    (fun lf => retB (cS false 2) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 2) 4 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS2n]
  heavy_decide

theorem kS3n :
    ((run code jt (cutsFor (cS false 3).ret) (cS false 3).i (cS false 3).S).getD []).all
    (fun lf => retB (cS false 3) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 3) 5 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS3n]
  heavy_decide

theorem kS4n :
    ((run code jt (cutsFor (cS false 4).ret) (cS false 4).i (cS false 4).S).getD []).all
    (fun lf => retB (cS false 4) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 4) 6 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS4n]
  heavy_decide

theorem kS5n :
    ((run code jt (cutsFor (cS false 5).ret) (cS false 5).i (cS false 5).S).getD []).all
    (fun lf => retB (cS false 5) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 5) 7 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS5n]
  heavy_decide

theorem kS6n :
    ((run code jt (cutsFor (cS false 6).ret) (cS false 6).i (cS false 6).S).getD []).all
    (fun lf => retB (cS false 6) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 6) 8 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS6n]
  heavy_decide

theorem kS7n :
    ((run code jt (cutsFor (cS false 7).ret) (cS false 7).i (cS false 7).S).getD []).all
    (fun lf => retB (cS false 7) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 7) 9 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS7n]
  heavy_decide

theorem kS8n :
    ((run code jt (cutsFor (cS false 8).ret) (cS false 8).i (cS false 8).S).getD []).all
    (fun lf => retB (cS false 8) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 8) 10 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS8n]
  heavy_decide

theorem kS9n :
    ((run code jt (cutsFor (cS false 9).ret) (cS false 9).i (cS false 9).S).getD []).all
    (fun lf => retB (cS false 9) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 9) 11 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS9n]
  heavy_decide

theorem kS10n :
    ((run code jt (cutsFor (cS false 10).ret) (cS false 10).i (cS false 10).S).getD []).all
    (fun lf => retB (cS false 10) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 10) 12 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS10n]
  heavy_decide

theorem kS11n :
    ((run code jt (cutsFor (cS false 11).ret) (cS false 11).i (cS false 11).S).getD []).all
    (fun lf => retB (cS false 11) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 11) 13 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS11n]
  heavy_decide

theorem kS12n :
    ((run code jt (cutsFor (cS false 12).ret) (cS false 12).i (cS false 12).S).getD []).all
    (fun lf => retB (cS false 12) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 12) 14 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS12n]
  heavy_decide

theorem kS13n :
    ((run code jt (cutsFor (cS false 13).ret) (cS false 13).i (cS false 13).S).getD []).all
    (fun lf => retB (cS false 13) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 13) 15 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS13n]
  heavy_decide

theorem kS14n :
    ((run code jt (cutsFor (cS false 14).ret) (cS false 14).i (cS false 14).S).getD []).all
    (fun lf => retB (cS false 14) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      stLive false (cS false 14) 16 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS14n]
  heavy_decide

theorem kS15n :
    ((run code jt (cutsFor (cS false 15).ret) (cS false 15).i (cS false 15).S).getD []).all
    (fun lf => retB (cS false 15) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      stLive false (cS false 15) 16 [] (.var 113) (List.range 8) [] [] lf)) = true := by
  rw [wS15n]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
