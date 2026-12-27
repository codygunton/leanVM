module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the stores' walks with a source

The walks of the stores' cuts, `cO true big` and `cS true k`, each leaf checked refuted or handled (`stLive`): the
`memcpy` of the next output half-row, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wOns := run code jt (cutsFor (cO true false).ret) (cO true false).i (cO true false).S
sym_walk wObs := run code jt (cutsFor (cO true true).ret) (cO true true).i (cO true true).S
sym_walk wS0s := run code jt (cutsFor (cS true 0).ret) (cS true 0).i (cS true 0).S
sym_walk wS1s := run code jt (cutsFor (cS true 1).ret) (cS true 1).i (cS true 1).S
sym_walk wS2s := run code jt (cutsFor (cS true 2).ret) (cS true 2).i (cS true 2).S
sym_walk wS3s := run code jt (cutsFor (cS true 3).ret) (cS true 3).i (cS true 3).S
sym_walk wS4s := run code jt (cutsFor (cS true 4).ret) (cS true 4).i (cS true 4).S
sym_walk wS5s := run code jt (cutsFor (cS true 5).ret) (cS true 5).i (cS true 5).S
sym_walk wS6s := run code jt (cutsFor (cS true 6).ret) (cS true 6).i (cS true 6).S
sym_walk wS7s := run code jt (cutsFor (cS true 7).ret) (cS true 7).i (cS true 7).S
sym_walk wS8s := run code jt (cutsFor (cS true 8).ret) (cS true 8).i (cS true 8).S
sym_walk wS9s := run code jt (cutsFor (cS true 9).ret) (cS true 9).i (cS true 9).S
sym_walk wS10s := run code jt (cutsFor (cS true 10).ret) (cS true 10).i (cS true 10).S
sym_walk wS11s := run code jt (cutsFor (cS true 11).ret) (cS true 11).i (cS true 11).S
sym_walk wS12s := run code jt (cutsFor (cS true 12).ret) (cS true 12).i (cS true 12).S
sym_walk wS13s := run code jt (cutsFor (cS true 13).ret) (cS true 13).i (cS true 13).S
sym_walk wS14s := run code jt (cutsFor (cS true 14).ret) (cS true 14).i (cS true 14).S
sym_walk wS15s := run code jt (cutsFor (cS true 15).ret) (cS true 15).i (cS true 15).S

theorem kOns :
    ((run code jt (cutsFor (cO true false).ret) (cO true false).i (cO true false).S).getD []).all
    (fun lf => retB (cO true false) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cO true false) 0 σS len0 [] [] (List.range 8) lf)) = true := by
  rw [wOns]
  heavy_decide

theorem kObs :
    ((run code jt (cutsFor (cO true true).ret) (cO true true).i (cO true true).S).getD []).all
    (fun lf => retB (cO true true) lf.stop && (Dead true [4, 5, 6, 7] lf.conds ||
      stLive true (cO true true) 1 σS (.var 113) [4] (List.range 8) [5, 6, 7] lf)) = true := by
  rw [wObs]
  heavy_decide

theorem kS0s :
    ((run code jt (cutsFor (cS true 0).ret) (cS true 0).i (cS true 0).S).getD []).all
    (fun lf => retB (cS true 0) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 0) 2 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS0s]
  heavy_decide

theorem kS1s :
    ((run code jt (cutsFor (cS true 1).ret) (cS true 1).i (cS true 1).S).getD []).all
    (fun lf => retB (cS true 1) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 1) 3 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS1s]
  heavy_decide

theorem kS2s :
    ((run code jt (cutsFor (cS true 2).ret) (cS true 2).i (cS true 2).S).getD []).all
    (fun lf => retB (cS true 2) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 2) 4 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS2s]
  heavy_decide

theorem kS3s :
    ((run code jt (cutsFor (cS true 3).ret) (cS true 3).i (cS true 3).S).getD []).all
    (fun lf => retB (cS true 3) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 3) 5 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS3s]
  heavy_decide

theorem kS4s :
    ((run code jt (cutsFor (cS true 4).ret) (cS true 4).i (cS true 4).S).getD []).all
    (fun lf => retB (cS true 4) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 4) 6 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS4s]
  heavy_decide

theorem kS5s :
    ((run code jt (cutsFor (cS true 5).ret) (cS true 5).i (cS true 5).S).getD []).all
    (fun lf => retB (cS true 5) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 5) 7 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS5s]
  heavy_decide

theorem kS6s :
    ((run code jt (cutsFor (cS true 6).ret) (cS true 6).i (cS true 6).S).getD []).all
    (fun lf => retB (cS true 6) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 6) 8 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS6s]
  heavy_decide

theorem kS7s :
    ((run code jt (cutsFor (cS true 7).ret) (cS true 7).i (cS true 7).S).getD []).all
    (fun lf => retB (cS true 7) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 7) 9 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS7s]
  heavy_decide

theorem kS8s :
    ((run code jt (cutsFor (cS true 8).ret) (cS true 8).i (cS true 8).S).getD []).all
    (fun lf => retB (cS true 8) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 8) 10 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS8s]
  heavy_decide

theorem kS9s :
    ((run code jt (cutsFor (cS true 9).ret) (cS true 9).i (cS true 9).S).getD []).all
    (fun lf => retB (cS true 9) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 9) 11 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS9s]
  heavy_decide

theorem kS10s :
    ((run code jt (cutsFor (cS true 10).ret) (cS true 10).i (cS true 10).S).getD []).all
    (fun lf => retB (cS true 10) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 10) 12 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS10s]
  heavy_decide

theorem kS11s :
    ((run code jt (cutsFor (cS true 11).ret) (cS true 11).i (cS true 11).S).getD []).all
    (fun lf => retB (cS true 11) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 11) 13 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS11s]
  heavy_decide

theorem kS12s :
    ((run code jt (cutsFor (cS true 12).ret) (cS true 12).i (cS true 12).S).getD []).all
    (fun lf => retB (cS true 12) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 12) 14 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS12s]
  heavy_decide

theorem kS13s :
    ((run code jt (cutsFor (cS true 13).ret) (cS true 13).i (cS true 13).S).getD []).all
    (fun lf => retB (cS true 13) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 13) 15 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS13s]
  heavy_decide

theorem kS14s :
    ((run code jt (cutsFor (cS true 14).ret) (cS true 14).i (cS true 14).S).getD []).all
    (fun lf => retB (cS true 14) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      stLive true (cS true 14) 16 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS14s]
  heavy_decide

theorem kS15s :
    ((run code jt (cutsFor (cS true 15).ret) (cS true 15).i (cS true 15).S).getD []).all
    (fun lf => retB (cS true 15) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      stLive true (cS true 15) 16 [] (.var 113) (List.range 8) [] [] lf)) = true := by
  rw [wS15s]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
