module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStoreKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the stores' walks

The walks of the stores' cuts, `cO big` and `cS k`, each leaf checked refuted or handled (`stLive`),
with and without a source: the
`memcpy` of the next output half-row, or the group's end.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wOn := run code jt (cutsFor (cO false).ret) (cO false).i (cO false).S
sym_walk wOb := run code jt (cutsFor (cO true).ret) (cO true).i (cO true).S
sym_walk wS0 := run code jt (cutsFor (cS 0).ret) (cS 0).i (cS 0).S
sym_walk wS1 := run code jt (cutsFor (cS 1).ret) (cS 1).i (cS 1).S
sym_walk wS2 := run code jt (cutsFor (cS 2).ret) (cS 2).i (cS 2).S
sym_walk wS3 := run code jt (cutsFor (cS 3).ret) (cS 3).i (cS 3).S
sym_walk wS4 := run code jt (cutsFor (cS 4).ret) (cS 4).i (cS 4).S
sym_walk wS5 := run code jt (cutsFor (cS 5).ret) (cS 5).i (cS 5).S
sym_walk wS6 := run code jt (cutsFor (cS 6).ret) (cS 6).i (cS 6).S
sym_walk wS7 := run code jt (cutsFor (cS 7).ret) (cS 7).i (cS 7).S
sym_walk wS8 := run code jt (cutsFor (cS 8).ret) (cS 8).i (cS 8).S
sym_walk wS9 := run code jt (cutsFor (cS 9).ret) (cS 9).i (cS 9).S
sym_walk wS10 := run code jt (cutsFor (cS 10).ret) (cS 10).i (cS 10).S
sym_walk wS11 := run code jt (cutsFor (cS 11).ret) (cS 11).i (cS 11).S
sym_walk wS12 := run code jt (cutsFor (cS 12).ret) (cS 12).i (cS 12).S
sym_walk wS13 := run code jt (cutsFor (cS 13).ret) (cS 13).i (cS 13).S
sym_walk wS14 := run code jt (cutsFor (cS 14).ret) (cS 14).i (cS 14).S
sym_walk wS15 := run code jt (cutsFor (cS 15).ret) (cS 15).i (cS 15).S

theorem kOn (s : Bool) :
    ((run code jt (cutsFor (cO false).ret) (cO false).i (cO false).S).getD []).all
    (fun lf => retB (cO false) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cO false) 0 σS len0 [] [] (List.range 8) lf)) = true := by
  rw [wOn]
  revert s
  heavy_decide

theorem kOb (s : Bool) :
    ((run code jt (cutsFor (cO true).ret) (cO true).i (cO true).S).getD []).all
    (fun lf => retB (cO true) lf.stop && (Dead s [4, 5, 6, 7] lf.conds ||
      stLive s (cO true) 1 σS (.var 113) [4] (List.range 8) [5, 6, 7] lf)) = true := by
  rw [wOb]
  revert s
  heavy_decide

theorem kS0 (s : Bool) :
    ((run code jt (cutsFor (cS 0).ret) (cS 0).i (cS 0).S).getD []).all
    (fun lf => retB (cS 0) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 0) 2 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS0]
  revert s
  heavy_decide

theorem kS1 (s : Bool) :
    ((run code jt (cutsFor (cS 1).ret) (cS 1).i (cS 1).S).getD []).all
    (fun lf => retB (cS 1) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 1) 3 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS1]
  revert s
  heavy_decide

theorem kS2 (s : Bool) :
    ((run code jt (cutsFor (cS 2).ret) (cS 2).i (cS 2).S).getD []).all
    (fun lf => retB (cS 2) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 2) 4 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS2]
  revert s
  heavy_decide

theorem kS3 (s : Bool) :
    ((run code jt (cutsFor (cS 3).ret) (cS 3).i (cS 3).S).getD []).all
    (fun lf => retB (cS 3) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 3) 5 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS3]
  revert s
  heavy_decide

theorem kS4 (s : Bool) :
    ((run code jt (cutsFor (cS 4).ret) (cS 4).i (cS 4).S).getD []).all
    (fun lf => retB (cS 4) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 4) 6 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS4]
  revert s
  heavy_decide

theorem kS5 (s : Bool) :
    ((run code jt (cutsFor (cS 5).ret) (cS 5).i (cS 5).S).getD []).all
    (fun lf => retB (cS 5) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 5) 7 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS5]
  revert s
  heavy_decide

theorem kS6 (s : Bool) :
    ((run code jt (cutsFor (cS 6).ret) (cS 6).i (cS 6).S).getD []).all
    (fun lf => retB (cS 6) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 6) 8 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS6]
  revert s
  heavy_decide

theorem kS7 (s : Bool) :
    ((run code jt (cutsFor (cS 7).ret) (cS 7).i (cS 7).S).getD []).all
    (fun lf => retB (cS 7) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 7) 9 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS7]
  revert s
  heavy_decide

theorem kS8 (s : Bool) :
    ((run code jt (cutsFor (cS 8).ret) (cS 8).i (cS 8).S).getD []).all
    (fun lf => retB (cS 8) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 8) 10 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS8]
  revert s
  heavy_decide

theorem kS9 (s : Bool) :
    ((run code jt (cutsFor (cS 9).ret) (cS 9).i (cS 9).S).getD []).all
    (fun lf => retB (cS 9) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 9) 11 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS9]
  revert s
  heavy_decide

theorem kS10 (s : Bool) :
    ((run code jt (cutsFor (cS 10).ret) (cS 10).i (cS 10).S).getD []).all
    (fun lf => retB (cS 10) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 10) 12 [] len2 [] [] (List.range 8) lf)) = true := by
  rw [wS10]
  revert s
  heavy_decide

theorem kS11 (s : Bool) :
    ((run code jt (cutsFor (cS 11).ret) (cS 11).i (cS 11).S).getD []).all
    (fun lf => retB (cS 11) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 11) 13 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS11]
  revert s
  heavy_decide

theorem kS12 (s : Bool) :
    ((run code jt (cutsFor (cS 12).ret) (cS 12).i (cS 12).S).getD []).all
    (fun lf => retB (cS 12) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 12) 14 [] len4 [] [] (List.range 8) lf)) = true := by
  rw [wS12]
  revert s
  heavy_decide

theorem kS13 (s : Bool) :
    ((run code jt (cutsFor (cS 13).ret) (cS 13).i (cS 13).S).getD []).all
    (fun lf => retB (cS 13) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 13) 15 [] (.var 113) [] [] (List.range 8) lf)) = true := by
  rw [wS13]
  revert s
  heavy_decide

theorem kS14 (s : Bool) :
    ((run code jt (cutsFor (cS 14).ret) (cS 14).i (cS 14).S).getD []).all
    (fun lf => retB (cS 14) lf.stop && (Dead s [1, 2, 3] lf.conds ||
      stLive s (cS 14) 16 [] len2 (List.range 8) [] [] lf)) = true := by
  rw [wS14]
  revert s
  heavy_decide

theorem kS15 (s : Bool) :
    ((run code jt (cutsFor (cS 15).ret) (cS 15).i (cS 15).S).getD []).all
    (fun lf => retB (cS 15) lf.stop && (Dead s [5, 6, 7] lf.conds ||
      stLive s (cS 15) 16 [] (.var 113) (List.range 8) [] [] lf)) = true := by
  rw [wS15]
  revert s
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
