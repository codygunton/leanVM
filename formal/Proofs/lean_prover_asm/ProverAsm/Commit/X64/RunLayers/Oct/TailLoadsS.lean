module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the loads' walks with a source

The walks of the loads' cuts, `cWh true` (`r ≥ 4`) and `cL true k` (after the `memcpy` of half-row `k`), each leaf
checked refuted or handled (`ldLive`). Half-row `k` comes from the buffer (`σBuf`), with `r < 4` the next half is past
`n` (`σZero`), with `r > 4` the next row's first half is loaded whole (`σWhole`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wWhs := run code (jumpTable code) (cutsFor (cWh true).ret) (cWh true).i (cWh true).S
sym_walk wL0s := run code (jumpTable code) (cutsFor (cL true 0).ret) (cL true 0).i (cL true 0).S
sym_walk wL1s := run code (jumpTable code) (cutsFor (cL true 1).ret) (cL true 1).i (cL true 1).S
sym_walk wL2s := run code (jumpTable code) (cutsFor (cL true 2).ret) (cL true 2).i (cL true 2).S
sym_walk wL3s := run code (jumpTable code) (cutsFor (cL true 3).ret) (cL true 3).i (cL true 3).S
sym_walk wL4s := run code (jumpTable code) (cutsFor (cL true 4).ret) (cL true 4).i (cL true 4).S
sym_walk wL5s := run code (jumpTable code) (cutsFor (cL true 5).ret) (cL true 5).i (cL true 5).S
sym_walk wL6s := run code (jumpTable code) (cutsFor (cL true 6).ret) (cL true 6).i (cL true 6).S
sym_walk wL7s := run code (jumpTable code) (cutsFor (cL true 7).ret) (cL true 7).i (cL true 7).S
sym_walk wL8s := run code (jumpTable code) (cutsFor (cL true 8).ret) (cL true 8).i (cL true 8).S
sym_walk wL9s := run code (jumpTable code) (cutsFor (cL true 9).ret) (cL true 9).i (cL true 9).S
sym_walk wL10s := run code (jumpTable code) (cutsFor (cL true 10).ret) (cL true 10).i (cL true 10).S
sym_walk wL11s := run code (jumpTable code) (cutsFor (cL true 11).ret) (cL true 11).i (cL true 11).S
sym_walk wL12s := run code (jumpTable code) (cutsFor (cL true 12).ret) (cL true 12).i (cL true 12).S
sym_walk wL13s := run code (jumpTable code) (cutsFor (cL true 13).ret) (cL true 13).i (cL true 13).S
sym_walk wL14s := run code (jumpTable code) (cutsFor (cL true 14).ret) (cL true 14).i (cL true 14).S
sym_walk wL15s := run code (jumpTable code) (cutsFor (cL true 15).ret) (cL true 15).i (cL true 15).S

theorem kWhs : ((run code (jumpTable code) (cutsFor (cWh true).ret) (cWh true).i (cWh true).S).getD []).all
    (fun lf => retB (cWh true) lf.stop && (Dead true [4, 5, 6, 7] lf.conds ||
      ldLive true (cWh true) 1 (σWhole true 0) (σWE true) (a84 (rowV true 0)) (.var 113) [0, 1, 2, 3, 4]
        [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [wWhs]
  heavy_decide
theorem kL0s : ((run code (jumpTable code) (cutsFor (cL true 0).ret) (cL true 0).i (cL true 0).S).getD []).all
    (fun lf => retB (cL true 0) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 0) 2 (σLd true 0) (σLd true 0) (a8 (rowV true 1)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL0s]
  heavy_decide
theorem kL1s : ((run code (jumpTable code) (cutsFor (cL true 1).ret) (cL true 1).i (cL true 1).S).getD []).all
    (fun lf => retB (cL true 1) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 1) 3 (σLd true 1) (σLd true 1) (a84 (rowV true 1)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL1s]
  heavy_decide
theorem kL2s : ((run code (jumpTable code) (cutsFor (cL true 2).ret) (cL true 2).i (cL true 2).S).getD []).all
    (fun lf => retB (cL true 2) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 2) 4 (σLd true 2) (σLd true 2) (a8 (rowV true 2)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL2s]
  heavy_decide
theorem kL3s : ((run code (jumpTable code) (cutsFor (cL true 3).ret) (cL true 3).i (cL true 3).S).getD []).all
    (fun lf => retB (cL true 3) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 3) 5 (σLd true 3) (σLd true 3) (a84 (rowV true 2)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL3s]
  heavy_decide
theorem kL4s : ((run code (jumpTable code) (cutsFor (cL true 4).ret) (cL true 4).i (cL true 4).S).getD []).all
    (fun lf => retB (cL true 4) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 4) 6 (σLd true 4) (σLd true 4) (a8 (rowV true 3)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL4s]
  heavy_decide
theorem kL5s : ((run code (jumpTable code) (cutsFor (cL true 5).ret) (cL true 5).i (cL true 5).S).getD []).all
    (fun lf => retB (cL true 5) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 5) 7 (σLd true 5) (σLd true 5) (a84 (rowV true 3)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL5s]
  heavy_decide
theorem kL6s : ((run code (jumpTable code) (cutsFor (cL true 6).ret) (cL true 6).i (cL true 6).S).getD []).all
    (fun lf => retB (cL true 6) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 6) 8 (σLd true 6) (σLd true 6) (a8 (rowV true 4)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL6s]
  heavy_decide
theorem kL7s : ((run code (jumpTable code) (cutsFor (cL true 7).ret) (cL true 7).i (cL true 7).S).getD []).all
    (fun lf => retB (cL true 7) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 7) 9 (σLd true 7) (σLd true 7) (a84 (rowV true 4)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL7s]
  heavy_decide
theorem kL8s : ((run code (jumpTable code) (cutsFor (cL true 8).ret) (cL true 8).i (cL true 8).S).getD []).all
    (fun lf => retB (cL true 8) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 8) 10 (σLd true 8) (σLd true 8) (a8 (rowV true 5)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL8s]
  heavy_decide
theorem kL9s : ((run code (jumpTable code) (cutsFor (cL true 9).ret) (cL true 9).i (cL true 9).S).getD []).all
    (fun lf => retB (cL true 9) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 9) 11 (σLd true 9) (σLd true 9) (a84 (rowV true 5)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL9s]
  heavy_decide
theorem kL10s : ((run code (jumpTable code) (cutsFor (cL true 10).ret) (cL true 10).i (cL true 10).S).getD []).all
    (fun lf => retB (cL true 10) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 10) 12 (σLd true 10) (σLd true 10) (a8 (rowV true 6)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL10s]
  heavy_decide
theorem kL11s : ((run code (jumpTable code) (cutsFor (cL true 11).ret) (cL true 11).i (cL true 11).S).getD []).all
    (fun lf => retB (cL true 11) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 11) 13 (σLd true 11) (σLd true 11) (a84 (rowV true 6)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL11s]
  heavy_decide
theorem kL12s : ((run code (jumpTable code) (cutsFor (cL true 12).ret) (cL true 12).i (cL true 12).S).getD []).all
    (fun lf => retB (cL true 12) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 12) 14 (σLd true 12) (σLd true 12) (a8 (rowV true 7)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL12s]
  heavy_decide
theorem kL13s : ((run code (jumpTable code) (cutsFor (cL true 13).ret) (cL true 13).i (cL true 13).S).getD []).all
    (fun lf => retB (cL true 13) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 13) 15 (σLd true 13) (σLd true 13) (a84 (rowV true 7)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL13s]
  heavy_decide
theorem kL14s : ((run code (jumpTable code) (cutsFor (cL true 14).ret) (cL true 14).i (cL true 14).S).getD []).all
    (fun lf => retB (cL true 14) lf.stop && (Dead true [1, 2, 3] lf.conds ||
      ldLive true (cL true 14) 16 (σLd true 14) (σLd true 14) (a8 (rowV true 8)) (.var 111)
        (List.range 8) [] lf)) = true := by
  rw [wL14s]
  heavy_decide
theorem kL15s : ((run code (jumpTable code) (cutsFor (cL true 15).ret) (cL true 15).i (cL true 15).S).getD []).all
    (fun lf => retB (cL true 15) lf.stop && (Dead true [5, 6, 7] lf.conds ||
      ldLive true (cL true 15) 16 (σLd true 15) (σLd true 15) (a84 (rowV true 8)) (.var 113)
        (List.range 8) [] lf)) = true := by
  rw [wL15s]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
