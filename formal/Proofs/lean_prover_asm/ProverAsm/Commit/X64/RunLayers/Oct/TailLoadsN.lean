module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailLoadKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the loads' walks without a source

The walks of the loads' cuts, `cWh false` (`r ≥ 4`) and `cL false k` (after the `memcpy` of half-row `k`), each leaf
checked refuted or handled (`ldLive`). Half-row `k` comes from the buffer (`σBuf`), with `r < 4` the next half is past
`n` (`σZero`), with `r > 4` the next row's first half is loaded whole (`σWhole`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wWhn := run code (jumpTable code) (cutsFor (cWh false).ret) (cWh false).i (cWh false).S
sym_walk wL0n := run code (jumpTable code) (cutsFor (cL false 0).ret) (cL false 0).i (cL false 0).S
sym_walk wL1n := run code (jumpTable code) (cutsFor (cL false 1).ret) (cL false 1).i (cL false 1).S
sym_walk wL2n := run code (jumpTable code) (cutsFor (cL false 2).ret) (cL false 2).i (cL false 2).S
sym_walk wL3n := run code (jumpTable code) (cutsFor (cL false 3).ret) (cL false 3).i (cL false 3).S
sym_walk wL4n := run code (jumpTable code) (cutsFor (cL false 4).ret) (cL false 4).i (cL false 4).S
sym_walk wL5n := run code (jumpTable code) (cutsFor (cL false 5).ret) (cL false 5).i (cL false 5).S
sym_walk wL6n := run code (jumpTable code) (cutsFor (cL false 6).ret) (cL false 6).i (cL false 6).S
sym_walk wL7n := run code (jumpTable code) (cutsFor (cL false 7).ret) (cL false 7).i (cL false 7).S
sym_walk wL8n := run code (jumpTable code) (cutsFor (cL false 8).ret) (cL false 8).i (cL false 8).S
sym_walk wL9n := run code (jumpTable code) (cutsFor (cL false 9).ret) (cL false 9).i (cL false 9).S
sym_walk wL10n := run code (jumpTable code) (cutsFor (cL false 10).ret) (cL false 10).i (cL false 10).S
sym_walk wL11n := run code (jumpTable code) (cutsFor (cL false 11).ret) (cL false 11).i (cL false 11).S
sym_walk wL12n := run code (jumpTable code) (cutsFor (cL false 12).ret) (cL false 12).i (cL false 12).S
sym_walk wL13n := run code (jumpTable code) (cutsFor (cL false 13).ret) (cL false 13).i (cL false 13).S
sym_walk wL14n := run code (jumpTable code) (cutsFor (cL false 14).ret) (cL false 14).i (cL false 14).S
sym_walk wL15n := run code (jumpTable code) (cutsFor (cL false 15).ret) (cL false 15).i (cL false 15).S

theorem kWhn : ((run code (jumpTable code) (cutsFor (cWh false).ret) (cWh false).i (cWh false).S).getD []).all
    (fun lf => retB (cWh false) lf.stop && (Dead false [4, 5, 6, 7] lf.conds ||
      ldLive false (cWh false) 1 (σWhole false 0) (σWE false) (a84 (rowV false 0)) (.var 113) [0, 1, 2, 3, 4]
        [0, 1, 2, 3, 5, 6, 7] lf)) = true := by
  rw [wWhn]
  heavy_decide
theorem kL0n : ((run code (jumpTable code) (cutsFor (cL false 0).ret) (cL false 0).i (cL false 0).S).getD []).all
    (fun lf => retB (cL false 0) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 0) 2 (σLd false 0) (σLd false 0) (a8 (rowV false 1)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL0n]
  heavy_decide
theorem kL1n : ((run code (jumpTable code) (cutsFor (cL false 1).ret) (cL false 1).i (cL false 1).S).getD []).all
    (fun lf => retB (cL false 1) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 1) 3 (σLd false 1) (σLd false 1) (a84 (rowV false 1)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL1n]
  heavy_decide
theorem kL2n : ((run code (jumpTable code) (cutsFor (cL false 2).ret) (cL false 2).i (cL false 2).S).getD []).all
    (fun lf => retB (cL false 2) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 2) 4 (σLd false 2) (σLd false 2) (a8 (rowV false 2)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL2n]
  heavy_decide
theorem kL3n : ((run code (jumpTable code) (cutsFor (cL false 3).ret) (cL false 3).i (cL false 3).S).getD []).all
    (fun lf => retB (cL false 3) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 3) 5 (σLd false 3) (σLd false 3) (a84 (rowV false 2)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL3n]
  heavy_decide
theorem kL4n : ((run code (jumpTable code) (cutsFor (cL false 4).ret) (cL false 4).i (cL false 4).S).getD []).all
    (fun lf => retB (cL false 4) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 4) 6 (σLd false 4) (σLd false 4) (a8 (rowV false 3)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL4n]
  heavy_decide
theorem kL5n : ((run code (jumpTable code) (cutsFor (cL false 5).ret) (cL false 5).i (cL false 5).S).getD []).all
    (fun lf => retB (cL false 5) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 5) 7 (σLd false 5) (σLd false 5) (a84 (rowV false 3)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL5n]
  heavy_decide
theorem kL6n : ((run code (jumpTable code) (cutsFor (cL false 6).ret) (cL false 6).i (cL false 6).S).getD []).all
    (fun lf => retB (cL false 6) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 6) 8 (σLd false 6) (σLd false 6) (a8 (rowV false 4)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL6n]
  heavy_decide
theorem kL7n : ((run code (jumpTable code) (cutsFor (cL false 7).ret) (cL false 7).i (cL false 7).S).getD []).all
    (fun lf => retB (cL false 7) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 7) 9 (σLd false 7) (σLd false 7) (a84 (rowV false 4)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL7n]
  heavy_decide
theorem kL8n : ((run code (jumpTable code) (cutsFor (cL false 8).ret) (cL false 8).i (cL false 8).S).getD []).all
    (fun lf => retB (cL false 8) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 8) 10 (σLd false 8) (σLd false 8) (a8 (rowV false 5)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL8n]
  heavy_decide
theorem kL9n : ((run code (jumpTable code) (cutsFor (cL false 9).ret) (cL false 9).i (cL false 9).S).getD []).all
    (fun lf => retB (cL false 9) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 9) 11 (σLd false 9) (σLd false 9) (a84 (rowV false 5)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL9n]
  heavy_decide
theorem kL10n : ((run code (jumpTable code) (cutsFor (cL false 10).ret) (cL false 10).i (cL false 10).S).getD []).all
    (fun lf => retB (cL false 10) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 10) 12 (σLd false 10) (σLd false 10) (a8 (rowV false 6)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL10n]
  heavy_decide
theorem kL11n : ((run code (jumpTable code) (cutsFor (cL false 11).ret) (cL false 11).i (cL false 11).S).getD []).all
    (fun lf => retB (cL false 11) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 11) 13 (σLd false 11) (σLd false 11) (a84 (rowV false 6)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL11n]
  heavy_decide
theorem kL12n : ((run code (jumpTable code) (cutsFor (cL false 12).ret) (cL false 12).i (cL false 12).S).getD []).all
    (fun lf => retB (cL false 12) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 12) 14 (σLd false 12) (σLd false 12) (a8 (rowV false 7)) (.var 111)
        [] (List.range 8) lf)) = true := by
  rw [wL12n]
  heavy_decide
theorem kL13n : ((run code (jumpTable code) (cutsFor (cL false 13).ret) (cL false 13).i (cL false 13).S).getD []).all
    (fun lf => retB (cL false 13) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 13) 15 (σLd false 13) (σLd false 13) (a84 (rowV false 7)) (.var 113)
        [] (List.range 8) lf)) = true := by
  rw [wL13n]
  heavy_decide
theorem kL14n : ((run code (jumpTable code) (cutsFor (cL false 14).ret) (cL false 14).i (cL false 14).S).getD []).all
    (fun lf => retB (cL false 14) lf.stop && (Dead false [1, 2, 3] lf.conds ||
      ldLive false (cL false 14) 16 (σLd false 14) (σLd false 14) (a8 (rowV false 8)) (.var 111)
        (List.range 8) [] lf)) = true := by
  rw [wL14n]
  heavy_decide
theorem kL15n : ((run code (jumpTable code) (cutsFor (cL false 15).ret) (cL false 15).i (cL false 15).S).getD []).all
    (fun lf => retB (cL false 15) lf.stop && (Dead false [5, 6, 7] lf.conds ||
      ldLive false (cL false 15) 16 (σLd false 15) (σLd false 15) (a84 (rowV false 8)) (.var 113)
        (List.range 8) [] lf)) = true := by
  rw [wL15n]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
