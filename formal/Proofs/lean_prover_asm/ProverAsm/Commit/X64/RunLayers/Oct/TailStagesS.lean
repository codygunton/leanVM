module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the schedule's walks with a source

The walks of the schedule's cuts `cT true q`, each leaf checked by `altOk` against `nxt q`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT0s := run code (jumpTable code) (cutsFor 0) (cT true 0).i (cT true 0).S
sym_walk wT1s := run code (jumpTable code) (cutsFor 0) (cT true 1).i (cT true 1).S
sym_walk wT2s := run code (jumpTable code) (cutsFor 0) (cT true 2).i (cT true 2).S
sym_walk wT3s := run code (jumpTable code) (cutsFor 0) (cT true 3).i (cT true 3).S
sym_walk wT4s := run code (jumpTable code) (cutsFor 0) (cT true 4).i (cT true 4).S
sym_walk wT5s := run code (jumpTable code) (cutsFor 0) (cT true 5).i (cT true 5).S
sym_walk wT6s := run code (jumpTable code) (cutsFor 0) (cT true 6).i (cT true 6).S
sym_walk wT7s := run code (jumpTable code) (cutsFor 0) (cT true 7).i (cT true 7).S
sym_walk wT8s := run code (jumpTable code) (cutsFor 0) (cT true 8).i (cT true 8).S
sym_walk wT9s := run code (jumpTable code) (cutsFor 0) (cT true 9).i (cT true 9).S
sym_walk wT10s := run code (jumpTable code) (cutsFor 0) (cT true 10).i (cT true 10).S

theorem kT0s : ((run code (jumpTable code) (cutsFor 0) (cT true 0).i (cT true 0).S).getD []).all
    (fun lf => retB (cT true 0) lf.stop && (false || (nxt 0).any fun al =>
      altOk true false (cT true 0) (laneL (stg 0).Y (stg 0).F) (ghS 200) (stg 0).z al lf)) = true := by
  rw [wT0s]
  heavy_decide
theorem kT1s : ((run code (jumpTable code) (cutsFor 0) (cT true 1).i (cT true 1).S).getD []).all
    (fun lf => retB (cT true 1) lf.stop && (false || (nxt 1).any fun al =>
      altOk true false (cT true 1) (laneL (stg 1).Y (stg 1).F) (ghS 200) (stg 1).z al lf)) = true := by
  rw [wT1s]
  heavy_decide
theorem kT2s : ((run code (jumpTable code) (cutsFor 0) (cT true 2).i (cT true 2).S).getD []).all
    (fun lf => retB (cT true 2) lf.stop && (false || (nxt 2).any fun al =>
      altOk true false (cT true 2) (laneL (stg 2).Y (stg 2).F) (ghS 200) (stg 2).z al lf)) = true := by
  rw [wT2s]
  heavy_decide
theorem kT3s : ((run code (jumpTable code) (cutsFor 0) (cT true 3).i (cT true 3).S).getD []).all
    (fun lf => retB (cT true 3) lf.stop && (false || (nxt 3).any fun al =>
      altOk true false (cT true 3) (laneL (stg 3).Y (stg 3).F) (ghS 200) (stg 3).z al lf)) = true := by
  rw [wT3s]
  heavy_decide
theorem kT4s : ((run code (jumpTable code) (cutsFor 0) (cT true 4).i (cT true 4).S).getD []).all
    (fun lf => retB (cT true 4) lf.stop && (false || (nxt 4).any fun al =>
      altOk true false (cT true 4) (laneL (stg 4).Y (stg 4).F) (ghS 200) (stg 4).z al lf)) = true := by
  rw [wT4s]
  heavy_decide
theorem kT5s : ((run code (jumpTable code) (cutsFor 0) (cT true 5).i (cT true 5).S).getD []).all
    (fun lf => retB (cT true 5) lf.stop && (false || (nxt 5).any fun al =>
      altOk true false (cT true 5) (laneL (stg 5).Y (stg 5).F) (ghS 200) (stg 5).z al lf)) = true := by
  rw [wT5s]
  heavy_decide
theorem kT6s : ((run code (jumpTable code) (cutsFor 0) (cT true 6).i (cT true 6).S).getD []).all
    (fun lf => retB (cT true 6) lf.stop && (false || (nxt 6).any fun al =>
      altOk true false (cT true 6) (laneL (stg 6).Y (stg 6).F) (ghS 200) (stg 6).z al lf)) = true := by
  rw [wT6s]
  heavy_decide
theorem kT7s : ((run code (jumpTable code) (cutsFor 0) (cT true 7).i (cT true 7).S).getD []).all
    (fun lf => retB (cT true 7) lf.stop && (false || (nxt 7).any fun al =>
      altOk true false (cT true 7) (laneL (stg 7).Y (stg 7).F) (ghS 200) (stg 7).z al lf)) = true := by
  rw [wT7s]
  heavy_decide
theorem kT8s : ((run code (jumpTable code) (cutsFor 0) (cT true 8).i (cT true 8).S).getD []).all
    (fun lf => retB (cT true 8) lf.stop && (false || (nxt 8).any fun al =>
      altOk true false (cT true 8) (laneL (stg 8).Y (stg 8).F) (ghS 200) (stg 8).z al lf)) = true := by
  rw [wT8s]
  heavy_decide
theorem kT9s : ((run code (jumpTable code) (cutsFor 0) (cT true 9).i (cT true 9).S).getD []).all
    (fun lf => retB (cT true 9) lf.stop && (false || (nxt 9).any fun al =>
      altOk true false (cT true 9) (laneL (stg 9).Y (stg 9).F) (ghS 200) (stg 9).z al lf)) = true := by
  rw [wT9s]
  heavy_decide
theorem kT10s : ((run code (jumpTable code) (cutsFor 0) (cT true 10).i (cT true 10).S).getD []).all
    (fun lf => retB (cT true 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk true false (cT true 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10s]
  heavy_decide
theorem kT10sb : ((run code (jumpTable code) (cutsFor 0) (cT true 10).i (cT true 10).S).getD []).all
    (fun lf => retB (cT true 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk true true (cT true 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10s]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
