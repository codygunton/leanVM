module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the schedule's walks

The walks of the schedule's cuts `cT q`, each leaf checked by `altOk` against `nxt q`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT0 := run code jt (cutsFor 0) (cT 0).i (cT 0).S
sym_walk wT1 := run code jt (cutsFor 0) (cT 1).i (cT 1).S
sym_walk wT2 := run code jt (cutsFor 0) (cT 2).i (cT 2).S
sym_walk wT3 := run code jt (cutsFor 0) (cT 3).i (cT 3).S
sym_walk wT4 := run code jt (cutsFor 0) (cT 4).i (cT 4).S
sym_walk wT5 := run code jt (cutsFor 0) (cT 5).i (cT 5).S
sym_walk wT6 := run code jt (cutsFor 0) (cT 6).i (cT 6).S
sym_walk wT7 := run code jt (cutsFor 0) (cT 7).i (cT 7).S
sym_walk wT8 := run code jt (cutsFor 0) (cT 8).i (cT 8).S
sym_walk wT9 := run code jt (cutsFor 0) (cT 9).i (cT 9).S
sym_walk wT10 := run code jt (cutsFor 0) (cT 10).i (cT 10).S

theorem kT0 : ((run code jt (cutsFor 0) (cT 0).i (cT 0).S).getD []).all
    (fun lf => retB (cT 0) lf.stop && (false || (nxt 0).any fun al =>
      altOk true false (cT 0) (laneL (stg 0).Y (stg 0).F) (ghS 200) (stg 0).z al lf)) = true := by
  rw [wT0]
  heavy_decide
theorem kT1 : ((run code jt (cutsFor 0) (cT 1).i (cT 1).S).getD []).all
    (fun lf => retB (cT 1) lf.stop && (false || (nxt 1).any fun al =>
      altOk true false (cT 1) (laneL (stg 1).Y (stg 1).F) (ghS 200) (stg 1).z al lf)) = true := by
  rw [wT1]
  heavy_decide
theorem kT2 : ((run code jt (cutsFor 0) (cT 2).i (cT 2).S).getD []).all
    (fun lf => retB (cT 2) lf.stop && (false || (nxt 2).any fun al =>
      altOk true false (cT 2) (laneL (stg 2).Y (stg 2).F) (ghS 200) (stg 2).z al lf)) = true := by
  rw [wT2]
  heavy_decide
theorem kT3 : ((run code jt (cutsFor 0) (cT 3).i (cT 3).S).getD []).all
    (fun lf => retB (cT 3) lf.stop && (false || (nxt 3).any fun al =>
      altOk true false (cT 3) (laneL (stg 3).Y (stg 3).F) (ghS 200) (stg 3).z al lf)) = true := by
  rw [wT3]
  heavy_decide
theorem kT4 : ((run code jt (cutsFor 0) (cT 4).i (cT 4).S).getD []).all
    (fun lf => retB (cT 4) lf.stop && (false || (nxt 4).any fun al =>
      altOk true false (cT 4) (laneL (stg 4).Y (stg 4).F) (ghS 200) (stg 4).z al lf)) = true := by
  rw [wT4]
  heavy_decide
theorem kT5 : ((run code jt (cutsFor 0) (cT 5).i (cT 5).S).getD []).all
    (fun lf => retB (cT 5) lf.stop && (false || (nxt 5).any fun al =>
      altOk true false (cT 5) (laneL (stg 5).Y (stg 5).F) (ghS 200) (stg 5).z al lf)) = true := by
  rw [wT5]
  heavy_decide
theorem kT6 : ((run code jt (cutsFor 0) (cT 6).i (cT 6).S).getD []).all
    (fun lf => retB (cT 6) lf.stop && (false || (nxt 6).any fun al =>
      altOk true false (cT 6) (laneL (stg 6).Y (stg 6).F) (ghS 200) (stg 6).z al lf)) = true := by
  rw [wT6]
  heavy_decide
theorem kT7 : ((run code jt (cutsFor 0) (cT 7).i (cT 7).S).getD []).all
    (fun lf => retB (cT 7) lf.stop && (false || (nxt 7).any fun al =>
      altOk true false (cT 7) (laneL (stg 7).Y (stg 7).F) (ghS 200) (stg 7).z al lf)) = true := by
  rw [wT7]
  heavy_decide
theorem kT8 : ((run code jt (cutsFor 0) (cT 8).i (cT 8).S).getD []).all
    (fun lf => retB (cT 8) lf.stop && (false || (nxt 8).any fun al =>
      altOk true false (cT 8) (laneL (stg 8).Y (stg 8).F) (ghS 200) (stg 8).z al lf)) = true := by
  rw [wT8]
  heavy_decide
theorem kT9 : ((run code jt (cutsFor 0) (cT 9).i (cT 9).S).getD []).all
    (fun lf => retB (cT 9) lf.stop && (false || (nxt 9).any fun al =>
      altOk true false (cT 9) (laneL (stg 9).Y (stg 9).F) (ghS 200) (stg 9).z al lf)) = true := by
  rw [wT9]
  heavy_decide
theorem kT10 : ((run code jt (cutsFor 0) (cT 10).i (cT 10).S).getD []).all
    (fun lf => retB (cT 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk true false (cT 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10]
  heavy_decide
theorem kT10b : ((run code jt (cutsFor 0) (cT 10).i (cT 10).S).getD []).all
    (fun lf => retB (cT 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk true true (cT 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
