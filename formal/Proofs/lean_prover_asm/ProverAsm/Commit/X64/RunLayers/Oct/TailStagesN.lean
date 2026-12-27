module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailStageKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's last lanes, the schedule's walks without a source

The walks of the schedule's cuts `cT false q`, each leaf checked by `altOk` against `nxt q`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk wT0n := run code (jumpTable code) (cutsFor 0) (cT false 0).i (cT false 0).S
sym_walk wT1n := run code (jumpTable code) (cutsFor 0) (cT false 1).i (cT false 1).S
sym_walk wT2n := run code (jumpTable code) (cutsFor 0) (cT false 2).i (cT false 2).S
sym_walk wT3n := run code (jumpTable code) (cutsFor 0) (cT false 3).i (cT false 3).S
sym_walk wT4n := run code (jumpTable code) (cutsFor 0) (cT false 4).i (cT false 4).S
sym_walk wT5n := run code (jumpTable code) (cutsFor 0) (cT false 5).i (cT false 5).S
sym_walk wT6n := run code (jumpTable code) (cutsFor 0) (cT false 6).i (cT false 6).S
sym_walk wT7n := run code (jumpTable code) (cutsFor 0) (cT false 7).i (cT false 7).S
sym_walk wT8n := run code (jumpTable code) (cutsFor 0) (cT false 8).i (cT false 8).S
sym_walk wT9n := run code (jumpTable code) (cutsFor 0) (cT false 9).i (cT false 9).S
sym_walk wT10n := run code (jumpTable code) (cutsFor 0) (cT false 10).i (cT false 10).S

theorem kT0n : ((run code (jumpTable code) (cutsFor 0) (cT false 0).i (cT false 0).S).getD []).all
    (fun lf => retB (cT false 0) lf.stop && (false || (nxt 0).any fun al =>
      altOk false false (cT false 0) (laneL (stg 0).Y (stg 0).F) (ghS 200) (stg 0).z al lf)) = true := by
  rw [wT0n]
  heavy_decide
theorem kT1n : ((run code (jumpTable code) (cutsFor 0) (cT false 1).i (cT false 1).S).getD []).all
    (fun lf => retB (cT false 1) lf.stop && (false || (nxt 1).any fun al =>
      altOk false false (cT false 1) (laneL (stg 1).Y (stg 1).F) (ghS 200) (stg 1).z al lf)) = true := by
  rw [wT1n]
  heavy_decide
theorem kT2n : ((run code (jumpTable code) (cutsFor 0) (cT false 2).i (cT false 2).S).getD []).all
    (fun lf => retB (cT false 2) lf.stop && (false || (nxt 2).any fun al =>
      altOk false false (cT false 2) (laneL (stg 2).Y (stg 2).F) (ghS 200) (stg 2).z al lf)) = true := by
  rw [wT2n]
  heavy_decide
theorem kT3n : ((run code (jumpTable code) (cutsFor 0) (cT false 3).i (cT false 3).S).getD []).all
    (fun lf => retB (cT false 3) lf.stop && (false || (nxt 3).any fun al =>
      altOk false false (cT false 3) (laneL (stg 3).Y (stg 3).F) (ghS 200) (stg 3).z al lf)) = true := by
  rw [wT3n]
  heavy_decide
theorem kT4n : ((run code (jumpTable code) (cutsFor 0) (cT false 4).i (cT false 4).S).getD []).all
    (fun lf => retB (cT false 4) lf.stop && (false || (nxt 4).any fun al =>
      altOk false false (cT false 4) (laneL (stg 4).Y (stg 4).F) (ghS 200) (stg 4).z al lf)) = true := by
  rw [wT4n]
  heavy_decide
theorem kT5n : ((run code (jumpTable code) (cutsFor 0) (cT false 5).i (cT false 5).S).getD []).all
    (fun lf => retB (cT false 5) lf.stop && (false || (nxt 5).any fun al =>
      altOk false false (cT false 5) (laneL (stg 5).Y (stg 5).F) (ghS 200) (stg 5).z al lf)) = true := by
  rw [wT5n]
  heavy_decide
theorem kT6n : ((run code (jumpTable code) (cutsFor 0) (cT false 6).i (cT false 6).S).getD []).all
    (fun lf => retB (cT false 6) lf.stop && (false || (nxt 6).any fun al =>
      altOk false false (cT false 6) (laneL (stg 6).Y (stg 6).F) (ghS 200) (stg 6).z al lf)) = true := by
  rw [wT6n]
  heavy_decide
theorem kT7n : ((run code (jumpTable code) (cutsFor 0) (cT false 7).i (cT false 7).S).getD []).all
    (fun lf => retB (cT false 7) lf.stop && (false || (nxt 7).any fun al =>
      altOk false false (cT false 7) (laneL (stg 7).Y (stg 7).F) (ghS 200) (stg 7).z al lf)) = true := by
  rw [wT7n]
  heavy_decide
theorem kT8n : ((run code (jumpTable code) (cutsFor 0) (cT false 8).i (cT false 8).S).getD []).all
    (fun lf => retB (cT false 8) lf.stop && (false || (nxt 8).any fun al =>
      altOk false false (cT false 8) (laneL (stg 8).Y (stg 8).F) (ghS 200) (stg 8).z al lf)) = true := by
  rw [wT8n]
  heavy_decide
theorem kT9n : ((run code (jumpTable code) (cutsFor 0) (cT false 9).i (cT false 9).S).getD []).all
    (fun lf => retB (cT false 9) lf.stop && (false || (nxt 9).any fun al =>
      altOk false false (cT false 9) (laneL (stg 9).Y (stg 9).F) (ghS 200) (stg 9).z al lf)) = true := by
  rw [wT9n]
  heavy_decide
theorem kT10n : ((run code (jumpTable code) (cutsFor 0) (cT false 10).i (cT false 10).S).getD []).all
    (fun lf => retB (cT false 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk false false (cT false 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10n]
  heavy_decide
theorem kT10nb : ((run code (jumpTable code) (cutsFor 0) (cT false 10).i (cT false 10).S).getD []).all
    (fun lf => retB (cT false 10) lf.stop && (false || (nxt 10).any fun al =>
      altOk false true (cT false 10) (laneL (stg 10).Y (stg 10).F) (ghS 200) (stg 10).z al lf)) = true := by
  rw [wT10n]
  heavy_decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
