module

public import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
import ProverAsm.Heavy

/-!
# What a call of `segments::run` takes, from the contracts of its callees and the placed code (x86-64)

`CallLib.of_calls`: what the passes and the dispatches take of a call, with the merge's callees (`mergeLib_placed`) and `walk::<Mem>` (`WalkMemSpec`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.WalkMem (walkFrame WalkMemSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

public section

variable [Host] {c : Ctx} {tls : BitVec 64} {off S0 Si Sd : Nat}

/-- **What the passes and the dispatches take of a call**, from the contracts of its callees. `ro`, `reads`: facts of
the real call, whose environment writes the pool's own bytes only (`Ctx.withW`). -/
theorem CallLib.of_calls (J : JoinLib c) (W : WalkMemSpec c.K c.rt c.S) (hR : SegRunCalls c.rt S0 Si Sd tls off) (hm : MergePlaced) (hf : FinishPlaced)
    (hg : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code k) (h1 : S0 + 1008 ≤ c.S + walkFrame) (h2 : S0 + 16 ≤ Sd) (h4 : 208 ≤ Sd)
    (h5 : Sd + drainFrame + 232 ≤ c.S + walkFrame) (htls : c.σ0.tls 0 = tls) (hoff : ScratchDtpoff off) (ro : RoOff c) (reads : ∀ m q, c.E.reads m q → ¬ EnvW c q) :
    CallLib c tls (tls + addrOf workerIdDtpoffLabel) off Sd where
  join := J
  walk := walkFails_of_mem W
  merge := mergeLib_placed hR h1 hm
  drop := gpowDropH_of hg hR.df hR.lib.free (by omega)
  finish := ⟨.of_parts hf hR.df (Nat.le_trans hR.budget (Nat.le_add_right _ 16)) rfl (hR.lib.memcpy.up (Nat.le_add_right _ _)) (hR.lib.malloc.up (Nat.le_add_right _ _))
    (hR.lib.realloc.up (Nat.le_add_right _ _)) (hR.lib.free.up (Nat.le_add_right _ _)) (hR.tls.up (Nat.le_add_right _ _)) hR.tlsPlt hR.rustAlloc hR.drain h2 h4 h5, htls, hoff, ro, reads⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.CallLib.of_calls
