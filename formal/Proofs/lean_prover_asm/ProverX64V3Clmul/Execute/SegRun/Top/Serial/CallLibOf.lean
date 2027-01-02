module

public import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Joins
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkFromMem
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
import ProverAsm.Heavy

/-!
# `segments::run` from the runtime's contracts and the placed code (x86-64)

`CallLib.of_contracts`: what the passes and the dispatches take of a call, with the merge's callees (`mergeLib_placed`) and `walk::<Mem>` (`WalkMemSpecIn`).
`segRun_of_contracts`: `segments::run` from its entry to its epilogue, or to a stop, at one call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.WalkMem (walkFrame WalkMemSpecIn)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

public section

variable [Host] {c : Ctx} {tls cell : BitVec 64} {off S0 Sw Sd : Nat}

/-- **What the passes and the dispatches take of a call**, from the runtime's contracts at the C library's stack `S0` and the workers' `Sw`. `ro`, `reads`: facts of
the real call, whose environment writes the pool's own bytes only (`Ctx.withW`). -/
theorem CallLib.of_contracts (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (J : JoinLib c) (W : WalkMemSpecIn c.K c.rt c.S) (hR : RuntimeContracts c.rt S0 Sw tls cell off) (hm : MergePlaced) (hf : FinishPlaced)
    (hg : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code k) (hdk : BcmpSpecDf S0) (h1 : S0 + 1008 ≤ c.S + walkFrame) (h2 : S0 ≤ Sd) (h3 : Sd ≤ Sw) (h4 : 208 ≤ Sd)
    (h5 : Sd + drainFrame + 232 ≤ c.S + walkFrame) (htls : c.σ0.tls 0 = tls) (hoff : ScratchDtpoff off) (ro : RoOff c) (reads : ∀ m q, c.E.reads m q → ¬ EnvW c q) :
    CallLib c tls cell off Sd where
  code := hp
  join := J
  walk := walkFails_of_mem W
  merge := mergeLib_placed hR h1 hm hdk
  drop := gpowDropH_of hg hR.1 (by omega)
  finish := ⟨.of_contracts hR hf hm.rustAlloc h2 h3 h4 h5, htls, hoff, ro, reads⟩

/-- **`segments::run`**, from its entry to its epilogue (4843), or to a stop: with a pool, or with none and one dispatch that sets it up.
The call `c'` that returns is the same call (`Later c c'`, see `segRun_libs`). -/
theorem segRun_of_contracts {S : Nat} {Stop : MachineState → Prop} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hR : RuntimeContracts c.rt S0 Sw tls cell off)
    (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : SetupStops Stop c.rt tls off) (hS : S0 ≤ c.S) (hpre : Leave.StartPre c)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  segRun_libs L F h1 h2 hpre hR.1 hS hpool hx hx'

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.CallLib.of_contracts
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_of_contracts
