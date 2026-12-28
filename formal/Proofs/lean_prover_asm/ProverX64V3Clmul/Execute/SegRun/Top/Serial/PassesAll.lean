module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartCounts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Passes

/-!
# `segments::run` (x86-64): from its entry to its return

`segRun_all`: `segRun_passes` with the four parts of the serial pass (`parts_of`) and the loop head's bounds (`LoopBy`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (DispatchCounts)

public section

/-- **`segments::run`**, from its entry to its return with `SegRunPost`, or to a stop: the serial part proved, the dispatch and the passes without one as
`Turns`. -/
theorem segRun_all [Host] {c : Ctx} {Stop : MachineState → Prop} {S0 off : Nat} {tbk cell : BitVec 64} (J : JoinLib c) (R : Turns c LoopBy Stop)
    (hstop : ∀ st, AllocAbort st → Stop st) (hcpy : MemcpySpec (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) (htb : tbk = c.σ0.tls 0)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : LoopBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ Returned c st' ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  segRun_passes (parts_of J) R (fun hw hb hs ↦ hs.pass hw hb) hstop J.lib.placed J.lib.pre J.lib.layout J.lib.free hcpy hdrop hdc hc hS htb hpool h0

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_all
