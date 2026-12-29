module

public import ProverX64V3Clmul.DropGlue.GPow
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Counts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadBounds
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PartCounts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Passes

/-!
# `segments::run` (x86-64): from its entry to its epilogue

`segRun_all`: `segRun_passes` with the four parts of the serial pass (`parts_of`), for an invariant `I` of the model's state at the loop's head.
`loopBy_keeps`: the loop head's bounds (`LoopBy`) are one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre dispatchCounts_of_entry)

public section

/-- **The tail's drop of the g-power table**, from its placed code and the runtime's contracts at `S0`, 16 bytes below. -/
theorem gpowDropH_of [Host] {rt : Runtime} {S0 S off : Nat} {tbk cell : BitVec 64}
    (hp : ∃ k, Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code k) (hdk : DfKept) (hc : Contracts rt S0 tbk cell off)
    (hS : S0 + 16 ≤ S) : DropGlue.GPow.GPowDropSpecH rt S := by
  obtain ⟨-, -, -, -, -, -, -, -, hfree, -⟩ := contracts_up hc (Nat.le_refl _)
  exact DropGlue.GPow.gpowDropH_spec hp.choose_spec hdk hfree hS

/-- **What the passes take of a call**, from what its serial part takes (`JoinLib`). -/
theorem PassLib.of_join [Host] {c : Ctx} (J : JoinLib c) (hcpy : MemcpySpec (c.S + walkFrame))
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame)) : PassLib c :=
  ⟨parts_of J, J.lib.placed, J.lib.pre, J.lib.layout, J.lib.free, hcpy, hdrop, dispatchCounts_of_entry J.lib.pre⟩

/-- **The loop head's bounds** (`LoopBy`) hold again after each pass that goes on. -/
theorem loopBy_keeps [Host] {c : Ctx} : PassKeeps c LoopBy := fun hw hb hs ↦ hs.pass hw hb

/-- **`segments::run`**, from its entry to its epilogue (4843), or to a stop: the serial part proved, the dispatch and the passes without one as
`Turns`. The calls that run are of the family `G`: the call `c`, and the calls that go on after a setup of the pool in it. `hIz`: the walks take the lists'
bounds. -/
theorem segRun_all [Host] {G : Ctx → Prop} {I : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow → Prop} {c : Ctx} {Stop : MachineState → Prop} {S0 off : Nat} {tbk cell : BitVec 64} (hG : ∀ {c}, G c → JoinLib c)
    (R : Turns G I Stop) (hkeep : ∀ {c}, G c → PassKeeps c I) (hIz : ∀ s, I s → ProverAsm.Model.Segments.SizesBy s)
    (hstop : ∀ st, AllocAbort st → Stop st) (hcG : G c) (hpre : StartPre c)
    (hcpy : ∀ {c}, G c → MemcpySpec (c.S + walkFrame)) (hdrop : ∀ {c}, G c → DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (h0 : I c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', G c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  segRun_passes (fun h ↦ .of_join (hG h) (hcpy h) (hdrop h)) R hkeep hIz hstop hcG hpre hc hS htb hpool h0

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.gpowDropH_of
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_all
