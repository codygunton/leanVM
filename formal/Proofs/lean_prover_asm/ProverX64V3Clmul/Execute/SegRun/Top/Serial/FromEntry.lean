module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntryHead
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.SerialJoin

/-!
# `segments::run`'s serial part (x86-64): the first pass, from the call's entry

`entry_ready`: when the model's first pass dispatches, the code goes from the entry (0) to `Ready` (1873) for it, or the process ends at a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SizesBy Prediction Arg Walk prep execDriver)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)

public section

/-- **The first pass**, from the entry of `segments::run`. -/
theorem entry_ready [Host] {c : Ctx} {t v : WalkState GPow} {p : Prediction Arg} {n S0 off : Nat} {tbk cell : BitVec 64} (P : Parts c) (hz : SizesBy c.x0)
    (hpl : Placed code c.k) (hpre : StartPre c) (hL : Layout c) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S) (htb : tbk = c.σ0.tls 0)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hw : Walk (execDriver c.plan).toInterp .first c.x0 (.ok (true, t)))
    (hp : prep (execDriver c.plan) c.threads t (.ready p n v)) : Reach (ReadyFor c c.x0 t v p n) ⟨c.m0, Host.addrOf c.k⟩ :=
  Eventually.bind (segRun_head hpl hpre hL hc hS htb hpool) fun _ ⟨σ, h, _⟩ ↦
    serial_ready P hz hw hp ⟨[], c.bl0, σ, c.tb0, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.entry_ready
