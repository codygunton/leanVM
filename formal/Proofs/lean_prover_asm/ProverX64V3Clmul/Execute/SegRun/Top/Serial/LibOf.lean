module

public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Execute.SegRun.Top.Origin
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Start

/-!
# `segments::run`'s serial part (x86-64): its library from the entry's facts

`lib_of_entry`: `Lib` from the precondition at the entry, the runtime's contracts, the image's alignments and `walk::<Mem>`'s contract.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (StartPre)

public section

/-- **What the serial part takes, at the entry.** `htopo` is a fact of the link (`PoolHome.nw`), `hal` one of the image (E39), `hwalk` is clause 1 of
`completedEvents`, at the stops and the states that `WalkIn` permits. -/
theorem lib_of_entry [Host] {c : Ctx} {S0 off : Nat} {tbk cell : BitVec 64} (hp : Placed code c.k) (hpre : StartPre c)
    (hks : ∀ q, c.KSreads q → c.K.reads q) (hpl : NoWrap c.pl 48) (htopo : NoWrap (addrOf topologyLabel) 20)
    (hal : ∀ q ∈ ExecOnce.runRoData, (addrOf q.1).toNat % 16 = 0) (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (hwalk : ∀ x stop, WalkMem.WalkIn stop x → (∃ r, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok r) →
      WalkFrom c x stop ProverX64V3Clmul.Runtime.AllocAbort) : Lib c := by
  obtain ⟨-, -, -, -, hma, -, -, -, hfr, -⟩ := contracts_up hc (Nat.le_trans hS (Nat.le_add_right c.S WalkMem.walkFrame))
  have hK : Merge.KitImage c := .of_reads fun q hq ↦ .inr (.inl (hks q hq))
  exact {
    placed := hp
    pre := hpre.entry
    layout := .of_pre hpre.toSegRunPre (fun q hq ↦ (hpre.planOff q hq).2) hpl htopo hK ⟨hal _ (.head _), hal _ (.tail _ (.head _))⟩
    kit := hK
    align := hal
    walk := hwalk
    malloc := hma
    free := hfr }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.lib_of_entry
