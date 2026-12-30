module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunOnce
import ProverAsm.Heavy

/-!
# `SegRunAtOnce` (x86-64)

`segRun_atOnce`: `segments::run`'s contract at the calls of `execute_once` in `cpu::prove`'s run, by `segRun_in`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {I : WalkState GPow → Prop} {Stp : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S0 S k : Nat} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **`segRun_atOnce` from the runs with this plan and this first state.** -/
theorem segRun_atOnce_at (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hI : I (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness
      program.decoded.mainFrame x.input.word0 x.input.word1)) 
    (hrun : OnceRunsAt (fun plan s ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
      s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) :
    SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 := by
  refine segRun_in_at hp hal hS (fun plan T s r t d R bl hD ↦ ?_) hrun
  obtain ⟨rfl, rfl, hn, σ, H, bl', seg, m, h, hC⟩ := hD
  exact ⟨⟨rfl, rfl⟩, hI, hn, _, hC, fun q hq ↦ entryWr_heap h hq⟩

/-- **`segments::run`'s contract at `execute_once`'s calls.** `hI`: the bounds that each pass keeps hold of the first state; the others as in `segRun_in`. -/
theorem segRun_atOnce (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hI : I (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness
      program.decoded.mainFrame x.input.word0 x.input.word1)) (hrun : OnceRuns I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) :
    SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 :=
  segRun_atOnce_at hp hal hS hI fun R H e a1 a2 a3 a4 a5 hp _ hE ↦ hrun R H e a1 a2 a3 a4 a5 hp hE

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_atOnce_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_atOnce
