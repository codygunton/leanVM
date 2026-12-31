module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceAll
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunTight
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunOnce
import ProverAsm.Heavy

/-!
# `SegRunAtOnce` (x86-64)

`segRun_atOnce`: `segments::run`'s contract at the calls of `execute_once` in `cpu::prove`'s run, by `segRun_in`. `segRun_atTight`: for the calls where few of the shared reads are enough,
from the runs with a kit for those (`FewKit`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce

/-- **The kit's plans are of programs whose functions and lines have few bytes, and no `2 ^ 59` consecutive bytes are all among its reads.** So no text that the run prints overflows a capacity. -/
@[expose] public def FewKit [WalkMem.SitesLaw] (K : WalkMem.MemWalkKit) : Prop := WalkMem.BareKit K ∧ SegWalk.NoLong K.reads

public section

variable [Host] {I : WalkState GPow → Prop} {Stp : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S0 S k : Nat} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}
  {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop}

/-- **`segRun_atOnce` from the runs with this plan and this first state.** -/
theorem segRun_atOnce_at [CallShape] (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hI : I (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness
      program.decoded.mainFrame x.input.word0 x.input.word1))
    (hrun : OnceRunsAt (fun plan s ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
      s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) :
    SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 := by
  refine segRun_in_at hp hal hS (fun plan T s r t d R bl hD ↦ ?_) hrun
  obtain ⟨rfl, rfl, hn, σ, H, bl', seg, m, h, hC⟩ := hD
  exact ⟨⟨rfl, rfl⟩, hI, hn, _, hC, fun q hq ↦ entryWr_heap h hq⟩

/-- **`segments::run`'s contract at `execute_once`'s calls.** `hI`: the bounds that each pass keeps hold of the first state; the others as in `segRun_in`. -/
theorem segRun_atOnce [CallShape] (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hI : I (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness
      program.decoded.mainFrame x.input.word0 x.input.word1)) (hrun : OnceRuns I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) :
    SegRunAtOnce Stp rt tb off S0 S x program σ0 H0 m0 :=
  segRun_atOnce_at hp hal hS hI fun R H e a1 a2 a3 a4 a5 hp _ hE ↦ hrun R H e a1 a2 a3 a4 a5 hp hE

/-- **`segRun_atOnce` for the calls with few shared reads** (`SegRunAtTight`), from the runs whose kit has no long read and only programs without names (`FewKit`). -/
theorem segRun_atTight [CallShape] (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hS : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hI : I (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness
      program.decoded.mainFrame x.input.word0 x.input.word1))
    (hrun : OnceRunsFor FewKit (fun plan s ↦ plan = (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 ∧
      s = seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) I Stp rt S (tb + addrOf workerIdDtpoffLabel) off σ0 m0 KE) :
    SegRunAtTight Stp rt tb off S0 S x program σ0 H0 m0 := by
  refine segRun_in_for hp hal hS (fun plan T s r t d R bl hD ↦ ?_) (fun R r H plan prog T s bl t m hD hpre ↦ ?_) hrun
  · obtain ⟨⟨rfl, rfl, hn, σ, H, bl', seg, m, h, hC⟩, -⟩ := hD
    exact ⟨⟨rfl, rfl⟩, hI, hn, _, hC, fun q hq ↦ entryWr_heap h hq⟩
  · obtain ⟨-, R', hT⟩ := hD
    -- a kit at fixed reads does not read the program
    have hT : TightFor R R' plan prog s.2.1.streams m := ⟨hT.few, hT.sub, hT.shared, hT.objs⟩
    exact ⟨tightKit R', ⟨tightKit_bare R', hT.few⟩, hT.sub, fun W hW ↦ (hpre W hW).tight hT, fun _ h ↦ h.wide hT.sub⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_atOnce_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_atOnce
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_atTight
