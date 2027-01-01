import ProverX64V3Clmul.Execute.ExecOnce.SegJoinAtRun
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Fit
import ProverAsm.Heavy

/-!
# C6.17: the prediction, from the entry of `segments::run` to the dispatch

`PredictionAndSeeds`: every run from the entry comes to the loop's head; from each head it makes the pass's calls of `walk::<Mem>`, and the pass is over or comes to the dispatch (directive 1873).

`Runtime.Witness.Joint.c617_state` shows a state at the entry, and one at the loop's head, with all premises. The execution to them starts at a built state.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy ShortBy CallLib Face44 Face1873 AtWalk PassOver)

/-- C6.17 (`segments.rs::predict`, `unseen_is_empty`, `segments::run`). From the entry to the loop's head; and from each head of the loop, the pass's calls of `walk::<Mem>` in order,
each with its precondition: to `First`, then four more, one for each iteration that is watched. In the place of each call after the first the pass may be over (`PassOver`): at the epilogue if the model's
run ends, or at the loop's next head with the model's state (no outer retry), and the model's pass has then no dispatch; or a stop: a failed allocation, or where the
pass fails in the model any stop of its message. After the calls: the dispatch (1873), with the prediction in the frame (`Ready`).
The third part: a dispatch of the model has its checks done and its arguments and starts in range.
`c` is the call from its entry or from the end of a setup of the pool in it; only the first part asks for the entry.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def PredictionAndSeeds [Host] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (cell : BitVec 64) (off S0 Sd : Nat) : Prop :=
  CallLib c (c.σ0.tls 0) cell off Sd →
  (Leave.StartPre c → Contracts c.rt S0 (c.σ0.tls 0) cell off → S0 ≤ c.S → PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem →
    Eventually (step1 Host.exe) (Face44 c c.x0) ⟨c.m0, Host.addrOf c.k⟩) ∧
  (∀ (s : WalkState GPow) (st : MachineState), LoopBy s → ShortBy s → Face44 c s st →
    Eventually (step1 Host.exe) (fun v ↦ AtWalk c 56 s .first v ∧ Eventually (step1 Host.exe) (fun q ↦ PassOver c s q ∨
      ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧
        AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧ Serial.A2.LaterWalks c y.2.1.pc mk (PassOver c s) (Face1873 c s) 4 1 y q) v) st) ∧
  ∀ (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat), Pass c s t p n v →
    (execDriver c.plan).unseenIsEmpty v p (Pass.bs n c.threads) = true ∧ ArgsFit p (Pass.bs n c.threads) ∧ StartsFit p (Pass.bs n c.threads)

theorem PredictionAndSeeds_holds [Host] c cell off S0 Sd : PredictionAndSeeds c cell off S0 Sd := fun L ↦
  ⟨fun hpre hc hS hpool ↦ (SegRun.Top.segRun_head L.join.lib.placed hpre L.join.lib.layout hc hS rfl hpool).mono fun _ ⟨_, h, _⟩ ↦ ⟨_, _, _, _, h⟩,
    fun _ _ hb hs h ↦ Serial.pass_walks L.join L.walk hb.sizes hs.short h, fun _ _ _ _ _ hp ↦ ⟨by obtain ⟨_, _, _, _, _, _, _, h⟩ := prep_ready hp.prep; exact h.2, hp.fit⟩⟩


#guard_axioms PredictionAndSeeds_holds

end Deployment.C6.Target
