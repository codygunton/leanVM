import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverAsm.Heavy

/-!
# C6.19: the merge, from the workers' join to `finish`

`MergeWorkers`: in `segments::run`, from the join (directive 2131), every run comes to `finish` (3625) with the model's merge, or to the tail of a dispatch that the model rejects, or to a stop.

**No example of a state at the join is shown.** `Runtime.Witness.Joint.c619_host_joint` shows the premises on the host together.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Hints (GPowHdr)

/-- C6.19 (`segments.rs::merge`). From the join (2131) with the workers' slots to `finish` (3625), with the model's ordered merge of all segments (`AtFin`), or to the tail of a dispatch that the model
rejects (4355, `Fail`): the speculative state is still there and no execution is published. The stop: a failed allocation; a capacity overflow only where the model's dispatch fails and its message can be long.
`c` is the call from its entry, or from the end of a setup of the pool in it, so `SegRunPre` is no premise. `ObPin`: a fact of the outputs' array that the caller wants kept.
The premises on the host are shown to hold together (`c619_host_joint`), but no state at the join is: no cheap one is known. The recorded runs of the keccak and the recursion program come to this place.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def MergeWorkers [Host] [ObPin] (c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop :=
  MergeLib c.rt (c.S + WalkMem.walkFrame) → Placed SegmentsRun.code c.k → EntryFacts c → LinksBy s →
  (∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob) → SiteIn c σ tb (bl ++ own) st.data.dmem → ExecOnce.LinksStatic st.data.dmem c.ma →
  Merge.AtRan c s t yp p n es bl own σ tb st →
  Eventually (step1 Host.exe) (fun out ↦ Merge.FailOrStop c s t yp p n es out ∨
    ∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es bl' own' σ' tb' out ∧ SiteIn c σ' tb' (bl' ++ own') out.data.dmem) st

theorem MergeWorkers_holds [Host] [I : ObPin] c s t yp p n es bl own σ tb st : MergeWorkers c s t yp p n es bl own σ tb st := fun L hp E hlk hpin hsi hls h ↦
  (Merge.ran_atFin (L.callees hp E) (L.writes hp E) h hlk hpin hsi fun _ ↦ hls).mono fun _ h ↦ h.imp_right fun ⟨a, b, c, d, h1, h2, h3, _⟩ ↦ ⟨a, b, c, d, h1, h2, h3⟩


#guard_axioms MergeWorkers_holds

end Deployment.C6.Target
