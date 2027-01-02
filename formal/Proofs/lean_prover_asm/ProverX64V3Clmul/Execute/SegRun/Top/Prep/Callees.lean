module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
public import ProverX64V3Clmul.Execute.SegRun.Worker.CalleesIn
public import ProverX64V3Clmul.Execute.SegRun.Own.Claim
public import ProverX64V3Clmul.Execute.SegWalk.Worker
import ProverAsm.Heavy

/-!
# The callees of a claim's worker (x86-64)

`claim_callees`: `ClaimCallees` from the callees' own proofs. The run of the claim is `launchJob`'s: its `ClaimTable` comes from the launch (`seg_claims`), so
only the code's placement and the stack are premises.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegWalk (CalleeCode)
open ProverX64V3Clmul.Hints (DlogPlaced GPowHdr)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)

/-- **The placed code of a claim's callees.** -/
structure WorkerPlaced [Host] : Prop where
  walk : ∃ k, Placed SegmentsSegment.code k
  rowSet : ∃ k, Placed TraceRowSetRowSet.code k
  callees : CalleeCode
  dlog : DlogPlaced
  args : ∃ k, Placed PredictionArgs.code k
  argsRehash : ∃ k, Placed ExecuteCellClosure0.code k
  own : ∃ k, Placed PredictionOwn.code k
  outDrop : ∃ k, Placed ExecuteRunVec2.code k
  segDrop : ∃ k, Placed SegmentsSegmentSegment.code k

/-- **The callees of a job's claims for each stop set `Stp`** with the failed allocations. -/
theorem job_callees [Host] {Stp : MachineState → Prop} (hP : ∀ st, AllocAbort st → Stp st) {rt : Runtime} (W : WorkerPlaced) {j : Worker.SegJob GPow} {reads : BitVec 64 → Prop}
    {entries : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} (hK : j.K = SegWalk.Kit.workerKit reads entries) (hS : rt.budget + 6128 ≤ j.S) (d : DataMem) : JobCalleesAt Stp rt j d := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, C, P, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩⟩ := W
  obtain ⟨_, ha⟩ := C.alloc
  intro tb1 cl m h _
  rw [hK]
  have hA := Worker.args_callee (h.okAt (rt := rt) (tb := tb1) hP) h3 h4 ha (show rt.budget + 408 ≤ j.S by omega)
  have hF : ownFrame ≤ 408 := by decide
  have hO := Own.own_claim_at (A := ProverAsm.Model.Segments.Arg) (tb := tb1) h h5 (show rt.budget + ownFrame ≤ j.S by omega) hP
  exact {
    argsS := hA.1
    args := hA.2
    ownS := hO.1
    own := hO.2
    walk := SegWalk.walk_claim_at h h1 h2 C P hS hP
    drop := Worker.outDrop_e (h.okAt hP) h6 h2 h7 (show rt.budget + 80 ≤ j.S by omega) _ _
    gBlocks := SegWalk.Kit.workerKit_gBlocks _ _ }

/-- The same code, with another cause of a refused request. -/
theorem WorkerPlaced.because [Host] (W : WorkerPlaced) (short : Prop) : @WorkerPlaced (Host.because short) := by
  have a : @SegWalk.CalleeCode (Host.because short) := by
    have c := W.callees
    have f := c.format
    have k := c.keccak
    have f' : @ProverAsm.Runtime.X64.Fmt.FmtPlaced (Host.because short) := by because_of f at short
    have k' : @SegWalk.Keccak.LeafCode (Host.because short) := by because_of k at short
    because_of c at short
  have d : @ProverX64V3Clmul.Hints.DlogPlaced (Host.because short) := by
    have d := W.dlog
    have e := d.toClosurePlaced
    have e' : @ProverX64V3Clmul.Hints.ClosurePlaced (Host.because short) := by because_of e at short
    because_of d at short
  because_of W at short

/-- **`claim_callees` for each stop set `Stp`** with the failed allocations, and each cause of a refused request. -/
theorem callees_because [Host] {c : Ctx} {S : Nat} (W : WorkerPlaced) (hS : c.rt.budget + 6128 ≤ S)
    {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
    {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
    (_ : LIn c s t yp p n es' bl own σ tb ob pg r st) (_ : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (_ : RoomIn yp p) (short : Prop)
    {Stp : MachineState → Prop} (hP : ∀ st, @AllocAbort (Host.because short) st → Stp st) :
    @JobCalleesAt (Host.because short) Stp c.rt (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem := by
  have h := @job_callees (Host.because short) Stp
  exact h hP (W.because short) (j := launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) rfl hS _

/-- **The callees' contracts under each claim's run.** `6128`: `walk::<Segment>`'s frame (`2800`), `heap_base::<Segment>`'s and `GPow::find`'s (`160`), and
`bounded_dlog`'s stack (`3168`). -/
theorem claim_callees [Host] {c : Ctx} {S : Nat} (W : WorkerPlaced) (hS : c.rt.budget + 6128 ≤ S) : ClaimCallees c S := fun L hH hR short ↦
  callees_because W hS L hH hR short (fun _ h ↦ h.1)

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.callees_because
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.claim_callees
