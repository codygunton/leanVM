import ProverX64V3Clmul.Execute.WalkRows
import ProverX64V3Clmul.Execute.Pop
import ProverAsm.Heavy

/-!
# C6.12 and C6.13: the hints' handlers and the witness pop

`HintDispatchAndStreams` (tags 0 to 7, and `Stream::pop`) and `NumericHints` (tags 8 to 14): each handler makes the model's step in both walks.

The pop before the destination's writes, inside the handlers, is `WitnessPopCuts` (`WitnessPopTarget.lean`). **Open**: that a late serial conflict is reported with the cursor moved (`C6.12:ConflictAfterPop`).

`Runtime.Witness.Joint.walkRows_joint` shows the premises on one host together, with a claim's table in a state at the entry of `segments::run`; `Joint.Launch.serial_hint_met` has a
state at the serial handler of a witness hint, which the walk reaches, and `Joint.Launch.pop_met` has calls of `Stream::pop` that succeed and that fail. `Joint.Launch.seg_hint_met` has a
state at the same hint's handler of `walk::<Segment>`, which the machine reaches from the walk's call. The state at that call is built; no run from the claim's entry to it is shown.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top

/-- C6.12 (`execute.rs::walk`, `Stream::pop`, `runHint`, `runHintS`). The hints on memory and streams (tags 0 to 7) in both walks; `Stream::pop` itself, its success and its
failure, which writes nothing of the stream. The pop's order inside the handlers is a row of its own (`WitnessPopCuts`).
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def HintDispatchAndStreams [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  BothWalks K rt S T ∧ HintHandlers K rt S T [0, 1, 2, 3, 4, 5, 6, 7] ∧
  (∀ k, Placed StreamPop.code k → Spec (Kraken.label! StreamPop.entryLabel) ProverX64V3Clmul.Execute.Pop.PopPre ProverX64V3Clmul.Execute.Pop.PopPost) ∧
  (WalkLib rt S → ∀ σ (stream : Stream) e len rd f, stream.pop len = .error f →
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! SegWalk.popLabel) (SegWalk.PopFailPre rt S σ stream e len rd)
      (fun m m' ↦ SegWalk.PopFailHolePost rt S σ f m m' ∧ WordAt m'.dmem (reg m .rsi + 32#64) 8 stream.next))

/-- A pop that fails keeps the cursor: it writes nothing of the stream. -/
theorem pop_fail_keeps [Host] {rt : Runtime} {S : Nat} (h : WalkLib rt S) σ (stream : Stream) e len rd f (hpop : stream.pop len = .error f) :
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! SegWalk.popLabel) (SegWalk.PopFailPre rt S σ stream e len rd)
      (fun m m' ↦ SegWalk.PopFailHolePost rt S σ f m m' ∧ WordAt m'.dmem (reg m .rsi + 32#64) 8 stream.next) := by
  intro m hm
  refine (h.callees.popFail σ stream e len rd f hpop m hm).mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩
  obtain ⟨-, -, -, -, hst, -, hrd, -, -, -, -, hoff⟩ := hm
  obtain ⟨⟨-, σ', eb, hrt, -⟩, -⟩ := h3
  have hw : WordAt m.dmem (reg m .rsi + 32#64) 8 stream.next := hst.next
  refine hw.of_agree fun i hi ↦ ?_
  have hq := hrd (32 + i) (by show 32 + i < 40; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hq
  obtain ⟨o1, o2, o3, o4⟩ := hoff _ hq
  refine hrt.2.2.2.1 _ ?_
  rintro (hx | hx | hx | hx)
  · exact o2 hx
  · exact o3 (ProverAsm.Runtime.LibcWitness.scratch_scratchRet hx)
  · exact o4 hx
  · rw [Option.isSome_iff_ne_none] at o1; exact o1 (Option.isNone_iff_eq_none.1 hx)

theorem HintDispatchAndStreams_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : HintDispatchAndStreams K rt S T :=
  ⟨bothWalks .., hintHandlers .., fun _ h ↦ ProverX64V3Clmul.Execute.Pop.pop_spec h, pop_fail_keeps⟩

/-- C6.13 (`runHint` and `runHintS`). The numeric hints (tags 8 to 14) in both walks. A hint of a plan is well formed (`hintWF`: shift and mask widths, the windows' extent, the limbs'
count) and is no print hint, so the raw PRINT arm is never entered.
**Not said: first arrival.** A run may come to the named address before, in another state, and may fail an allocation after that. -/
def NumericHints [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  BothWalks K rt S T ∧ HintHandlers K rt S T [8, 9, 10, 11, 12, 13, 14] ∧
  ∀ (plan : Plan) (pc i : Nat) (h : RHint) (sid : Nat), PlanWF plan → (plan.hintsAt pc)[i]? = some (h, sid) → hintWF h ∧ h.isPrint = false

/-- A hint of a well-formed plan is well formed and prints nothing. -/
theorem plan_hint (plan : Plan) (pc i : Nat) (h : RHint) (sid : Nat) (W : PlanWF plan) (hi : (plan.hintsAt pc)[i]? = some (h, sid)) : hintWF h ∧ h.isPrint = false := by
  unfold Plan.hintsAt at hi
  cases hl : plan.lists pc with
  | none => simp [hl] at hi
  | some l =>
    simp only [hl] at hi
    have hm := List.mem_of_getElem? hi
    exact ⟨W.hints pc l hl _ hm, W.noPrint pc l hl _ hm⟩

theorem NumericHints_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : NumericHints K rt S T := ⟨bothWalks .., hintHandlers .., plan_hint⟩


#guard_axioms HintDispatchAndStreams_holds
#guard_axioms NumericHints_holds

end Deployment.C6.Target
