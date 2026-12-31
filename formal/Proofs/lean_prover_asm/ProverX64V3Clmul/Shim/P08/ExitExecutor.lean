import ProverX64V3Clmul.Shim.P08.ExitHost
import ProverX64V3Clmul.Execute.ExecOnce.PublicationExactPlain
import ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceCodeOf
import ProverAsm.Heavy

/-!
# `execute_with` runs no code at given addresses (x86-64)

**`executor_first`**: the contract of `execute_with` with the serial run's page count, and with this fact: its run steps from no address of `A` before its end. The ends are a return, a failed allocation, and a stop inside one of the two setups (`ColdStop`).
The premises beside the contract's own are `Clear callBodies A`, on our placed code, and `LibraryOff A`, on the library, `drain` and the two setups.

`runTo_of_mask`: a run of the masked host that takes real steps is one of the first host. So a stop inside a setup at the masked host is one at the first.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Contract.Prove (RunTrace SerialRun)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (EachPages ExecLoaded callBodies onceCode OnceCode serialExec segRunFrame frameSize)
open ProverX64V3Clmul.DispKit (RunsBy RunTo SetupStop SetupStopOf ColdStop SetupsEnd noStops stopLabels eventually_tied)

section
variable [H : Host] {A : List Int64}

/-- **A run of the masked host is one of the first host.** -/
theorem runTo_of_mask {M : Nat → Prop} [DecidablePred M] {R : MachineState → Prop} {a b : MachineState} (h : RunsBy (@Host.exe (H.mask M)) R a b) : RunTo Host.exe a b := by
  induction h with
  | refl => exact .refl _
  | step _ hq h3 _ ih =>
    obtain ⟨Q, hq⟩ := hq
    rcases step_mask hq with ⟨-, -, hs⟩ | hs
    · obtain rfl := h3 (· = _) (hs _ rfl)
      exact ih
    · exact .step (fun Q' hq' ↦ h3 Q' (stepOff.mask ⟨hs.1, hq'⟩)) ih

/-- **A stop inside a setup at the masked host** is one at the first host. -/
theorem setupStop_of_exitHost {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 st : MachineState} (h : @SetupStopOf (exitHost A) (@AtStop (@instLabelsOfHost (exitHost A))) (@AtStop (@instLabelsOfHost (exitHost A))) rt tb off s0 st) : SetupStop st := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost H := mask_inst
  rcases h with ⟨_, -, -, _, h, m, -, -, hr⟩ | ⟨_, -, -, _, _, h, m, -, -, hr⟩
  · rw [e] at h hr
    exact ⟨h, _, by simp, m, runTo_of_mask hr⟩
  · rw [e] at h hr
    exact ⟨h, _, by simp, m, runTo_of_mask hr⟩

/-- The executor's image is loaded there. -/
theorem loaded_exitHost (hA : Clear callBodies A) {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) : @ExecLoaded (exitHost A) Z σ0 m0 tb off := by
  have op : ∀ (i : Nat) {F : List Directive} {k : Nat}, Execute.extraCode[i]? = some F → Placed F k → @Placed (exitHost A) F k := fun _ _ _ hi ↦
    hA.placed (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? hi)))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5⟩ := h
  refine @ExecLoaded.mk (exitHost A) Z σ0 m0 tb off ?_ ?_ ?_ ?_ ?_ h6 ?_ ?_ (@Execute.ExecOnce.WorkerPlaced.mk (exitHost A) (c1.imp fun _ ↦ op 0 rfl) (c2.imp fun _ ↦ op 1 rfl) (c3.imp fun _ ↦ op 2 rfl) (c4.imp fun _ ↦ op 3 rfl)
    (c5.imp fun _ ↦ op 4 rfl))
  all_goals rwa [mask_inst]

variable {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {rt : Runtime} {S0 T Sw Sc S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {tb : BitVec 64} {off : Nat}
  {σ : RtState} {H0 : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}

/-- **`execute_with` ends as its contract says, and it steps from no address of `A` before.** -/
theorem executor_first (hA : Clear callBodies A) (hP : ∀ F ∈ callBodies, ∃ k, Placed F k) (L : LibraryOff A rt rt.budget Sw tb off)
    (hpg : EachPages N x program y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hs : PublishStart rt tb off S0 x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m tb off)
    (hst : Shim.StartProgram x program) (hv : ValidInput x) (hdk : DfKept)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + Execute.SegRun.workerFrame ≤ Sw) (h3 : Sc + Execute.SegRun.workerFrame + drainFrame + 232 ≤ S + Execute.WalkMem.walkFrame) (h4 : S + segRunFrame + frameSize + 672 ≤ T)
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) :
    ExecuteWithSharedBy (fun st next ↦ st.pc ∉ A ∧ step1 Host.exe st next) ColdStop (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) C (ProverAsm.Contract.Prove.pagedReprOf Block N) rt T x (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost H := mask_inst
  have op : ∀ (i : Nat) {F : List Directive}, callBodies[i]? = some F → ∃ k, @Placed (exitHost A) F k := fun _ _ hi ↦
    (hP _ (List.mem_of_getElem? hi)).imp fun _ ↦ hA.placed (List.mem_of_getElem? hi)
  obtain ⟨c1, c2, c3⟩ := @Execute.ExecOnce.execCode_of_inventory (exitHost A) ((onceCode ++ Execute.SegRun.Top.segRunCode ++ Execute.extraCode).map fun F ↦ (("" : Kraken.Label), F))
    (by rw [List.map_map]; exact fun F hF ↦ List.mem_map.2 ⟨F, hF, rfl⟩) fun f hf ↦ by
      obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hf
      exact (hP F (List.mem_append_right _ hF)).imp fun _ ↦ hA.placed (List.mem_append_right _ hF)
  obtain ⟨_, p0⟩ := op 0 rfl
  obtain ⟨_, p1⟩ := op 1 rfl
  obtain ⟨_, p2⟩ := op 2 rfl
  obtain ⟨_, p3⟩ := op 3 rfl
  intro σ' H' program' bl' m' hm'
  have h := Execute.ExecOnce.executor_any_pages (H := exitHost A) (Et := @AtStop (@instLabelsOfHost (exitHost A))) (Ep := @AtStop (@instLabelsOfHost (exitHost A))) hpg hf p0 p1 p2 p3 (op 4 rfl) (op 5 rfl) c1 c2 c3
    (S0 := S0) (σ := σ) (H0 := H0) (bl := bl) (m := m) (tb := tb) (off := off) (rt := rt) (x := x) (program := program) (by rw [e]; exact hs) (loaded_exitHost hA hld) hst hv (by rw [e]; exact L.contracts) hdk.mask L.profile
    h1 h2 h3 h4 ⟨m', @Kraken.label! (@instLabelsOfHost (exitHost A)) ProverAsm.Contract.Prove.executeWithLabel⟩ (fun _ ↦ @SetupsEnd.wide (exitHost A) rt tb off) hser hC σ' H' program' bl' m' (by rw [e]; exact hm')
  have h' := run_of_exitHost (Eventually.monoR (eventually_tied h) fun _ ↦ Or.imp_right fun h ↦ h.imp_right (setupStop_of_exitHost (A := A)))
  rw [e] at h'
  exact Eventually.monoR h' fun _ ↦ Or.imp_right fun h ↦ h.imp_left fun h ↦ h.1

end

/-! ## The exits -/

private theorem call_apart : (callBodies.all fun F ↦ noStops F && apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code) = true := by heavy_decide

/-- **The executor's functions are clear of the exits.** -/
theorem call_clear [Host] {kp ke : Nat} {r : Int64} (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : Clear callBodies [r]) : Clear callBodies (exitAddrs kp ke r) :=
  .of_exits hs hp he hr call_apart

end Frozen.P08

#guard_axioms Frozen.P08.executor_first
#guard_axioms Frozen.P08.call_clear
