import ProverX64V3Clmul.Shim.P08.ExitHost
import ProverX64V3Clmul.Execute.ExecOnce.PublicationExactPlain
import ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceCodeOf
import ProverAsm.Heavy

/-!
# `execute_with` runs no code at given addresses (x86-64)

**`executor_first`**: the contract of `execute_with` with the serial run's page count, and with this fact: its run steps from no address of `A` before its end. The ends are a return, a failed allocation, and an end of one of the two setups.
The premises beside the contract's own are `Clear callBodies A`, on our placed code, and the runtime's contracts at `exitHost A`.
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
open ProverX64V3Clmul.DispKit (Runs SetupStopOf SetupsEnd noStops stopLabels)

section
variable [H : Host] {A : List Int64}

/-- The executor's image is loaded there. -/
theorem loaded_exitHost (hA : Clear callBodies A) {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) : @ExecLoaded (exitHost A) Z σ0 m0 tb off := by
  have op : ∀ (i : Nat) {F : List Directive} {k : Nat}, Execute.extraCode[i]? = some F → Placed F k → @Placed (exitHost A) F k := fun _ _ _ hi ↦
    hA.placed (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? hi)))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5⟩ := h
  refine @ExecLoaded.mk (exitHost A) Z σ0 m0 tb off ?_ ?_ ?_ ?_ ?_ h6 ?_ ?_ (@Execute.ExecOnce.WorkerPlaced.mk (exitHost A) (c1.imp fun _ ↦ op 0 rfl) (c2.imp fun _ ↦ op 1 rfl) (c3.imp fun _ ↦ op 2 rfl) (c4.imp fun _ ↦ op 3 rfl)
    (c5.imp fun _ ↦ op 4 rfl))
  all_goals rwa [mask_inst]

omit H in
/-- Two records of names over the same labels are one if their shared memory, their writes and their frees are. -/
private theorem vocab_heq {L L' : Kraken.Labels} (e : L = L') {V : @ExecVocab L} {V' : @ExecVocab L'} (h1 : @Shared.At L (@ExecVocab.Sh L V) = @Shared.At L' (@ExecVocab.Sh L' V')) (h2 : @ExecVocab.writes L V = @ExecVocab.writes L' V') (h3 : @ExecVocab.frees L V = @ExecVocab.frees L' V') :
    HEq V V' := by
  subst e
  obtain ⟨⟨_, _, _⟩, _, _, _, _, _, _⟩ := V
  obtain ⟨⟨_, _, _⟩, _, _, _, _, _, _⟩ := V'
  cases h1
  cases h2
  cases h3
  rfl

/-- **The names of `execute_with`'s contract speak of labels and of memory only.** -/
private theorem readyVocab_exitHost (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) : HEq (@readyVocab (exitHost A) tb cell off σs ms) (readyVocab tb cell off σs ms) := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost H := mask_inst
  refine vocab_heq e ?_ ?_ ?_
  all_goals
    dsimp only [readyVocab, readyShared, tableShared, Shared.and]
    rw [e]

private theorem publishVocab_exitHost (tb : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w : DataMem) : HEq (@publishVocab (exitHost A) tb off σs ms w) (publishVocab tb off σs ms w) := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost H := mask_inst
  refine vocab_heq e ?_ ?_ ?_
  · dsimp only [publishVocab, ExecVocab.whole, ExecVocab.tabled, readyVocab, readyShared, tableShared, Shared.and]
    rw [e]
  · rfl
  · rfl

omit H in
/-- A statement over the labels and such names. -/
private theorem vocab_iff {L L' : Kraken.Labels} (e : L = L') {V : @ExecVocab L} {V' : @ExecVocab L'} (h : HEq V V') (P : ∀ L : Kraken.Labels, @ExecVocab L → Prop) : P L V ↔ P L' V' := by
  subst e
  cases h
  exact Iff.rfl

/-- The premises of `cpu::prove`'s run up to `execute_with` speak of labels and of memory only. -/
private theorem publishStart_exitHost {rt : Runtime} {tb : BitVec 64} {off S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData}
    (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) : @PublishStart _ (exitHost A) rt tb off S x program bl ρ σ0 H0 m0 := by
  have e : @instLabelsOfHost (exitHost A) = @instLabelsOfHost H := mask_inst
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine @PublishStart.mk _ (exitHost A) _ _ _ _ _ _ _ _ _ _ _ ?_ h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ h10 h11 h12 ?_ h14
  rotate_left
  · have h := (vocab_iff e (readyVocab_exitHost (A := A) tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0) fun L V ↦ @SharedAt L V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0).2 h3
    rwa [show @addrOf (@instLabelsOfHost (exitHost A)) workerIdDtpoffLabel = addrOf workerIdDtpoffLabel by rw [e]]
  all_goals first
    | assumption
    | rwa [e]

variable {Block : Type} {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} {rt : Runtime} {S0 T Sw Sc S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {es : List Emit} {tb : BitVec 64} {off : Nat}
  {σ : RtState} {H0 : BitVec 64 → Prop} {bl : List HeapBlock} {m : MachineData}

/-- **`execute_with` ends as its contract says, and it steps from no address of `A` before.** The ends that are no return: a failed allocation, an end of a setup in `Et` or `Ep` inside the run from `s0`, or a state that no such run reaches. The last is gone in a run
from `s0` (`DispKit.eventually_tied`). The setups' ends and the runs are those of `exitHost A`. `hN` is asked for a process with no pool. -/
theorem executor_first {Et Ep : MachineState → Prop} {s0 : MachineState} (hN : PoolUninit m.dmem → @SetupsEnd (exitHost A) Et Ep rt tb off) (hA : Clear callBodies A) (hE : QuietAt A) (hP : ∀ F ∈ callBodies, ∃ k, Placed F k) (L : @RuntimeContracts (exitHost A) rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hg : @GetenvDbgProfSpec (exitHost A) rt rt.budget)
    (hpg : EachPages N x program y es) (hf : ProverAsm.Model.Segments.eventsFit x.adv = true) (hs : PublishStart rt tb off S0 x program bl x.rho σ H0 m) (hld : ExecLoaded (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m tb off)
    (hst : Shim.StartProgram x program) (hv : ValidInput x) (hdk : @ProverX64V3Clmul.DispKit.LibDf (exitHost A) rt rt.budget tb off)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + Execute.SegRun.workerFrame ≤ Sw) (h3 : Sc + Execute.SegRun.workerFrame + drainFrame + 232 ≤ S + Execute.WalkMem.walkFrame) (h4 : S + segRunFrame + frameSize + 672 ≤ T)
    {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) :
    ExecuteWithSharedBy (OffStep A) (fun st ↦ (AllocAbort st ∨ @SetupStopOf (exitHost A) Et Ep rt tb off s0 st) ∨ ¬ @Runs (exitHost A) (@Host.exe (exitHost A)) s0 st) (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) C (ProverAsm.Contract.Prove.pagedReprOf Block N) rt T x (fun q ↦ callMine S0 m q ∨ HeldMem σ H0 q) σ m := by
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
  have h := Execute.ExecOnce.executor_any_pages (H := exitHost A) (Et := Et) (Ep := Ep) hpg hf p0 p1 p2 p3 (op 4 rfl) (op 5 rfl) c1 c2 c3
    (S0 := S0) (σ := σ) (H0 := H0) (bl := bl) (m := m) (tb := tb) (off := off) (rt := rt) (x := x) (program := program) (publishStart_exitHost hs) (loaded_exitHost hA hld) hst hv (by rw [e]; exact L) hdk hg
    h1 h2 h3 h4 s0 (by rw [e]; exact hN) hser hC σ' H' program' bl' m'
    ⟨by rw [e]; exact hm'.1, (vocab_iff e (publishVocab_exitHost (A := A) tb off σ m m.dmem) fun L V ↦ @SharedAt L V T σ' H' [(reg m' .rdi, 296), (reg m' .rsi, 216), (reg m' .r8, 48), (reg m' .r9, 24)] m').2 hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, by rw [e]; exact hm'.2.2.2.2.1, hm'.2.2.2.2.2⟩
  have h' := run_of_exitHost hE h
  rw [show @Kraken.label! (@instLabelsOfHost (exitHost A)) ProverAsm.Contract.Prove.executeWithLabel = Kraken.label! ProverAsm.Contract.Prove.executeWithLabel by rw [e]] at h'
  refine h'.monoR fun st hs ↦ ?_
  rcases hs with ⟨a, b, c⟩ | ((h | h) | h)
  · exact .inl ⟨a, b, (vocab_iff e (publishVocab_exitHost (A := A) tb off σ m m.dmem) fun L V ↦ @ExecuteWithSharedPost L _ _ V _ _ _ _ _ _ _ _ _ _).1 c⟩
  · rw [allocAbort_exitHost] at h
    exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr h)

end

/-! ## The exits -/

private theorem call_apart : (callBodies.all fun F ↦ noStops F && apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code) = true := by heavy_decide

/-- **The executor's functions are clear of the exits.** -/
theorem call_clear [Host] {kp ke : Nat} {r : Int64} (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : Clear callBodies [r]) : Clear callBodies (exitAddrs kp ke r) :=
  .of_exits hs hp he hr call_apart

end Frozen.P08

#guard_axioms Frozen.P08.executor_first
#guard_axioms Frozen.P08.call_clear
