import ProverX64V3Clmul.Execute.ExecOnce.PublicationExactPlain
import ProverX64V3Clmul.Execute.ExecOnce.ExecRestOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Shim.P08.FrozenPublication
import ProverX64V3Clmul.Shim.OwnLegs
import ProverAsm.Contract.Prove.PublishLayout
import ProverAsm.Layout.X64.Frag.Spec
import ProverAsm.Heavy

/-!
# The publication under a step relation, from what a call has at its entry (x86-64)

The parts of `frozen_p08_of` (`FrozenPublicationOf.lean`) that do not speak of the fixed text's premises:

- `CleanStep exits`: a step from a state at no address of `exits`, at no stop entry and at no entry of a failed allocation. `Before exits` is `Eventually (CleanStep exits)`;
- `own23`, `own69`, `own118`: the own instructions of `cpu::prove` and `cpu::prove_execution` on the three stretches are at none of the exits, if the return address of the call is not one of them (`ReturnOutside`);
- **`publish_to_execution`**: from `cpu::prove`'s entry to 23, and to `prove_execution`'s entry, for any step relations, from `PublishStart` alone;
- **`execution_to_build`**: from 69 to 118 or 112, for each stack of `layout_of`, from its contract at the one call;
- `buildInputs_of`: the fixed text's words for the build's inputs.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput AtAllocFailure)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Orch (Blocks Callees)
open ProverAsm.Contract.Prove (RunTrace)
open ProverAsm.Contract.Prove.EntryImage 
open ProverAsm.Contract.Bus.Callees (LayoutOfSpec LayoutOfPre LayoutOfPost layoutOfLabel)
open ProverAsm.Contract.Layout (LayoutOfFragPre LayoutOfFragOk LayoutOfFragErr proveLayoutOfLoc proveBuildLoc)
open ProverAsm.Layout.X64.Frag (LayoutCalled PowLens)
open ProverX64V3Clmul.DispKit (stepOn InBody siteOk site_in noStops off_stops offOk off_site stopLabels StepTo RunTo all_meet OnTo23 OnTo69 OnTo118 entry_body afterExec_body afterCopy_body okRun_body head_body c0_body cL_body)
open ProverX64V3Clmul.Shim (cpuProveLabel CpuProvePreGot)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headPre_of headRepr_run)

/-! ## Steps that meet no exit -/

/-- **A machine step from a state at no address of `exits`, at no stop entry and at no entry of a failed allocation.** -/
def CleanStep [Host] (exits : List Int64) (st : MachineState) (next : MachineState → Prop) : Prop :=
  st.pc ∉ exits ∧ ¬ AtStop st ∧ ¬ AtAllocFailure st ∧ step1 Host.exe st next

/-- The return address `a` is at no own instruction of `cpu::prove` before 67 and of `cpu::prove_execution` before 112. -/
def RetOutside [Host] (kp ke : Nat) (a : Int64) : Prop := ¬ InBody kp 67 a ∧ ¬ InBody ke 112 a

section
variable [Host] {E E' : List Int64} {P Q : MachineState → Prop} {s : MachineState}

theorem before_iff : Before E P s ↔ Eventually (CleanStep E) P s := Iff.rfl

/-- Fewer exits. -/
theorem CleanStep.sub (h : ∀ a ∈ E', a ∈ E) (hs : CleanStep E s P) : CleanStep E' s P := ⟨fun ha ↦ hs.1 (h _ ha), hs.2⟩

theorem runTo_trans {a b c : MachineState} (h : RunTo Host.exe a b) (h' : RunTo Host.exe b c) : RunTo Host.exe a c := by
  induction h with
  | refl => exact h'
  | step h1 _ ih => exact .step h1 (ih h')

/-- The end of such a run is a state that a run can lead to. -/
theorem runTo_along (h : Eventually (CleanStep E) Q s) : Eventually (CleanStep E) (fun st ↦ Q st ∧ RunTo Host.exe s st) s := by
  induction h with
  | done s hq => exact .done _ ⟨hq, .refl s⟩
  | step s mid hs _ ih =>
    exact .step _ (fun st ↦ mid st ∧ StepTo Host.exe s st) ⟨hs.1, hs.2.1, hs.2.2.1, fun hb ↦ stepOn_mono (fun _ h ↦ ⟨h.1, h.2.2⟩) (stepOn_meet (hs.2.2.2 hb))⟩ fun st h ↦ Eventually.monoR (ih st h.1) fun _ h' ↦ ⟨h'.1, .step h.2 h'.2⟩

end

/-! ## The functions' own instructions -/

private theorem sites : (siteOk Prove.CpuProve.code 0 && siteOk Prove.CpuProve.code 23 && siteOk Prove.CpuProve.code 67 && siteOk Prove.CpuProveExecution.code 69 && siteOk Prove.CpuProveExecution.code 112 && siteOk Prove.CpuProveExecution.code 118 &&
    noStops Prove.CpuProve.code && noStops Prove.CpuProveExecution.code && apart Prove.CpuProve.code Prove.CpuProveExecution.code && decide (67 ≤ Prove.CpuProve.code.length) && decide (112 ≤ Prove.CpuProveExecution.code.length)) = true := by decide +kernel

section
variable [Host] {F G : List Directive} {k b i n kp ke : Nat} {a : Int64}

/-- The address of directive `i` is that of no instruction before it. -/
theorem not_before (h : siteOk F i = true) (hF : Placed F k) (hn : n ≤ i) : ¬ InBody k n (Host.addrOf (k + i)) := by
  rintro ⟨j, hj, hz, e⟩
  obtain ⟨p, h1, -, -, h2, h3⟩ := site_in h hF
  have := addr_unique hz h2 (e.symm.trans h3)
  omega

theorem clean_of {On : Int64 → Prop} {E : List Int64} (h1 : ∀ x ∈ E, ¬ On x) (h2 : ∀ x, On x → ∀ l ∈ stopLabels, x ≠ Kraken.label! l) {s : MachineState} {P : MachineState → Prop} (h : stepOn On s P) : CleanStep E s P :=
  ⟨fun hx ↦ h1 _ hx h.1, fun ⟨l, hl, e⟩ ↦ h2 _ h.1 l (List.mem_append_left _ hl) e, fun ⟨l, hl, e⟩ ↦ h2 _ h.1 l (List.mem_append_right _ hl) e, fun _ ↦ h.2⟩

/-- **`cpu::prove` from its entry to 23.** -/
theorem own23 (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (ha : RetOutside kp ke a) {s : MachineState} {P : MachineState → Prop} (h : stepOn (OnTo23 kp) s P) :
    CleanStep [a, Host.addrOf (kp + 23)] s P := by
  have S := sites
  simp only [Bool.and_eq_true, decide_eq_true_eq] at S
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, s23⟩, s67⟩, s69⟩, s112⟩, s118⟩, n1⟩, n2⟩, ap⟩, l1⟩, l2⟩ := S
  refine clean_of (fun x hx ↦ ?_) (fun x hx ↦ off_stops hs n1 (show 23 ≤ _ by omega) hp hx) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact fun ⟨j, hj, h⟩ ↦ ha.1 ⟨j, by omega, h⟩
  · exact not_before s23 hp (Nat.le_refl _)

/-- **From 23 to 69.** -/
theorem own69 (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (ha : RetOutside kp ke a) {s : MachineState} {P : MachineState → Prop} (h : stepOn (OnTo69 kp ke) s P) :
    CleanStep [Host.addrOf (ke + 69), a, Host.addrOf (kp + 67)] s P := by
  have S := sites
  simp only [Bool.and_eq_true, decide_eq_true_eq] at S
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, s23⟩, s67⟩, s69⟩, s112⟩, s118⟩, n1⟩, n2⟩, ap⟩, l1⟩, l2⟩ := S
  refine clean_of (fun x hx ↦ ?_) (fun x hx ↦ hx.elim (off_stops hs n1 l1 hp) (off_stops hs n2 (show 69 ≤ _ by omega) he)) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact fun h ↦ h.elim (off_site (DispKit.offOk_mk ap s69 l1) hp he) (not_before s69 he (Nat.le_refl _))
  · exact fun h ↦ h.elim ha.1 fun ⟨j, hj, h⟩ ↦ ha.2 ⟨j, by omega, h⟩
  · exact fun h ↦ h.elim (not_before s67 hp (Nat.le_refl _)) (off_site (DispKit.offOk_mk (DispKit.apart_comm ap) s67 (show 69 ≤ _ by omega)) he hp)

/-- **From 69 to 118 or 112.** -/
theorem own118 (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (ha : RetOutside kp ke a) {s : MachineState} {P : MachineState → Prop} (h : stepOn (OnTo118 ke) s P) :
    CleanStep [Host.addrOf (ke + 118), Host.addrOf (ke + 112), a, Host.addrOf (kp + 67)] s P := by
  have S := sites
  simp only [Bool.and_eq_true, decide_eq_true_eq] at S
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, s23⟩, s67⟩, s69⟩, s112⟩, s118⟩, n1⟩, n2⟩, ap⟩, l1⟩, l2⟩ := S
  refine clean_of (fun x hx ↦ ?_) (fun x hx ↦ off_stops hs n2 l2 he hx) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact not_before s118 he (by omega)
  · exact not_before s112 he (Nat.le_refl _)
  · exact ha.2
  · exact off_site (DispKit.offOk_mk (DispKit.apart_comm ap) s67 l2) he hp

/-- The entry of `cpu::prove` is no stop entry and is not 23. -/
theorem entry_clear (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) : (∀ l ∈ stopLabels, Host.addrOf kp ≠ Kraken.label! l) ∧ Host.addrOf kp ≠ Host.addrOf (kp + 23) := by
  have S := sites
  simp only [Bool.and_eq_true, decide_eq_true_eq] at S
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s0, s23⟩, s67⟩, s69⟩, s112⟩, s118⟩, n1⟩, n2⟩, ap⟩, l1⟩, l2⟩ := S
  have h0 : InBody kp 23 (Host.addrOf kp) := DispKit.first_in s0 hp (by decide)
  exact ⟨off_stops hs n1 (show 23 ≤ _ by omega) hp h0, fun e ↦ not_before s23 hp (Nat.le_refl _) (e ▸ h0)⟩

end

/-! ## The runs -/

section
variable [Host] {Block : Type} {tb : BitVec 64} {off_ Sc : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **From `cpu::prove`'s entry to 23, and from there to `prove_execution`'s entry**, for any step relations and page counts. It is `publish_to_entry_by` without `SharedCall`, and so without the facts at `prove_execution`'s entry that come from it. -/
theorem publish_to_execution [CallShape] {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {S ρ k : Nat} {σ0 : RtState} {m0 : MachineData} {H0 : BitVec 64 → Prop}
    {N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop} (hN : ∀ {P}, N e P → e.mem.pages ≤ P) {Stp : MachineState → Prop} (hp : Placed Prove.CpuProve.code k)
    (h : PublishStart rt tb off_ S x program bl ρ σ0 H0 m0)
    (hex : ∀ C : Callees (EntryTypes RunTrace Block), (∀ p, ProverAsm.Contract.Prove.EntryImage.OnceRuns C (oneRun e ks) x p) → ExecuteWithSharedBy tc Stp (publishVocab tb off_ σ0 m0 m0.dmem) (callRepr.only (· = program)) C (ProverAsm.Contract.Prove.pagedReprOf Block N) rt Sc x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) Prove.CpuProve.code k (Sym.jumpTable Prove.CpuProve.code) Shim.CpuProve.cuts Shim.CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' Prove.CpuProve.code k (Sym.jumpTable Prove.CpuProve.code) Shim.CpuProve.cuts Shim.CpuProve.afterExec) (hW2 : Walks tr' Prove.CpuProve.code k (Sym.jumpTable Prove.CpuProve.code) Shim.CpuProve.cuts Shim.CpuProve.afterCopy)
    (hW3 : Walks tr' Prove.CpuProve.code k (Sym.jumpTable Prove.CpuProve.code) Shim.CpuProve.cuts Shim.CpuProve.okRun) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hmc : Shim.CpuProve.MemcpyBy rt tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, N e P ∧ AtPublished k rt (publishVocab tb off_ σ0 m0 m0.dmem) bl (ProverAsm.Contract.Prove.withPages e P) ks ebl kbl m0 σ H st ∧
        Eventually tr' (fun st' ↦ ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          ExecEntry rt (publishVocab tb off_ σ0 m0 m0.dmem).topoed tb off_ Sc x program bl (ProverAsm.Contract.Prove.withPages e P) ks ebl kbl ρ σ1 H1 mx) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hpre : CpuProvePreGot (callRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine Eventually.monoR (cpu_prove_shared_mid_on (Z := callMine S m0) (Stp := Stp) (XR := ProverAsm.Contract.Prove.pagedReprOf Block N) (XR' := ProverAsm.Contract.Prove.pageReprOf Block N) (V := publishVocab tb off_ σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st' ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ mx σ1 H1, st' = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩ ∧ ExecutionArgs m0 mx ∧
          ExecEntry rt (publishVocab tb off_ σ0 m0 m0.dmem).topoed tb off_ Sc x program bl (ProverAsm.Contract.Prove.withPages e P) ks ebl kbl ρ σ1 H1 mx)
    hp h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin h.image.hole (fun q hq b hb hx ↦ h.own.2 hq (.inr (.inr ⟨b, hb, hx⟩))) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC0 p _ _)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) hW0 hcall hW1 hW2 hW3 hcall' (hex C0 (hrun x))
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 _ ↦ .done _ fun hnew ↦ ?_) hmc hS) fun st hst ↦ ?_
  · obtain ⟨⟨f1, f2, f3, ⟨hP, f4⟩, f5⟩, f6⟩ := g1
    exact ⟨mx, σ1, H1, rfl, g6, h.entry (P := P) hS ⟨⟨f1, f2, f3, ⟨hN hP, f4⟩, f5⟩, f6⟩ g2 g3 g4 g6 hnew hpl hml hrl⟩
  · rcases hst with hst | ⟨P, ebl, kbl, g1, g2, g3⟩
    · exact .inl hst
    · obtain ⟨⟨σ1, H1, g4⟩, hP, hnew⟩ := h.published_of hS g1 g2
      exact .inr ⟨P, ebl, kbl, σ1, H1, hP, g4, Eventually.monoR g3 fun _ hx ↦ hx hnew⟩

variable {rt : Runtime} {S ρ ke : Nat} {σ0 σ : RtState} {m0 mx : MachineData} {H : BitVec 64 → Prop} {d : MachineData}

/-- **From 69 to 118 with the build's start, to 112 with the range error, or to a stop entry**, by the steps of `tr`, from the contract of `layout_of` at its one call (`hlo`). The build's inputs have the run's 296 bytes. -/
theorem execution_to_build [CallShape] {tr : MachineState → (MachineState → Prop) → Prop} (hke : Placed Prove.CpuProveExecution.code ke)
    (own : ∀ s P, stepOn (OnTo118 ke) s P → tr s P)
    (E : ExecEntry rt (publishVocab tb off_ σ0 m0 m0.dmem).topoed tb off_ (S + hF.P + 8) x program bl e ks ebl kbl ρ σ H mx) (ha : ExecutionArgs m0 mx) (hA : At69 mx d) (hn : (ebl ++ kbl).Nodup) (hu : e.unconstrainedReads = []) (hw : PowLens d)
    (hlo : ∀ m', LayoutOfPre rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d) m' ∧ LayoutCalled ke d m' →
      Eventually tr (fun st ↦ (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧ LayoutOfPost rt S σ (proveLayoutOfLoc.progLen d).log2 (proveLayoutOfLoc.memLen d).log2 (proveLayoutOfLoc.rows d) m' st.data) ∨ AtStop st) ⟨m', Kraken.label! layoutOfLabel⟩) :
    Eventually tr (fun next ↦
      (next.pc = Host.addrOf (ke + 118) ∧ ∃ σB a, AtBuildStart rt tb off_ S program bl e ks ebl kbl ρ σ0 m0 σ d σB H a next.data ∧ ∀ q, InRange (proveBuildLoc.exec next.data) 296 q → a.inputs q) ∨
      (next.pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr rt (S + 8) σ proveLayoutOfLoc d next.data) ∨ AtStop next) ⟨d, Host.addrOf (ke + 69)⟩ := by
  refine Eventually.monoR (ProverAsm.Layout.X64.Frag.layoutOfFrag_leg (tc := tr) hke ((c0_body hke hw).imp own) ((cL_body hke).imp own) (fun _ _ _ _ _ _ h ↦ h) (Nat.le_refl _) (E.at69 hA) hlo fun h ↦ absurd hw h) fun next ↦
    Or.imp_left fun ⟨hpc, σB, hok⟩ ↦ ⟨hpc, σB, ?_⟩
  obtain ⟨⟨-, -, hprog, hex, hvec, -⟩, -⟩ := id E.pre
  obtain ⟨bs, F⟩ := E.facts118 hA hok
  obtain ⟨g, buf, cap, inputs, B⟩ := argBytes_of_at118 F hu hprog hex hvec
  exact ⟨_, E.buildStart_of ha hA hn hok F B ⟨g, buf, cap, _, inputs, rfl⟩, fun q hq ↦ (B.inputs q).2 (.inl (by rwa [F.exec] at hq))⟩

end

/-! ## The words -/

section
variable [Host] {rt : Runtime} {b : Nat} {tb : BitVec 64} {tlsOff Sl P : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {σ σL σB : RtState}
  {m d n : MachineData} {H HL : BitVec 64 → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}

/-- `ExecutionPacket` in the fixed form. The budget of the runtime is not in it. -/
theorem packet_of {σ : RtState} {ea va : BitVec 64} {e : PublishedRun} {ks : Blocks} {d : DataMem} (h : Wave0.ExecutionPacket (rt.withBudget b) σ ea va e ks ebl kbl d) (ha : CountsAligned d (off ea 56)) : ExecutionPacket rt σ ea va e ks ebl kbl d :=
  ⟨execAt_iff.2 ⟨h.1, ha⟩, h.2⟩

theorem coldAt_budget {I : Image} {line : BitVec 64 × Nat} (h : ColdAt I (rt.withBudget b) σ tb tlsOff line m) : ColdAt I rt σ tb tlsOff line m :=
  ⟨h.run, h.once, h.std, h.worker, h.threads, h.scratch, h.panic, h.random, h.file, h.loader, h.image, h.hole⟩

/-- **The build's inputs at 118 in the fixed text's words**, for the serial run with `P` pages. It is `Wave0.build_inputs` with the fixed forms: `hin` keeps the pointer of the counts in each memory with the same input bytes. -/
theorem buildInputs_of (hv : ValidInput x) (hsp : Shim.StartProgram x program) (hcomp : Wave0.Completed x program y es) (hP : y.1.pages ≤ P) (hu : (Wave0.publishedRun program y es).unconstrainedReads = [])
    (L : AtLayoutCall (rt.withBudget b) (publishVocab tb tlsOff σ m m.dmem).topoed Sl program bl (ProverAsm.Contract.Prove.withPages (Wave0.publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL d)
    (B : AtBuildStart (rt.withBudget b) tb tlsOff Sl program bl (ProverAsm.Contract.Prove.withPages (Wave0.publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL d σB H a n)
    (hin : ∀ q, InRange (proveBuildLoc.exec n) 296 q → a.inputs q) (hl : ImageLinkPairwise proveImage tb) (hal : CountsAligned n.dmem (off (proveBuildLoc.exec n) 56)) :
    BuildExecutionInputs rt (Sl + 8) σB tb tlsOff (reg m .r8) x program bl (program.decoded.prog.toArray.map ProverAsm.Model.Execute.Op.toTables)
      (ProverAsm.Contract.Prove.withPages (Wave0.publishedRun program y es) P) ⟨y.2.2.toList⟩ ebl kbl (proveLayoutOfLoc.layoutRs d) d n := by
  obtain ⟨m1, hser⟩ := hcomp.serial
  obtain ⟨g, buf, cap, inputs, rfl⟩ := B.args
  have rf := ready_facts B.state.1.1
  have hpb : ∀ g buf cap inputs, ProverAsm.Contract.Prove.Publishes program y es P (ProverAsm.Contract.Prove.argsOf (ProverAsm.Contract.Prove.withPages (Wave0.publishedRun program y es) P) g program ⟨y.2.2.toList⟩ buf cap (proveLayoutOfLoc.layoutRs d) inputs) :=
    fun _ _ _ _ ↦ {
      pages := hP
      mem := rfl
      memUsed := rfl
      trace := rfl
      bytecodeCount := rfl
      counts := rfl
      prog := rfl
      blocks := by simp [ProverAsm.Contract.Prove.argsOf] }
  have hspan := Wave0.published_span hv hsp hcomp (a := ProverAsm.Contract.Prove.argsOf (ProverAsm.Contract.Prove.withPages (Wave0.publishedRun program y es) P) g program ⟨y.2.2.toList⟩ buf cap (proveLayoutOfLoc.layoutRs d) inputs) rfl rfl rfl
  have hnw : ∀ b ∈ bl, NoWrap b.1 b.2 := fun b hb ↦ (L.pre.2.2.2.1.2.2.1.2.2 b (L.live b (List.mem_append_left _ hb))).2.1
  obtain ⟨g', hR', -⟩ := L.exec
  -- the pointer of the counts in a memory with the same input bytes
  have hal' : ∀ d' : DataMem, (∀ q, inputs q → d'.get? q = n.dmem.get? q) → CountsAligned d' (off (proveBuildLoc.exec n) 56) := fun d' hd ↦
    hal.move fun i hi ↦ hd _ (hin _ (inRange_offset hi))
  refine ⟨packet_of (Wave0.packet_of B.exec B.lanes B.wrap ⟨B.run.2.1, B.run.2.2.1, B.run.2.2.2.2.1⟩ (fun b hb ↦ B.live b (List.mem_append_right _ hb)) B.nodup) hal,
    _, at_of (B.at_ n.dmem fun _ _ ↦ rfl) hal, rfl, fun d' hd ↦ at_of (B.at_ d' hd) (hal' d' hd), B.layoutOff, B.inputs, ⟨.frozen hl B.image, rf.2.2.1, B.stackImage, B.stackLive, rf.2.1, rf.1, ?_, ?_, B.progOwned, B.owned, B.heldOff,
      B.frameOff, B.regions, B.seedWrap, B.seedImage, B.seedOff, ?_⟩,
    Wave0.replayRows_of_published hsp hcomp (hpb _ _ _ _) (hpb g' 0 0 fun _ ↦ False) (hR'.execAt L.wrap.1 hu) (ProverAsm.Contract.Prove.progAt_of_programAt L.prog hnw).1, by simp [ProverAsm.Contract.Prove.argsOf], rfl, rfl, rfl, rfl, rfl,
    rfl, by simp [ProverAsm.Contract.Prove.argsOf], by simp [ProverAsm.Contract.Prove.argsOf, Wave0.publishedRun, ProverAsm.Contract.Prove.withPages],
    by simp [ProverAsm.Contract.Prove.argsOf, ProverAsm.Contract.Layout.BuildArgs.run, ProverAsm.Model.Witness.Columns.Run.span], hspan,
    fun i _ ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨T, hT⟩ := B.state.2
    exact ⟨T, rf.2.2.2 T hT, hT⟩
  · rw [B.progPtr]
    exact B.prog
  · exact B.pool.imp (fun ⟨line, h1, h2⟩ ↦ ⟨line, coldAt_budget h1, h2⟩) fun ⟨T, pool, wp, sc, h1, h2, h3, h4, h5, h6⟩ ↦ ⟨T, pool, wp, sc, h1, h2, h3, h4, fun h ↦ (poolPlaces_iff.1 (h5 h)).1, h6⟩
  · have h1 := ProverAsm.Contract.Prove.image_count_le hser P i
    show ((ProverAsm.Contract.Prove.imageOf (ProverAsm.Contract.Prove.pagedMem y P)).cell i).count < max (max _ _) (1 + max _ y.1.counts)
    omega
  · show (ProverAsm.Contract.Prove.bcCounts program y)[i] < 1 + max ((ProverAsm.Contract.Prove.bcCounts program y).foldl max 0) y.1.counts
    have := ProverAsm.Contract.Prove.le_foldl_max (ProverAsm.Contract.Prove.bcCounts program y) hi
    omega

end

end Frozen.P08

#guard_axioms Frozen.P08.publish_to_execution
#guard_axioms Frozen.P08.execution_to_build
#guard_axioms Frozen.P08.buildInputs_of
