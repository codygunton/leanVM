module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Libs
public import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanNext
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SumsHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstSums
public import ProverX64V3Clmul.KeccakGkr.OpenFn.WtStart
import ProverAsm.Heavy

/-!
# `open`'s stretches, joined (x86-64)

`openAbort_of`: the contract of `open` for its callers (`OpenAbortSpec`), for each stack of at least `openStack` bytes, from the placed code, the library's contracts and two stretches that are open and its premises:

- `SumsStretch`: from the step sums' dispatch (`559`) to the end of that stretch (`737`);
- `SlicesStretch`: from the end of the rounds over the step (`1883`) to the slices (`2497`).

Each has only the premises that `OpenCtx` gives and the state at its start.

- `OpenLibs.toSums`: from the entry to the step sums' dispatch;
- `open_run`: from the entry to the return;
- `OpenRefused.abort`: the one failure of the run is a refused allocation at its handler.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (VecHdr addScalarStack)
open ProverAsm.Contract.Prove.Cut (stageOf dtorsOf allocsOf RefusedExit sitesOf)
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (calleeStack closed_budget)
open ProverX64V3Clmul.Mle.FillTab (stackFor levelBytes)
open ProverX64V3Clmul.KeccakGkr.Prove (OpenKPost)
open ProverX64V3Clmul.KeccakGkr.Rows (openStack)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **Open: the step sums** (`559` to `737`), or a refused allocation. -/
def SumsStretch [Host] (k : Nat) (c : OCall) : Prop :=
  ∀ {lines : Nat → BitVec 64 × Nat} {inP : BitVec 64} {hs hd ho : VecHdr} {tn : Nat → BitVec 64 × BitVec 64} {gs : List (List Nat)} {suP : BitVec 64} {σ : RtState} {st : MachineState}, At559 k c lines inP hs hd ho tn gs suP σ st →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 737) ∧ ∃ lines' inP suP gamma sp pf pv σ', SumsCut c lines' inP suP gamma sp pf pv σ' st'.data) st

/-- **Open: the slices at the steps' point** (`1883` to `2497`), or a refused allocation. -/
def SlicesStretch [Host] (k : Nat) (c : OCall) : Prop :=
  ∀ {lines : Nat → BitVec 64 × Nat} {inP ptP : BitVec 64} {x : StepState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, StepsCut c lines inP ptP x sp pf pv σ st.data → st.pc = Host.addrOf (k + 1883) →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2497) ∧ ∃ lines' inP ptP slP x sp pf pv σ', SlicesCut c lines' inP ptP slP x sp pf pv σ' st'.data) st

end

public section

variable [Host] {S0 Sw off k : Nat} {tb cell : BitVec 64} {c : OCall} {st : MachineState}

/-- **From the entry to the step sums' dispatch** (`559`). -/
theorem OpenLibs.toSums (L : OpenLibs S0 k c) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ lines inP hs hd ho tn gs suP σ, At559 k c lines inP hs hd ho tn gs suP σ st') st := by
  have hp := L.code
  have hsw : frameSize + stackFor 1 (calleeStack S0) + SlotWeights.frameBytes ≤ 7000 + S0 := by
    have e1 : stackFor 1 (calleeStack S0) = 240 * 1 + (max S0 24 + 280) := rfl
    have e2 : frameSize = 64 := rfl
    have e3 : SlotWeights.frameBytes = 128 := rfl
    omega
  have hS0 := (closed_budget S0).2.2.2.2.2.1
  obtain ⟨_, _, _, _, J⟩ := L.jobs
  -- The scan of the slots: none has a weight, or all those that have one are in a block.
  have scan : Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ lines inP σ, At100 k c lines inP σ st' ∨ ∃ vP C, At368 k c lines inP vP C σ st') st := by
    refine bindR (A := At38 k c) (((prologue hp he h0 hpc).bind fun _ H ↦ gamma_run L.duplex hp he H).mono fun _ h ↦ .inl h) fun _ H _ ↦ ?_
    refine bindR (slotOne_run L.slotWeights hS0 (Nat.le_refl _) (L.fits hsw) hp he H) fun _ ⟨lines, inP, _, H⟩ _ ↦ ?_
    refine bindR ((first_scan hp he 63 rfl H.in_ ⟨H.r8, H.r15, H.rbx, H.rax, H.rcx, H.r14⟩ H.vec rfl).mono fun _ h ↦ .inl h) fun _ H _ ↦ ?_
    rcases H with H | ⟨s, H⟩
    · exact .done _ (.inl ⟨_, _, _, .inl H⟩)
    · refine bindR (push_first L.lib hp he H) fun _ ⟨_, _, H⟩ _ ↦ ?_
      rcases H with H | H
      · exact .done _ (.inl ⟨_, _, _, .inr ⟨_, _, H⟩⟩)
      · have hlt := H.lt
        exact bindR ((to_286 hp he H).mono fun _ h ↦ .inl h) fun _ H _ ↦ (scan_rest L.lib L.realloc hp he (64 - (s + 1)) (by omega) H).mono fun _ h ↦ h.imp_left fun ⟨_, _, _, H⟩ ↦ ⟨_, _, _, .inr ⟨_, _, H⟩⟩
  refine bindR scan fun _ ⟨_, _, _, H⟩ _ ↦ ?_
  refine bindR (folds_head L.growGroups (L.fits (by omega)) L.rustAlloc L.tls L.plt (L.fits (by omega)) hp he H) fun _ ⟨_, _, _, _, _, H⟩ _ ↦ ?_
  refine bindR (folds_run hp he (L.vts _ (by decide)) L.site J (S' := S0) (by
    have e : BitFold.newStack S0 = BitFold.newFrame + S0 := rfl
    have e' : 216 + BitFold.newFrame ≤ 7536 := by decide
    unfold claimRoom
    omega) (Nat.le_of_eq L.budget) H) fun _ ⟨_, _, _, H⟩ _ ↦ ?_
  exact (sums_head L.lib hp he H).mono fun _ h ↦ h.imp_left fun ⟨_, _, H⟩ ↦ ⟨_, _, _, _, _, _, _, _, _, H⟩

/-- **From the entry to the steps' sums** (`737`), with the open stretch. -/
theorem OpenLibs.toCut (L : OpenLibs S0 k c) (he : OEntry c) (F : SumsStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 737) ∧ ∃ lines inP suP gamma sp pf pv σ, SumsCut c lines inP suP gamma sp pf pv σ st'.data) st :=
  bindR (L.toSums he h0 hpc) fun _ ⟨_, _, _, _, _, _, _, _, _, H⟩ _ ↦ F H

/-- **From the entry to the end of the rounds over the step** (`1883`), with the open stretch. -/
theorem OpenLibs.toSteps (L : OpenLibs S0 k c) (he : OEntry c) (F : SumsStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 1883) ∧ ∃ lines inP ptP x sp pf pv σ, StepsCut c lines inP ptP x sp pf pv σ st'.data) st := by
  obtain ⟨_, _, C⟩ := L.steps
  refine bindR (L.toCut he F h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, H⟩ _ ↦ ?_
  exact (H.steps C he L.eqTable (closed_budget S0).2.2.2.2.2.1 (L.fits L.eqFits) p (.refl _)).mono fun _ h ↦ h.imp_left fun ⟨_, p, _, _, _, _, _, _, _, H⟩ ↦ ⟨p, _, _, _, _, _, _, _, _, H⟩

/-- **From the entry to the slices** (`2497`), with the two open stretches. -/
theorem OpenLibs.toSlices (L : OpenLibs S0 k c) (he : OEntry c) (F : SumsStretch k c) (G : SlicesStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2497) ∧ ∃ lines inP ptP slP x sp pf pv σ, SlicesCut c lines inP ptP slP x sp pf pv σ st'.data) st :=
  bindR (L.toSteps he F h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, H⟩ _ ↦ G H p

/-- **The whole of `open`**, with the two open stretches: it returns with its postcondition, or an allocation was refused. -/
theorem OpenLibs.run (L : OpenLibs S0 k c) (he : OEntry c) (F : SumsStretch k c) (G : SlicesStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ OpenKPost c.rt c.N c.σ c.X c.lines c.shape c.col c.cl c.mv c.sp c.pf c.os c.h c.m0 st'.data) st :=
  bindR (L.toSlices he F G h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, _, H⟩ _ ↦
    slicesCut_return L.code L.lib he L.rustAlloc (L.fits (by omega)) L.addScalar (L.fits (by unfold addScalarStack; omega)) L.duplex L.growPoint (L.fits (by omega)) L.fold (L.fits (by omega)) (by omega) H p

/-! ## The ends -/

theorem refusedExit_abort {st : MachineState} (h : RefusedExit st) : AllocAbort st := h.elim (fun h ↦ .of_raw h.1 h.2) .of_alloc

theorem sites_abort {calls : List (Nat × Label)} {s : LibSite} (h : s ∈ sitesOf k calls) (he : s.exit st) : AllocAbort st := by
  obtain ⟨⟨i, l⟩, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact refusedExit_abort he

/-- **The one failure of the run is a refused allocation at its handler**, of the function, of a function that it calls or of a job. -/
theorem OpenRefused.abort {s0 : MachineState} (h : OpenRefused k s0 st) : AllocAbort st := by
  rcases h with h | ⟨calls, ⟨ks, -, rfl⟩, s, hs, _, -, -, -, he⟩
  · cases h with
    | lib mem at_ _ => exact sites_abort mem at_
    | sub mem _ _ ends =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
      exact ends.2
    | claim mem _ _ _ _ => exact absurd mem List.not_mem_nil
    | record mem _ _ _ _ => exact absurd (show _ ∈ dtorsOf openCode 0 openCode.length from mem) (by rw [show dtorsOf openCode 0 openCode.length = [] by decide +kernel]; exact List.not_mem_nil)
  · obtain ⟨_, -, hs⟩ := List.mem_flatMap.1 hs
    exact sites_abort hs he

/-- **The contract of `open` for its callers**, from the placed code and the library's contracts, with the two open stretches: for each stack of at least `openStack` bytes and each dispatch of the thread whose blocks the library knows. -/
theorem openAbort_of {rt : Runtime} (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hb : rt.budget = S0) (hp : Placed openCode k) (F : ∀ c : OCall, OpenCtx S0 Sw tb cell off k c → SumsStretch k c)
    (G : ∀ c : OCall, OpenCtx S0 Sw tb cell off k c → SlicesStretch k c) : ∀ N X, openStack S0 ≤ N → X.tbs 0 = tb → X.cell = cell → X.off = off → OpenAbortSpec rt N X := by
  intro N X hN h1 h2 h3 c e1 e2 e3 he
  have C : OpenCtx S0 Sw tb cell off k c := ⟨e1 ▸ hB, e1 ▸ hO, hp, e2 ▸ hN, e1 ▸ hb, e3 ▸ ⟨h1, h2, h3⟩, he⟩
  exact (C.libs.run he (F c C) (G c C) (st := ⟨c.m0, Kraken.label! Prove.openSym⟩) rfl (hp.label (j := 0) rfl)).mono fun _ h ↦ h.imp_right (·.abort)

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenLibs.toSums
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenLibs.run
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.openAbort_of
