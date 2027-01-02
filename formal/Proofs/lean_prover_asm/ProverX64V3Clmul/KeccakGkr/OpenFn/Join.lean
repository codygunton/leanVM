module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Libs
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstSums
public import ProverX64V3Clmul.KeccakGkr.OpenFn.WtStart
import ProverAsm.Heavy

/-!
# `open`'s stretches, joined (x86-64)

`openAbort_of`: the contract of `open` for its callers (`OpenAbortSpec`), for each stack of at least `openStack` bytes, from the placed code, the library's contracts and one stretch that is open and its premise: `SlicesStretch`, from the end of the rounds over the step (`1883`) to the slices (`2497`). It has only the premises that
`OpenCtx` gives and the state at its start.

- `OpenLibs.toSteps`: from the entry to the end of the rounds over the step;
- `OpenLibs.toRound`, `OpenLibs.toSlot`, `OpenLibs.toSlots`: from the entry to the start of each round, and to the end of the rounds over the slot;
- `OpenLibs.run`: from the entry to the return;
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
open ProverX64V3Clmul.Mle.EvalPar (closed_budget)
open ProverX64V3Clmul.KeccakGkr.Prove (OpenKPost)
open ProverX64V3Clmul.KeccakGkr.Rows (openStack)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **Open: the slices at the steps' point** (`1883` to `2497`), or a refused allocation. -/
def SlicesStretch [Host] (k : Nat) (c : OCall) : Prop :=
  ∀ {lines : Nat → BitVec 64 × Nat} {inP ptP : BitVec 64} {x : StepState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {st : MachineState}, StepsCut c lines inP ptP x sp pf pv σ st.data → st.pc = Host.addrOf (k + 1883) →
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2497) ∧ ∃ lines' inP ptP slP x sp pf pv σ', SlicesCut c lines' inP ptP slP x sp pf pv σ' st'.data) st

end

public section

variable [Host] {S0 Sw off k : Nat} {tb cell : BitVec 64} {c : OCall} {st : MachineState}

/-- **From the entry to the start of round `r` over the step** (`1224`), the point's buffer aligned. -/
theorem OpenLibs.toRound (L : OpenLibs S0 k c) (he : OEntry c) {r : Nat} (hr : r < c.nv) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 1224) ∧ ∃ lines P x sp pf pv σ, P.ptP.toNat % 8 = 0 ∧ RoundCut c r lines P x sp pf pv σ st'.data) st := by
  obtain ⟨_, _, C⟩ := L.steps
  obtain ⟨_, _, _, _, _, B⟩ := L.start
  refine bindR (open_start B he h0 hpc) fun _ ⟨p, _, _, _, _, H⟩ _ ↦ ?_
  refine bindR (H.toRound C he L.eqTable (closed_budget S0).2.2.2.2.2.1 (L.fits L.eqFits) p (.refl _)) fun _ ⟨_, p, _, _, _, _, hal, M⟩ _ ↦ ?_
  refine (M.upTo C he r (by omega) p (.refl _)).mono fun _ h ↦ h.imp_left fun ⟨p, l, P', x, sp, pf, pv, σ, e, h⟩ ↦ ⟨p, l, P', x, sp, pf, pv, σ, e ▸ hal, ?_⟩
  rwa [Nat.zero_add] at h

/-- **From the entry to the end of the rounds over the step** (`1883`). -/
theorem OpenLibs.toSteps (L : OpenLibs S0 k c) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 1883) ∧ ∃ lines inP ptP x sp pf pv σ, StepsCut c lines inP ptP x sp pf pv σ st'.data) st := by
  obtain ⟨_, _, C⟩ := L.steps
  obtain ⟨_, _, _, _, _, B⟩ := L.start
  refine bindR (open_start B he h0 hpc) fun _ ⟨p, _, _, _, _, H⟩ _ ↦ ?_
  exact (H.steps C he L.eqTable (closed_budget S0).2.2.2.2.2.1 (L.fits L.eqFits) p (.refl _)).mono fun _ h ↦ h.imp_left fun ⟨_, p, _, _, _, _, _, _, _, H⟩ ↦ ⟨p, _, _, _, _, _, _, _, _, H⟩

/-- **From the entry to the slices** (`2497`), with the open stretch. -/
theorem OpenLibs.toSlices (L : OpenLibs S0 k c) (he : OEntry c) (G : SlicesStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2497) ∧ ∃ lines inP ptP slP x sp pf pv σ, SlicesCut c lines inP ptP slP x sp pf pv σ st'.data) st :=
  bindR (L.toSteps he h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, H⟩ _ ↦ G H p

/-- **From the entry to the start of round `r` over the slot** (`2748`), with the open stretch. -/
theorem OpenLibs.toSlot (L : OpenLibs S0 k c) (he : OEntry c) (G : SlicesStretch k c) {r : Nat} (hr : r < 6) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2748) ∧ ∃ lines P x sp pf pv σ, SlotCut c r lines P x sp pf pv σ st'.data) st :=
  bindR (L.toSlices he G h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, _, H⟩ _ ↦
    bindR (slicesCut_slots L.code he L.rustAlloc (L.fits (by omega)) H p) fun _ ⟨_, _, Q, p⟩ _ ↦
      (slots_upTo L.code L.lib he L.addScalar (L.fits (by unfold addScalarStack; omega)) L.duplex L.growPoint (L.fits (by omega)) L.fold (L.fits (by omega)) (by omega) r (r := 0) (by omega) Q p).mono
        fun _ h ↦ h.imp_left fun ⟨P, x, sp, pf, pv, σ, Q, p⟩ ↦ ⟨p, _, P, x, sp, pf, pv, σ, by rwa [Nat.zero_add] at Q⟩

/-- **From the entry to the end of the rounds over the slot** (`3058`), with the open stretch. -/
theorem OpenLibs.toSlots (L : OpenLibs S0 k c) (he : OEntry c) (G : SlicesStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 3058) ∧ ∃ lines P x sp pf pv σ, SlotsCut c lines P x sp pf pv σ st'.data) st :=
  bindR (L.toSlices he G h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, _, H⟩ _ ↦
    bindR (slicesCut_slots L.code he L.rustAlloc (L.fits (by omega)) H p) fun _ ⟨_, _, Q, p⟩ _ ↦
      (slots_run L.code L.lib he L.addScalar (L.fits (by unfold addScalarStack; omega)) L.duplex L.growPoint (L.fits (by omega)) L.fold (L.fits (by omega)) (by omega) 5 rfl Q p).mono
        fun _ h ↦ h.imp_left fun ⟨P, x, sp, pf, pv, σ, Q, p⟩ ↦ ⟨p, _, P, x, sp, pf, pv, σ, Q⟩

/-- **The whole of `open`**, with the open stretch: it returns with its postcondition, or an allocation was refused. -/
theorem OpenLibs.run (L : OpenLibs S0 k c) (he : OEntry c) (G : SlicesStretch k c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ OpenKPost c.rt c.N c.σ c.X c.lines c.shape c.col c.cl c.mv c.sp c.pf c.os c.h c.m0 st'.data) st :=
  bindR (L.toSlices he G h0 hpc) fun _ ⟨p, _, _, _, _, _, _, _, _, _, H⟩ _ ↦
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

/-- **The contract of `open` for its callers**, from the placed code and the library's contracts, with the open stretch: for each stack of at least `openStack` bytes and each dispatch of the thread whose blocks the library knows. -/
theorem openAbort_of {rt : Runtime} (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hb : rt.budget = S0) (hp : Placed openCode k)
    (G : ∀ c : OCall, OpenCtx S0 Sw tb cell off k c → SlicesStretch k c) : ∀ N X, openStack S0 ≤ N → X.tbs 0 = tb → X.cell = cell → X.off = off → OpenAbortSpec rt N X := by
  intro N X hN h1 h2 h3 c e1 e2 e3 he
  have C : OpenCtx S0 Sw tb cell off k c := ⟨e1 ▸ hB, e1 ▸ hO, hp, e2 ▸ hN, e1 ▸ hb, e3 ▸ ⟨h1, h2, h3⟩, he⟩
  exact (C.libs.run he (G c C) (st := ⟨c.m0, Kraken.label! Prove.openSym⟩) rfl (hp.label (j := 0) rfl)).mono fun _ h ↦ h.imp_right (·.abort)

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenLibs.toSteps
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.OpenLibs.run
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.openAbort_of
