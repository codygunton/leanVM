module

public import ProverX64V3Clmul.Ntt.HandOver.HoReal

/-!
# The hand-over's dispatch is safe on the pool's machine, and what its END gives

For any sink that realizes its claims' steps (`SinkOk`, one realization of `SinkStepsRealizedAt` at the dispatch's start)
and the facts at `drain`'s entry (`HoFacts`):

- `readySteps_counted`: the model's `ReadySteps`, for the steps with the counts that the machine's kit adds;
- `ho_safe`: `Safe` of the ABSTRACT machine (checked here), its END `HoEnd`: `HoPost` and every worker at rest;
- `ho_dispatch`: the same with the END in the real memory (`RunReal`), as `DrainSpecMachine` asks for it.

None of this says anything of the real threads: that a real run has the machine's END is the trusted contract, and no
prefix correspondence of real runs is stated.
-/

namespace ProverX64V3Clmul.Ntt.HandOver.TrampH

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Contract.Commit.SinkRealized ProverX64V3Clmul.Runtime.HandEnv ProverAsm.Runtime.EnvV2
open ProverX64V3Clmul.Runtime.StepsKitM ProverX64V3Clmul.Ntt.HandOver.OwnH

@[expose] public section

section
variable [Host] {Loc : Type} {D : Disp} {y : HoArgs} {kH Ss : Nat} {blk : Nat → List K} {Place Wj : BitVec 64 → Prop}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {w : SinkM Loc}

/-- A counted step of a claim is one of its steps, or counts. -/
theorem mem_csegs (hsk : SinkOk D y Ss blk Place Wj steps l0 w) {c : Claim}
    {f : DataMem × (Loc × Nat) → DataMem × (Loc × Nat)} (hf : f ∈ (csegs w c).flatten) :
    f = tick ∨ ∃ g ∈ steps c, f = liftN g := by
  obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp hf
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl'
    have e : (ProverX64V3Clmul.Runtime.StepsKit.tsegs w.w0 c).getD i [] =
        (ProverX64V3Clmul.Runtime.StepsKit.tsegs w.w0 c)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rcases tsegs_getD (w := w) c i with h0 | ⟨k, b, hk, hk', -, h0⟩
    · rw [e] at h0; rw [h0] at hg; cases hg
    · rw [e] at h0; rw [h0] at hg
      exact .inr ⟨g, (mem_of_seg hsk hk hk' hg).2, rfl⟩
  · exact .inl (List.mem_singleton.mp h)

/-- **`ReadySteps` for the counted steps**, from the run invariant of the model. -/
theorem readySteps_counted {Q : DataMem × (Claim → Loc) → Prop} (hQ : HoQ D.job.tasks y blk steps w.bsteps Q)
    (hsk : SinkOk D y Ss blk Place Wj steps l0 w) (hq0 : Q (D.mem, l0)) :
    ReadySteps (· = D.mem) y.j.Inv (fun c ↦ (l0 c, 0)) (CReady y blk) (fun c ↦ (csegs w c).flatten) D.job.tasks := by
  refine ⟨fun s ↦ Q (er s), fun d hd ↦ hd ▸ hq0, fun s hs ↦ hQ.inv _ hs, fun c hc f hf s hs ↦ ?_,
    fun c c' hc hc' ha f hf s hs hr ↦ ?_⟩
  · rcases mem_csegs hsk hf with rfl | ⟨g, hg, rfl⟩
    · rw [er_tick]; exact hs
    · rw [er_liftN]; exact hQ.step c hc g hg _ hs
  · rcases mem_csegs hsk hf with rfl | ⟨g, hg, rfl⟩
    · exact hr
    · have := hQ.other c c' hc hc' ha g hg _ hs hr
      rw [← er_liftN] at this
      exact this

/-- **The END of the hand-over's run on the machine**: `HoPost`, and every worker at rest. -/
def HoEnd (D : Disp) (y : HoArgs) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (γ : Ghost)
    (M : DataMem) : Prop :=
  HoPost D y steps l0 γ M ∧ ∀ v < D.T, AtRest D.tbs D.off γ M v

/-- **The hand-over's dispatch is safe on the abstract machine** (`Safe`), with `HoEnd` at its END. -/
theorem ho_safe {L : DataMem → List (BitVec 64 × Nat)} (F : HoFacts D y kH Ss blk Place Wj L)
    (hsk : SinkOk D y Ss blk Place Wj steps l0 w) (hL : L = w.L) {Pre : DataMem → Prop}
    (hrs : ReadySteps Pre y.j.Inv l0 (CReady y blk) steps D.job.tasks) (hpre : Pre D.mem)
    (hrd : ∀ c, ClaimOf D.T D.job.tasks c → CReady y blk c D.mem) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), ProverAsm.Runtime.Safe D (HoEnd D y steps l0) Inv fp := by
  obtain ⟨Q, hq0, hQ⟩ := hoQ_of (w := w) hrs hpre hsk
  have hc := codeSteps F hQ hsk hq0 hL
  have hc' := { hc with
    final := fun M γ s cs h1 h2 h3 h4 h5 h6 h7 ↦
      (⟨hc.final M γ s cs h1 h2 h3 h4 h5 h6 h7, h2⟩ : HoEnd D y steps l0 γ M) }
  obtain ⟨_, h⟩ := hc'.safe (readySteps_counted hQ hsk hq0) rfl (fun c h _ ↦ hrd c h) fun v hv ↦
    ⟨D.lines v, (F.job.entry.tls v hv).1, rfl⟩
  exact ⟨_, _, _, h⟩

/-- **The hand-over's dispatch, as the pool's contract asks for it at one place of the claims' stacks**: the abstract machine is
safe, and its END gives `RunReal` in every real memory when the site's wait is over. -/
theorem ho_dispatch {L : DataMem → List (BitVec 64 × Nat)} (E : EntryAt D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (F : HoFacts D y kH Ss blk Place Wj L)
    (hsk : SinkOk D y Ss blk Place Wj steps l0 w) (hL : L = w.L) {Pre : DataMem → Prop} {eff : Claim → DataMem → DataMem}
    (hrs : ReadySteps Pre y.j.Inv l0 (CReady y blk) steps D.job.tasks) (hpre : Pre D.mem)
    (hrd : ∀ c, ClaimOf D.T D.job.tasks c → CReady y blk c D.mem)
    (hlin : Linearizable Pre y.j.Same steps l0 eff D.T)
    (htrans : ∀ a b c, y.j.Same a b → y.j.Same b c → y.j.Same a c)
    (htr : ∀ cs π, Tiles D.T D.first D.job.tasks cs → π.Perm cs → ∀ e₀, y.j.Same e₀ (runClaims eff π D.mem) →
      ∃ e, y.j.Same e (runClaims eff π D.m.dmem) ∧ SameOutside e e₀ fun q ↦ D.mem.get? q ≠ D.m.dmem.get? q)
    (harr : ∀ π e₀, y.j.Same e₀ (runClaims eff π D.mem) → ∀ q, InRange D.wp (workerBytes * D.T) q →
      e₀.get? q = D.mem.get? q) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      ProverAsm.Runtime.Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem D.S D.T D.stk D.m j M d → ∀ σ' d',
        Late D.rt D.T D.wp D.tbs γ.rt d σ' d' → RunReal D eff y.j.Same y.H { γ with rt := σ' } d') Inv fp := by
  obtain ⟨X, Inv, fp, h⟩ := ho_safe F hsk hL hrs hpre hrd
  exact ⟨X, Inv, fp, h.post_mono fun _ _ h' _ _ _ hd _ _ hl ↦
    HoEnd.real E P F.ent F.shared hlin hpre htrans htr harr h'.1 h'.2 hd hl⟩

end

end

#guard_axioms ho_safe
#guard_axioms ho_dispatch

end ProverX64V3Clmul.Ntt.HandOver.TrampH
