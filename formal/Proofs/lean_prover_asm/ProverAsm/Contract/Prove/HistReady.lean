module

public import ProverAsm.Contract.Prove.HistShared
public import ProverAsm.Contract.Prove.TableShared
import ProverAsm.Heavy

/-!
# The pinned prover's names over a quiet step

`readyVocab_stable`: `VStable` of `readyVocab`: what the executor may write and free of the shared memory (`ExecWrites`, `ExecFrees`, `TABLE`) does not grow
over a step that leaves the held memory alone.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)

public section

section
variable [Kraken.Labels] {σ σ' σs : RtState} {tb cell : BitVec 64} {off : Nat} {M H : BitVec 64 → Prop} {d d' : DataMem} {ms : MachineData}

omit [Kraken.Labels] in
/-- A quiet step, back. -/
theorem quiet_back (hla : LiveApart σ d) (ht : SameThreads σ σ') (hs : ∀ p, H p → d'.get? p = d.get? p) (ho : ∀ p, H p → ¬ σ.own p)
    (hk : ∀ b ∈ σ.live, Meets H b → b ∈ σ'.live) (hn : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets H b) : Quiet σ' σ d' d H :=
  ⟨⟨ht.1.symm, ht.2.symm⟩, hla, fun p hp ↦ (hs p hp).symm, ho, fun b hb hm ↦ (hn b hb).resolve_right fun h ↦ h hm, fun b hb ↦ by
    by_cases hm : Meets H b
    · exact .inl (hk b hb hm)
    · exact .inr hm⟩

/-- **The two sets over a quiet step.** -/
theorem execSets_quiet (hr : ReadyState σ tb cell off M d) (hcw : cell = tb + addrOf workerIdDtpoffLabel)
    (hH : ∀ p, M p ∨ StatByte tb p → H p) (hq : Quiet σ' σ d' d H) :
    (∀ p, ExecWrites tb cell off σ' d' H p → ExecWrites tb cell off σ d H p) ∧
      ∀ b, ExecFrees tb cell off σ' d' H b → ExecFrees tb cell off σ d H b := by
  have hs : ∀ p, H p → d'.get? p = d.get? p := fun p hp ↦ (hq.same p hp).symm
  have hS : ∀ p, StatByte tb p → H p := fun p hp ↦ hH p (.inr hp)
  have hth : ∀ p, OwnThread tb cell off p → H p := fun p hp ↦ hH p (.inl (hr.thread p hp))
  have htop : ∀ T, TopologyAt T d → TopologyAt T d' := fun T h ↦
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ hs _ (hS _ (stat_ready (l := (topologyLabel, 24))
      (by decide +kernel) (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))
  have hun : PoolToStart d' → PoolToStart d := fun ⟨h1, h2⟩ ↦
    ⟨hq.wordAt (N := 16) h1 (by decide) fun p hp ↦ hS p (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hp),
      fun h ↦ h2 (htop 1 h)⟩
  have hown : ∀ line, OwnScratch σ' tb off H d' line → OwnScratch σ tb off H d line := fun line h ↦
    h.step hq fun p hp ↦ ownWord_held hth hcw hp
  have hnam : ∀ T pool wp sc, PoolNames σ' tb cell off H d' T pool wp sc → PoolNames σ tb cell off H d T pool wp sc :=
    fun T pool wp sc h ↦ h.step hq (fun _ hp ↦ hp) hS hth
  have hlate : ∀ T tbs p, LateMem σ' T tbs p → LateMem σ T tbs p := fun T tbs p h ↦ by
    rw [lateMem_iff] at h ⊢
    refine h.imp_left fun h ↦ ?_
    unfold LateOwn at h ⊢
    rwa [hq.threads.2]
  refine ⟨fun p hw ↦ ?_, fun b hf ↦ ?_⟩
  · rcases hw with ⟨hn, hp⟩ | ⟨hu, hp | hp | hp | ⟨line, hl, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩
    · exact .inl ⟨fun ⟨T, h⟩ ↦ hn ⟨T, htop T h⟩, hp⟩
    · exact .inr (.inl ⟨hun hu, .inl hp⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inl hp)⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inl hp))⟩)
    · exact .inr (.inl ⟨hun hu, .inr (.inr (.inr ⟨line, hown line hl, hp⟩))⟩)
    · refine .inr (.inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hp.imp (fun hp ↦ ?_) (·.imp_left (hlate T _ p))⟩)
      exact (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 q hx ↦ hs q ((hn.2.2.2.2 q (.inl ⟨h2, .inr (.inl hx)⟩)).1))
          p).mp hp
  · rcases hf with ⟨hu, line, hl, hb⟩ | ⟨T, pool, wp, sc, h2, hn, hb⟩
    · exact .inl ⟨hun hu, line, hown line hl, hb⟩
    · exact .inr ⟨T, pool, wp, sc, h2, hnam _ _ _ _ hn, hb⟩

/-- **The pinned prover's names are stable.** -/
theorem readyVocab_stable : VStable (readyVocab tb cell off σs ms) where
  sets := by
    rintro σ σ' d d' H ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, ho₁, hcw, -⟩, ⟨t, -, hH₂, ho₂⟩, -, hH⟩ hla ht - hs - hk hn
    have hm : ∀ p, M p ∨ StatByte tb p → H p := fun p hp ↦ (hH p).mpr (.inl ((hH₁ p).mpr hp))
    have ho : ∀ p, H p → ¬ σ.own p := fun p hp ↦ ((hH p).mp hp).elim (fun h ↦ (ho₁ p h).2.1) fun h ↦ (ho₂ p h).2.1
    obtain ⟨h1, h2⟩ := execSets_quiet hr hcw hm (quiet_back hla ht hs ho hk hn)
    exact ⟨fun p hw ↦ hw.imp (h1 p) fun ⟨hc, hp⟩ ↦ ⟨hc.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact (hs _ ((hH _).mpr (.inr ((hH₂ _).mpr (.inl (inRange_add (by show 656 + i < 664; omega))))))).symm, hp⟩, h2⟩

#guard_axioms readyVocab_stable

end

end

end ProverAsm.Contract.Prove.EntryImage
