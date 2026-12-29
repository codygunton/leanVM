module

public import ProverAsm.Model.Segments.E3Facts

/-!
# The tests before a dispatch give what the merge's claim takes

`ready_of_prep`: `DispatchReady` from `prep`. `dispatchSoundRel_of_step`: the merge's claim (`DispatchSoundRel`) from the step of the merge's invariant.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan GPowTable LawfulGPowTable StRelG MemRel Arms)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [LawfulGPowTable T]

omit [SharedGPowTable T] in
/-- **The tests before a dispatch give what the merge's claim takes from them.** -/
theorem ready_of_prep {plan : Plan} {threads : Nat} {s v : WalkState T} {p : Prediction Arg} {n : Nat} (h : prep (execDriver plan) threads s (.ready p n v)) :
    DispatchReady plan threads p n v := by
  obtain ⟨u, heap0, hsu, -, hat2, hq, h1, h2, h3⟩ := prep_ready h
  refine ⟨⟨_, heap0, ?_, hq⟩, h1, h2, h3, prep_args h, prep_args_nodup h, prep_cursors h, prep_pc h⟩
  rw [hat2]
  exact Reaches.nextFree_le (Execute.arms T) hsu

/-- **The merge's claim from the invariant's step**: where each merge from a dispatch start
related to a statement's state keeps the invariant while the serial run goes through the
segment's iterations, a merged dispatch is sound. -/
theorem dispatchSoundRel_of_step {names : Array String} {C : Exec.Ctx} {plan : Plan}
    {threads : Nat}
    (step : ∀ v p n gs c m t g m' σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      MergeInvG plan threads v p n gs c m t → gs[c]? = some g →
      segMerge m g p (bound n (segmentCount n threads) (c + 1))
        (Nat.beq (c + 1) (segmentCount n threads)) = some m' →
      ∃ t', Walk (execDriver (T := T) plan).toInterp (p.stop (bound n (segmentCount n threads) (c + 1))) t
        (.ok (true, t')) ∧ MergeInvG plan threads v p n gs (c + 1) m' t') :
    DispatchSoundRel names C plan (segMachine (T := T) plan) threads := by
  have hs := dispatchSound_of_merges_of (D := execDriver (T := T) plan) (M := segMachine plan)
    (threads := threads)
    (R := fun v w t ↦ ∀ σ, StRelG names C v.1 v.2.1 σ → v.1.SerialOk →
      WalkRel t w ∧ LawfulGPowTable.Inv w.1.g)
    (fun v ↦ (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk) (MergeInvG plan threads)
    (fun _ _ _ _ _ _ ⟨⟨σ, hσ⟩, hc⟩ hq hr ↦
      ⟨mergeInv_start (ready_of_prep hq) hr fun _ hx ↦ MemRel.linked_of_self hσ.1.mem hx, ⟨σ.mem, hσ.1.mem⟩,
        fun _ _ h ↦ ⟨h, rfl⟩, hσ.2, hc.1, hc.2.1, hc.2.2, le_rfl, prep_pc hq, rfl⟩)
    (fun v p n gs c m t g m' ⟨⟨σ, hσ⟩, hc⟩ ↦ step v p n gs c m t g m' σ hσ hc)
    (fun _ _ _ _ _ _ _ hi σ hσ _ ↦ (mergeInv_fin hi.1).imp_right fun h ↦ h hσ.2)
  intro s p n v w hq hd
  obtain ⟨t, ht, hr⟩ := hs s p n v w hq hd
  by_cases hg : (∃ σ, StRelG names C v.1 v.2.1 σ) ∧ v.1.SerialOk
  · obtain ⟨⟨σ, hσ⟩, hc⟩ := hg
    exact ⟨t, ht, hr ⟨⟨σ, hσ⟩, hc⟩, fun hb ↦ absurd hσ.1.mem.reads hb⟩
  · refine ⟨v, .refl v, fun σ hσ hc ↦ absurd ⟨⟨σ, hσ⟩, hc⟩ hg, fun hb ↦ ?_⟩
    show w.1.unwrittenReads ≠ #[]
    rw [dispatch_reads hd]
    exact hb

end

end ProverAsm.Model.Segments
