module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModelDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsPDef

/-!
# Part of `HeldModel` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldModel`:
`DeltaOk`, `mergeChecks_of`, `deltaOk_of_model`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine memCell inRange)

@[expose] public section

/-- **The fifth check passed for output `j`.** -/
def DeltaOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat) (yp : WalkState GPow) :
    Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    ∀ k ∈ g.2.1.overlayKeys, inRange (heldOf g (lastOf j gs.length)) k = false →
      ∀ o, g.2.1.overlay k = some o → o.init ≤ (memCell w.1 k).count

end

public section

section

variable [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {n j : Nat} {yp s' w : WalkState GPow}
  {gs : List SegOut} {g : SegOut}

/-- **`DeltaOk` from one merge.** -/
theorem deltaOk_of_model
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (h : ∀ k ∈ g.2.1.overlayKeys, inRange (heldOf g (lastOf j gs.length)) k = false →
      ∀ o, g.2.1.overlay k = some o → o.init ≤ (memCell w.1 k).count) : DeltaOk c p n j yp := by
  intro s2 gs2 w2 g2 hrs2 hg2 hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  obtain rfl := Option.some.inj (hmg.symm.trans hm2)
  exact h

/-- **The merge's checks**, each passed. -/
theorem mergeChecks_of (h1 : HeadOk c p n j yp) (h2 : SeedsOk c p n j yp) (h3 : HeldOk c p n j yp)
    (h4 : DeltaOk c p n j yp)
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hmg : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w) :
    MergeChecks w g p (bnd n c.threads j) (lastOf j gs.length) := by
  obtain ⟨a1, a2⟩ := h1 s' gs w g hrs hg hmg
  refine ⟨?_, ?_, List.all_eq_true.mpr fun k hk ↦ ?_⟩
  · rintro (h | h | h)
    · exact absurd h (Nat.not_lt.mpr a1)
    · exact h a2
    · obtain ⟨x, hx, hne⟩ := List.any_eq_true.mp h
      exact bne_iff_ne.mp hne (h2 s' gs w g hrs hg hmg x hx)
  · cases hl : lastOf j gs.length with
    | true => rfl
    | false =>
      refine Bool.eq_false_iff.mpr fun h ↦ ?_
      obtain ⟨k, hk, hne⟩ := List.any_eq_true.mp h
      exact bne_iff_ne.mp hne (h3 s' gs g hrs hg hl k hk)
  · cases hi : inRange (heldOf g (lastOf j gs.length)) k with
    | true => exact Bool.or_eq_true_iff.mpr (.inl hi)
    | false =>
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      cases ho : g.2.1.overlay k with
      | none => rfl
      | some o => exact Nat.ble_eq.mpr (h4 s' gs w g hrs hg hmg k hk hi o ho)

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
