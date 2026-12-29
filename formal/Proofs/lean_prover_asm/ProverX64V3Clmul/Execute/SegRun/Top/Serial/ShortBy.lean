module

public import ProverAsm.Model.Segments.PassSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Model
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.TwoMod

/-!
# The streams' lengths at the head of `segments::run`'s loop (x86-64)

`ShortBy x`: no stream of `x` has more than `2 ^ 47` entries. `predict` multiplies a stream's length by a stride of at most `2 ^ 16` in a word (1086), so a
longer stream could pass the test of the model's `fits` by a product that wraps.

- `ShortBy.pass`: a pass that comes back to the loop's head keeps it, by `continue` or by a merged dispatch, as no step changes a stream's entries;
- `ShortBy.short`: what the tests before a dispatch take.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments

@[expose] public section

/-- **No stream has more than `2 ^ 47` entries.** -/
def ShortBy (x : WalkState GPow) : Prop := ∀ mk, streamLen x mk ≤ 2 ^ 47

end

public section

variable {plan : Plan} {threads : Nat} {s y w : WalkState GPow}

theorem ShortBy.congr (h : y.2.1.entries = s.2.1.entries) (hs : ShortBy s) : ShortBy y :=
  fun mk ↦ (streamLen_congr h mk).le.trans (hs mk)

/-- **A serial piece keeps it.** -/
theorem ShortBy.reaches (h : Reaches (execInterp plan) s y) (hs : ShortBy s) : ShortBy y :=
  hs.congr (reaches_entries h)

/-- **A pass that goes on keeps it.** -/
theorem ShortBy.pass (hw : Walk (execInterp plan) .first s (.ok (true, y)))
    (hb : body (execDriver plan) (segMachine plan) threads y (.cont w)) (hs : ShortBy s) : ShortBy w := by
  have hy := hs.reaches hw.reaches
  obtain ⟨q, hq, ho⟩ := hb
  match q, hq, ho with
  | .exit _, hq, ho =>
    subst ho
    exact hy.reaches (prep_serial hq)
  | .ready p n v, hq, ho =>
    obtain ⟨d, hd, ho⟩ := ho
    match d, hd, ho with
    | some w', hd, ho =>
      cases ho
      obtain ⟨u, -, h1, h2, -⟩ := prep_ready hq
      exact (hy.reaches (h1.trans h2)).congr (Leave.dispatch_keep hd).2

/-- **What the tests before a dispatch take.** -/
theorem ShortBy.short [Kraken.Labels] {c : Ctx} (hs : ShortBy s) : Short c s :=
  fun _ mk hw _ ↦ hs.reaches hw.reaches mk

end

#guard_axioms ShortBy.pass
#guard_axioms ShortBy.short

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
