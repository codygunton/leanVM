module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EndWords
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsCuts

/-!
# `merge`'s seeds check in `segments::run` (x86-64): the facts at its start

At `2462` (`cSeedsIn`) the merge of output `j` passed its first two checks (`segments.rs:372-373`):
the steps within `MAX_STEPS` and `start_of(r) == pred.start(b)`; `start_of`'s block `B` is freed.

- `HeadOk`: those two checks, on the model: of any merge of the segments' runs up to `j` (it is
  one: `RunSegs.det`), so its producer needs no witness of `HeadB`'s; `headOk_of` from one;
- `SeedsP`: `HeadB` with `end`'s block `ab` only, filled (`AEnd`), and `HeadOk`. Producer: the exits
  of `wBcmp` (`Merge.BcmpStep`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState maxSteps)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segMachine runStart)

open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- **The merge of output `j` passed its first two checks**: with the segments run (`gs`, the
shared state `s'`) and the first `j` merged into `w`, segment `j` (`g`) keeps the steps within
`maxSteps` and stops where `b = bounds[j + 1]` starts. -/
@[expose] def HeadOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat)
    (yp : WalkState GPow) : Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w →
    w.2.1.steps + g.1.steps ≤ maxSteps ∧ runStart g.1 = p.start (bnd n c.threads j)

/-- **`HeadOk` from one merge** (`HeadB.model`'s): the segments' runs are unique
(`RunSegs.det`). -/
theorem headOk_of [Kraken.Labels] {c : Ctx} {p : Prediction Arg} {n j : Nat} {yp : WalkState GPow}
    {s' : WalkState GPow} {gs : List SegOut} {w : WalkState GPow} {g : SegOut}
    (hrs : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hg : gs[j]? = some g)
    (hm : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
      s' (gs.take j) = some w)
    (h1 : w.2.1.steps + g.1.steps ≤ maxSteps) (h2 : runStart g.1 = p.start (bnd n c.threads j)) :
    HeadOk c p n j yp := by
  intro s2 gs2 w2 g2 hrs2 hg2 hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  obtain rfl := Option.some.inj (hm.symm.trans hm2)
  exact ⟨h1, h2⟩

/-- **At `cSeedsIn`** (`2462`): `b = bounds[j + 1]` (ghost `50`); the direction flag clear; the
first two checks passed (`HeadOk`); output `j` (ghost `45`) at the frame's word `176`; `HeadB` with
`end`'s block `ab` filled (`AEnd`), `start_of`'s freed; the workers' lines off the blocks; `end`'s `fp`
and `next_free` in the frame (`EndW`); `ab`'s bytes read by neither environment nor the kit. -/
@[expose] def SeedsP [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 (bnd n c.threads j) ∧ m.df = false ∧ HeadOk c p n j yp ∧
    WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧
    ∃ (σ' : RtState) (ab : List Region),
      HeadB c s t yp p n j es' bl own ab σ' tb m.dmem ∧ AEnd c p (bnd n c.threads j) ab m.dmem ∧
      LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧ EndW c p (bnd n c.threads j) m.dmem ∧
      ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → XbOff c tb q

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
