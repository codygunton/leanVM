module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassesHeads
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinRan
import ProverAsm.Model.Segments.LoopsDet
import ProverAsm.Model.Segments.PrepDet
import ProverAsm.Heavy

/-!
# At the join of each dispatch, each output holds the model's segment (x86-64)

- **`JoinedCut.events`**: a join of any pass (`JoinedCut`) is one where output `i` holds the model's segment `i` with its events (`EventsJoined`);
- `JoinsOn`: for each pass of the model's run that has a dispatch, the first or a later one, the path has its launch and then its join, with these outputs;
- **`HeadsOnOf.joins`**: a path with all passes and no stop has `JoinsOn`.

The clause on the outputs is for a dispatch whose segments all run in the model. Not said: that no other state on the path is at a launch or a join.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk prep prep_det body body_det reach execDriver execInterp segMachine)
open ProverX64V3Clmul.DispKit (namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open scoped List

/-- **Each dispatch of the call `c` is on the path `L`**: for each pass of the model's run, from its state `s`, whose first walk stops at `t` and which then has the dispatch of `p` with `n` entries from
`v`: the launch `q` in a call `c₁`, and after it the join `j` in the call `c₂` that goes on, where output `i` holds the model's segment `i` (`EventsJoined`). -/
@[expose] public def JoinsOn [Host] (off : Nat) (L : List MachineState) (c : Ctx) : Prop :=
  ∀ (k : Nat) (s t v : WalkState GPow) (p : Prediction Arg) (n : Nat), PassHead c.plan c.threads c.x0 k s → Walk (execInterp c.plan) .first s (.ok (true, t)) →
    prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v) →
    ∃ (q j : MachineState) (c₁ c₂ : Ctx) (yp : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (ob : BitVec 64), [q, j] <+ L ∧ yp = (execDriver c.plan).prepare v (reach p n) ∧
      c₂.plan = c.plan ∧ c₂.threads = c.threads ∧ AtLaunch c₁ s t yp p n q ∧ GoesOn c₁ off c₂ ∧ EventsJoined c₂ s t yp p n es ob j

public section

variable [Host] {off : Nat} {End : List MachineState → Prop} {L D : List MachineState} {c : Ctx} {s z t v yp : WalkState GPow} {p : Prediction Arg} {n m k : Nat} {st : MachineState}

/-- **At the join of any pass each output holds the model's segment.** The merge's cut has the segments' results at its outputs' array, which is the one at the frame's word 536. -/
theorem JoinedCut.events (h : JoinedCut c s t yp p n st) : ∃ es ob, EventsJoined c s t yp p n es ob st := by
  obtain ⟨es, bl, own, σ, tb, ob, hA, hsi, hls, hob, -⟩ := h
  obtain ⟨ob', pg, obl, hS, hK, -⟩ := hA.outs
  obtain rfl : ob' = ob := BitVec.eq_of_toNat_eq (hK.keep.outVec.2.2.symm.trans hob.2)
  exact ⟨es, _, bl, own, σ, tb, hA, hsi, hls, hob, ⟨pg, obl, hS⟩, fun _ _ hr ↦ Prep.ran_slots hA hS hr⟩

/-- A launch has the model's dispatch of its pass. -/
theorem AtLaunch.model {t' v : WalkState GPow} {p' : Prediction Arg} {n' : Nat} (h : AtLaunch c s t' yp p' n' st) (hw : Walk (execInterp c.plan) .first s (.ok (true, t)))
    (hp : prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) : t' = t ∧ p' = p ∧ n' = n ∧ yp = (execDriver c.plan).prepare v (reach p n) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, -⟩ := h
  obtain ⟨v', hv, rfl⟩ := hL.pass
  cases Walk.det hw hv.walk
  cases prep_det hp hv.prep
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `JoinsOn` for one dispatch of the model's run from `s`, where the list of passes from there has no stop. -/
theorem PassesOn.join {ws : Bool} (h : PassesOn namedLeg ws (fun _ ↦ False) off End L k c s D) (hn : PassHead c.plan c.threads s m z) (hw : Walk (execInterp c.plan) .first z (.ok (true, t)))
    (hp : prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) :
    ∃ (q j : MachineState) (c₁ c₂ : Ctx) (yp : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (ob : BitVec 64), [q, j] <+ L ∧ yp = (execDriver c.plan).prepare v (reach p n) ∧
      c₂.plan = c.plan ∧ c₂.threads = c.threads ∧ AtLaunch c₁ z t yp p n q ∧ GoesOn c₁ off c₂ ∧ EventsJoined c₂ z t yp p n es ob j := by
  induction k generalizing c s D m with
  | zero => exact h.elim
  | succ k ih =>
    obtain ⟨D', q, -, h⟩ := PassStep.exit h
    cases m with
    | zero =>
      cases hn
      -- this pass has the dispatch, so it is not over before it
      rcases h with (h | ⟨h, -⟩ | ⟨y, w, a1, a2, -⟩) | ⟨t', yp, p', n', a0, j, hj, h | ⟨c', a1, a2, -⟩⟩
      · exact h.elim
      · exact absurd hp (h.ready _ _ _ _ hw)
      · cases Walk.det hw a1
        cases prep_det hp a2
      · exact h.elim
      · obtain ⟨rfl, rfl, rfl, e⟩ := a0.model hw hp
        obtain ⟨es, ob, hE⟩ := a2.events
        have hqj : D' ++ ([q] ++ [j]) <+ L := List.append_assoc D' [q] [j] ▸ hj
        exact ⟨q, j, c, c', yp, es, ob, (List.sublist_append_right _ _).trans hqj, e, a1.same.1, a1.same.2, a0, a1, hE⟩
    | succ m =>
      obtain ⟨y, w, h1, h2, h3⟩ := hn.front
      rcases h with (h | ⟨h, -⟩ | ⟨y', w', a1, a2, -, a4⟩) | ⟨_, _, _, _, -, _, -, h | ⟨c', a1, -, _, -, h⟩⟩
      · exact h.elim
      · exact absurd h2 (h.last _ _ h1)
      · cases Walk.det h1 a1
        cases body_det h2 (⟨_, a2, rfl⟩ : body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w'))
        exact ih a4 h3 hw hp
      · exact h.elim
      obtain ⟨e1, e2⟩ := a1.same
      rcases h with h | ⟨-, h, -⟩ | ⟨-, _, -, h | ⟨w', d1, d2, -, d4⟩⟩
      · exact h.elim
      · rw [LastPass, e1, e2] at h
        exact absurd h2 (h _ _ h1)
      · exact h.elim
      · -- the call `c'` that goes on has the same plan and threads
        rw [e1] at d1 d2
        rw [e2] at d2
        cases Walk.det h1 d1
        cases body_det h2 d2
        obtain ⟨q', j, c₁, c₂, yp, es, ob, g1, g2, g3, g4, g5⟩ := ih d4 (by rw [e1, e2]; exact h3) (by rw [e1]; exact hw) (by rw [e1, e2]; exact hp)
        exact ⟨q', j, c₁, c₂, yp, es, ob, g1, by rw [g2, e1], g3.trans e1, g4.trans e2, g5⟩

/-- **Each dispatch of the model's run is on the path, and at its join each output holds the model's segment**, where the list of passes has no stop. -/
theorem HeadsOnOf.joins {ws : Bool} (h : HeadsOnOf namedLeg ws (fun _ ↦ False) off End L c D) : JoinsOn off L c := fun _ _ _ _ _ _ hn hw hp ↦ by
  obtain ⟨_, -, -, _, h⟩ := h
  exact h.join hn hw hp

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.JoinedCut.events
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsOnOf.joins
