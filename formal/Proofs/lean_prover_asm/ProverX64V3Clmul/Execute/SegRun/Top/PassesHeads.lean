module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
import ProverAsm.Model.Segments.LoopsDet
import ProverAsm.Heavy

/-!
# With no stop, the path has each pass of the model's run (x86-64)

`PassesOn` lists passes, each with the model's walk and body. Here: a list with no stop leaves none out. **`HeadsOn.pass`**: for each `n` where the model's run from `c.x0` has its pass `n` at the
state `s` (`PassHead`), a state of the path is at the loop's head for `s`. The order of these heads is that of the list.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk body body_det execDriver execInterp segMachine)
open ProverX64V3Clmul.DispKit (namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open scoped List

public section

/-- A later pass of the model's run is a pass of the run from the second head. -/
theorem PassHead.front {plan : Plan} {threads : Nat} {x0 z : WalkState GPow} {n : Nat} (h : PassHead plan threads x0 (n + 1) z) :
    ∃ y w, Walk (execInterp plan) .first x0 (.ok (true, y)) ∧ body (execDriver plan) (segMachine plan) threads y (.cont w) ∧ PassHead plan threads w n z := by
  induction n generalizing z with
  | zero =>
    cases h with
    | next before walk pass =>
      cases before
      exact ⟨_, _, walk, pass, .first⟩
  | succ n ih =>
    cases h with
    | next before walk pass =>
      obtain ⟨y, w, h1, h2, h3⟩ := ih before
      exact ⟨y, w, h1, h2, .next h3 walk pass⟩

variable [Host] {off : Nat} {End : List MachineState → Prop} {L D : List MachineState} {c c' : Ctx} {s z : WalkState GPow} {n k : Nat}

/-- The call that goes on after a dispatch has the same plan and threads. -/
theorem GoesOn.same (h : GoesOn c off c') : c'.plan = c.plan ∧ c'.threads = c.threads := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **Each pass of the model's run from `s` is on the path**, where the list of passes from the head `st` has no stop. -/
theorem PassesOn.pass {ws : Bool} (h : PassesOn namedLeg ws (fun _ ↦ False) off End L k c s D) {st : MachineState} (hst : st ∈ L) (hf : Face44 c s st) (hn : PassHead c.plan c.threads s n z) :
    ∃ c' st', st' ∈ L ∧ Face44 c' z st' := by
  have mem : ∀ {D : List MachineState} {q : MachineState}, D ++ [q] <+ L → q ∈ L := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  induction k generalizing c s D n st with
  | zero => exact h.elim
  | succ k ih =>
    match n, hn with
    | 0, .first => exact ⟨c, st, hst, hf⟩
    | n + 1, hn =>
      obtain ⟨y, w, h1, h2, h3⟩ := hn.front
      obtain ⟨D', q, hq, h⟩ := PassStep.exit h
      rcases h with (h | ⟨h, -⟩ | ⟨y', w', a1, a2, a3, a4⟩) | ⟨t, yp, p, m, -, j, -, h⟩
      · exact h.elim
      · exact absurd h2 (h.last _ _ h1)
      · cases Walk.det h1 a1
        cases body_det h2 (⟨_, a2, rfl⟩ : body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w'))
        exact ih a4 (mem hq) a3 h3
      rcases h with h | ⟨c', a1, -, f, -, h⟩
      · exact h.elim
      obtain ⟨e1, e2⟩ := a1.same
      rcases h with h | ⟨-, h, -⟩ | ⟨-, st', hh, h | ⟨w', d1, d2, d3, d4⟩⟩
      · exact h.elim
      · rw [LastPass, e1, e2] at h
        exact absurd h2 (h _ _ h1)
      · exact h.elim
      · have d1' := d1
        have d2' := d2
        rw [e1] at d1' d2'
        rw [e2] at d2'
        cases Walk.det h1 d1'
        cases body_det h2 d2'
        rw [← e1, ← e2] at h3
        exact ih d4 (mem hh) d3 h3

/-- **Each pass of the model's run is on the path**, where the list of passes has no stop. -/
theorem HeadsOnOf.pass {ws : Bool} (h : HeadsOnOf namedLeg ws (fun _ ↦ False) off End L c D) (hn : PassHead c.plan c.threads c.x0 n z) : ∃ c' st', st' ∈ L ∧ Face44 c' z st' := by
  obtain ⟨st, h1, h2, _, h3⟩ := h
  exact h3.pass (h1.subset (List.mem_append_right _ (List.mem_singleton_self _))) h2 hn

/-- **Each pass of the model's run is on the path**, where the list of passes has no stop. -/
theorem HeadsOn.pass (h : HeadsOn (fun _ ↦ False) off End L c D) (hn : PassHead c.plan c.threads c.x0 n z) : ∃ c' st', st' ∈ L ∧ Face44 c' z st' := HeadsOnOf.pass h hn

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsOn.pass
