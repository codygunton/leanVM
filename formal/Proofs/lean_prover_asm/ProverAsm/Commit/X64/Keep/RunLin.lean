module

public import ProverAsm.Commit.X64.Keep.RunStable
public import ProverAsm.Contract.Commit.MerklePublishLin
import ProverAsm.Heavy

/-!
# The model with the opener is linearizable, and its claims stay ready

The proof of the dispatch asks two facts of the claims' steps: `Linearizable`, for the memory at the end, and
`ReadySteps`, for `CodeSteps.safe`. The steps of the model with the opener (`runLab`) are those of the published model
with two marks for the open call. So both facts come from the published model's.

- `runSteps_model`: one claim's steps, the flag of the open call dropped.
- `Linearizable.run`, `ReadySteps.run`: the two facts.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {first : Nat}

/-- **One claim's steps with the opener are the published model's**, the flag dropped. -/
theorem runSteps_model (l : List RunStep) : ∀ x : DataMem × RLoc,
    ((runSteps (l.map (RunStep.fn p)) x).1, (runSteps (l.map (RunStep.fn p)) x).2.1) =
      runSteps (l.filterMap RunStep.model) (x.1, x.2.1) := by
  induction l with
  | nil =>
    intro x
    rw [List.map_nil, List.filterMap_nil]
    rfl
  | cons y l ih =>
    intro x
    rw [List.map_cons, runSteps_cons, ih (RunStep.fn p y x)]
    cases y with
    | run f =>
      have e : ((RunStep.fn p (.run f) x).1, (RunStep.fn p (.run f) x).2.1) = f (x.1, x.2.1) := rfl
      rw [e, List.filterMap_cons_some (f := RunStep.model) (a := .run f) (b := f) rfl, runSteps_cons]
    | publishes f =>
      have e : ((RunStep.fn p (.publishes f) x).1, (RunStep.fn p (.publishes f) x).2.1) = f (x.1, x.2.1) := rfl
      rw [e, List.filterMap_cons_some (f := RunStep.model) (a := .publishes f) (b := f) rfl, runSteps_cons]
    | opens =>
      have e : ((RunStep.fn p .opens x).1, (RunStep.fn p .opens x).2.1) = (x.1, x.2.1) := by
        unfold RunStep.fn
        dsimp only
        split <;> rfl
      rw [e, List.filterMap_cons_none (f := RunStep.model) (a := .opens) rfl]

/-- **`Linearizable` for the model with the opener**, from the published model's. -/
theorem _root_.ProverAsm.Runtime.Linearizable.run {Pre : DataMem → Prop} {Same : DataMem → DataMem → Prop}
    {eff : Claim → DataMem → DataMem} {T : Nat}
    (h : Linearizable Pre Same (pSteps cx p base uptr N cut Arena fa first) MerkleInst.l0 eff T) :
    Linearizable Pre Same (fun c ↦ (runLabels cx p base uptr N cut Arena fa first c).map (RunStep.fn p)) runL0 eff
      T := by
  refine ⟨fun c d ↦ ?_, fun c n cs ht ι hι d hd ↦ ?_⟩
  · have e := congrArg Prod.fst (runSteps_model (p := p) (runLabels cx p base uptr N cut Arena fa first c)
      (d, runL0 c))
    rw [runLabels_model] at e
    exact e.trans (h.1 c d)
  · obtain ⟨ι', h1, e⟩ := ranTo_drop ⟨ι, hι, rfl⟩
    obtain ⟨π, hπ, hs⟩ := h.2 c n cs ht ι' h1 d hd
    refine ⟨π, hπ, ?_⟩
    have e1 : (runSteps ι (d, runL0)).1 = (runSteps ι' (d, MerkleInst.l0)).1 := (congrArg Prod.fst e :)
    rw [e1]
    exact hs

/-- **`ReadySteps` for the model with the opener**, from the published model's. -/
theorem _root_.ProverAsm.Runtime.ReadySteps.run {Pre Inv : DataMem → Prop} {Ready : Claim → DataMem → Prop} {n : Nat}
    (h : ReadySteps Pre Inv MerkleInst.l0 Ready (pSteps cx p base uptr N cut Arena fa first) n) :
    ReadySteps Pre Inv runL0 Ready (fun c ↦ (runLabels cx p base uptr N cut Arena fa first c).map (RunStep.fn p))
      n := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := h
  refine ⟨fun s ↦ Q (dropRun s), fun d hd ↦ h1 d hd, fun s hs ↦ h2 _ hs, fun c hc g hg s hs ↦ ?_,
    fun c c' hc hc' hap g hg s hs hr ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    rcases runLabel_drop (s := s) hx with e | ⟨f, hf, e⟩
    · show Q (dropRun _)
      rw [e]
      exact hs
    · show Q (dropRun _)
      rw [e]
      exact h3 c hc f hf _ hs
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    rcases runLabel_drop (s := s) hx with e | ⟨f, hf, e⟩
    · have e1 : (liftStep c' (RunStep.fn p x) s).1 = s.1 := (congrArg Prod.fst e :)
      rw [e1]
      exact hr
    · have e1 : (liftStep c' (RunStep.fn p x) s).1 = (liftStep c' f (dropRun s)).1 := (congrArg Prod.fst e :)
      rw [e1]
      exact h4 c c' hc hc' hap f hf _ hs hr

end

end

#guard_axioms runSteps_model
#guard_axioms ProverAsm.Runtime.Linearizable.run
#guard_axioms ProverAsm.Runtime.ReadySteps.run

end ProverAsm.Commit.X64.Keep
