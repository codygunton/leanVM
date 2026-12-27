module

public import ProverAsm.Commit.X64.Keep.RunStable
public import ProverAsm.Commit.X64.Keep.PubAt
import ProverAsm.Heavy

/-!
# The segments of a sink call with the initializer's call split

In the model with the opener the allocation of the flags is two steps of a block: the begin of the call, and the
allocation at its end (`runLabels`). This module cuts the steps of a block into segments.

- `rSegs`: five segments up to the claim: the load, the second load, the begin, the closure up to `calloc`, the
  end. Then the segments of the published model from its claim on (`pSegs`, from segment `1`).
- `runSegs`: these as functions of the state. `runSegs_flat`, `runSegs_split`: the fields `flat` and `split` of
  `SinkCodeStepsOnce`.
- `runSegs_late`: segment `b + 5` is segment `b + 1` of the published model. `runRun_drop`: its run, with the flag
  of the open call dropped, is the published model's run, and no flag changes.
- `otherStep_drop`: another claim's steps, the flags dropped, are steps of the published model. `runSegs_sub`: a
  segment's steps are the claim's.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (Arena : BitVec 64 → Prop)
  (fa : DataMem → BitVec 64) (first0 : Nat)

/-- The steps of block `i`. -/
noncomputable def rBsteps (c : Claim) (i : Nat) : List RunStep :=
  .opens :: .publishes (pstep cx p Arena fa (first0 + i)) ::
    List.replicate 131 (.run (cstep cx p base uptr N cut Arena fa c (first0 + i)))

/-- **The segments of block `i`'s call.** -/
noncomputable def rSegs (c : Claim) (i : Nat) : List (List RunStep) :=
  [] :: [] :: [.opens] :: [] :: [.publishes (pstep cx p Arena fa (first0 + i))] ::
    (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).map (·.map RunStep.run)

theorem rSegs_flat (c : Claim) (i : Nat) :
    (rSegs cx p base uptr N cut Arena fa first0 c i).flatten = rBsteps cx p base uptr N cut Arena fa first0 c i := by
  have h : ((mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).map (·.map RunStep.run)).flatten =
      List.replicate 131 (.run (cstep cx p base uptr N cut Arena fa c (first0 + i))) := by
    rw [← List.map_flatten, mFlat]
    exact List.map_replicate
  unfold rSegs rBsteps
  rw [List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_cons, h]
  rfl

theorem runLabels_split (c : Claim) : runLabels cx p base uptr N cut Arena fa first0 c =
    (List.range' c.start (c.stop - c.start)).flatMap (rBsteps cx p base uptr N cut Arena fa first0 c) := rfl

/-- The steps of block `i`, as functions of the state. -/
noncomputable def runBsteps (c : Claim) (i : Nat) : List (DataMem × RLoc → DataMem × RLoc) :=
  (rBsteps cx p base uptr N cut Arena fa first0 c i).map (RunStep.fn p)

/-- The segments of block `i`'s call, as functions of the state. -/
noncomputable def runSegs (c : Claim) (i : Nat) : List (List (DataMem × RLoc → DataMem × RLoc)) :=
  (rSegs cx p base uptr N cut Arena fa first0 c i).map (·.map (RunStep.fn p))

/-- **The field `flat`.** -/
theorem runSegs_flat (c : Claim) (i : Nat) :
    (runSegs cx p base uptr N cut Arena fa first0 c i).flatten =
      runBsteps cx p base uptr N cut Arena fa first0 c i := by
  unfold runSegs runBsteps
  rw [← List.map_flatten, rSegs_flat]

/-- **The field `split`.** -/
theorem runSegs_split (c : Claim) : (runLabels cx p base uptr N cut Arena fa first0 c).map (RunStep.fn p) =
    (List.range' c.start (c.stop - c.start)).flatMap (runBsteps cx p base uptr N cut Arena fa first0 c) := by
  rw [runLabels_split, List.map_flatMap]
  rfl

/-- A call has 71 segments. -/
theorem runSegs_length (c : Claim) (i : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).length = 71 := by
  have h := pSegs_length_eq cx p base uptr N cut Arena fa first0 c i
  have e := pSegs_length cx p base uptr N cut Arena fa first0 c i
  unfold runSegs rSegs
  simp only [List.length_map, List.length_cons]
  omega

theorem runSegs_zero (c : Claim) (i : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).getD 0 [] = [] := rfl

theorem runSegs_one (c : Claim) (i : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).getD 1 [] = [] := rfl

theorem runSegs_two (c : Claim) (i : Nat) :
    (runSegs cx p base uptr N cut Arena fa first0 c i).getD 2 [] = [RunStep.fn p .opens] := rfl

theorem runSegs_three (c : Claim) (i : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).getD 3 [] = [] := rfl

theorem runSegs_four (c : Claim) (i : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).getD 4 [] =
    [RunStep.fn p (.publishes (pstep cx p Arena fa (first0 + i)))] := rfl

/-- **From the claim on the segments are the published model's.** -/
theorem runSegs_late (c : Claim) (i b : Nat) : (runSegs cx p base uptr N cut Arena fa first0 c i).getD (b + 5) [] =
    ((pSegs cx p base uptr N cut Arena fa first0 c i).getD (b + 1) []).map fun f ↦ RunStep.fn p (.run f) := by
  rw [pSegs_succ]
  show (((mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).map (·.map RunStep.run)).map
    (·.map (RunStep.fn p))).getD b [] = _
  rw [List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i)[b]? with
  | none => rfl
  | some l => exact List.map_map

end

section
variable {p : BitVec 64} {c : Claim}

/-- **A run of the published model's steps in the model with the opener**: the flags dropped it is the published
model's, and no flag changes. -/
theorem runRun_drop (l : List (DataMem × MLoc → DataMem × MLoc)) : ∀ s : DataMem × (Claim → RLoc),
    dropRun (runSteps ((l.map fun f ↦ RunStep.fn p (.run f)).map (liftStep c)) s) =
        runSteps (l.map (liftStep c)) (dropRun s) ∧
      ∀ c', Opens (runSteps ((l.map fun f ↦ RunStep.fn p (.run f)).map (liftStep c)) s) c' ↔ Opens s c' := by
  induction l with
  | nil => exact fun s ↦ ⟨rfl, fun _ ↦ Iff.rfl⟩
  | cons f l ih =>
    intro s
    obtain ⟨h1, h2⟩ := ih (liftStep c (RunStep.fn p (.run f)) s)
    refine ⟨h1.trans (congrArg (runSteps (l.map (liftStep c))) (dropRun_run f)), fun c' ↦ (h2 c').trans ?_⟩
    unfold Opens liftStep
    by_cases e : c' = c
    · simp only [e, ↓reduceIte, RunStep.fn]
    · simp only [e, ↓reduceIte]

end

/-- **Another claim's steps, the flags dropped**, are steps of the published model. -/
theorem otherStep_drop [Host] {cx : Ctx} {σ0 : RtState} {T : Nat} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
    {pin : JPins} {a : BitVec 64} {w n : Nat} {c : Claim} {s s' : DataMem × (Claim → RLoc)}
    (h : OtherSteps T n (runLab cx σ0 T sc lanes m0 pin a w) c s s') :
    OtherSteps T n (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w)) c (dropRun s)
      (dropRun s') := by
  rcases h with rfl | ⟨c', l, h1, h2, hl, rfl⟩
  · exact .inl rfl
  have key : ∀ (l : List (DataMem × RLoc → DataMem × RLoc)) (s : DataMem × (Claim → RLoc)),
      (∀ g ∈ l, g ∈ runLab cx σ0 T sc lanes m0 pin a w c') →
        ∃ l' : List (DataMem × MLoc → DataMem × MLoc),
        (∀ f ∈ l', f ∈ pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c') ∧
          dropRun (runSteps (l.map (liftStep c')) s) = runSteps (l'.map (liftStep c')) (dropRun s) := by
    intro l
    induction l with
    | nil => exact fun s _ ↦ ⟨[], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
    | cons g l ih =>
      intro s hl
      obtain ⟨l', h3, h4⟩ := ih (liftStep c' g s) fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg')
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hl g List.mem_cons_self)
      rcases runLabel_drop (s := s) hx with e | ⟨f, hf, e⟩
      · exact ⟨l', h3, h4.trans (congrArg (runSteps (l'.map (liftStep c'))) e)⟩
      · refine ⟨f :: l', fun f' hf' ↦ ?_, h4.trans (congrArg (runSteps (l'.map (liftStep c'))) e)⟩
        rcases List.mem_cons.mp hf' with rfl | hf'
        · exact hf
        · exact h3 f' hf'
  obtain ⟨l', h3, h4⟩ := key l s hl
  exact .inr ⟨c', l', h1, h2, h3, h4⟩

/-- **A segment's steps are the claim's.** -/
theorem runSegs_sub {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
    {fa : DataMem → BitVec 64} {first0 : Nat} {c : Claim} {i b : Nat} (hlo : c.start ≤ i) (hhi : i < c.stop)
    {f : DataMem × RLoc → DataMem × RLoc}
    (hf : f ∈ (runSegs cx p base uptr N cut Arena fa first0 c i).getD b []) :
    f ∈ (runLabels cx p base uptr N cut Arena fa first0 c).map (RunStep.fn p) := by
  rw [runSegs_split cx p base uptr N cut Arena fa first0 c]
  refine List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, ?_⟩
  rw [← runSegs_flat cx p base uptr N cut Arena fa first0 c i]
  exact mem_flatten_getD hf

end

#guard_axioms rSegs_flat
#guard_axioms runSegs_split
#guard_axioms runSegs_late
#guard_axioms runRun_drop
#guard_axioms otherStep_drop

end ProverAsm.Commit.X64.Keep
