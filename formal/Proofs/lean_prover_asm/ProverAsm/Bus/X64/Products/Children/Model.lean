module

public import ProverAsm.Bus.X64.Balance.Stages
public import ProverAsm.Model.Gkr.Products.Walk
public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# The children of a step of two levels: the specification's side

After the rounds of a step of two levels each tree has one row left, its four children. The prover sends the twelve children, tree by tree, and draws two challenges. The next state's values are each tree's
children interpolated at the first challenge and then at the second, and its point is the two challenges and then those of the rounds.

- `kids`, `kidVals`: the twelve children, and the three values.
- `observedAll`: the sponge after some scalars. `sendList_run`: what sending them does.
- `children_run`: from the state after the rounds (`productsAt`) to the state after the step (`gkrAt`).
-/

namespace ProverAsm.Bus.X64.Products.Children

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Statement.Transcript ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Model.Gkr ProverAsm.Contract.Bus

@[expose] public section

/-- The four entries of a row. -/
def row (T : Array E) : List E := [T.getD 0 0, T.getD 1 0, T.getD 2 0, T.getD 3 0]

/-- **The twelve children**, tree by tree. -/
def kids (T : Fin 3 → Array E) : List E := row (T 0) ++ row (T 1) ++ row (T 2)

/-- A tree's value at the challenges `low`, `high`. -/
def kidVal (T : Array E) (low high : E) : E := interp (interp (T.getD 0 0) (T.getD 1 0) low) (interp (T.getD 2 0) (T.getD 3 0) low) high

/-- **The three values** at the challenges `low`, `high`. -/
def kidVals (T : Fin 3 → Array E) (low high : E) : List E := [kidVal (T 0) low high, kidVal (T 1) low high, kidVal (T 2) low high]

/-- The sponge after the scalars `xs`. -/
def observedAll (sp : Sponge) (xs : List E) : Sponge := xs.foldl observed sp

end

public section

theorem observedAll_cons (sp : Sponge) (x : E) (xs : List E) : observedAll sp (x :: xs) = observedAll (observed sp x) xs := rfl

theorem observedAll_append (sp : Sponge) (xs ys : List E) : observedAll sp (xs ++ ys) = observedAll (observedAll sp xs) ys := List.foldl_append

/-- **Sending scalars** binds them in order and appends their bytes. -/
theorem sendList_run : ∀ (xs : List E) (sp : Sponge), transcriptRun (Script.sendList xs) sp = some ((), observedAll sp xs, xs.flatMap E.toBytes)
  | [], _ => rfl
  | x :: xs, sp => by
    rw [Script.sendList, transcriptRun, sendList_run xs]
    rfl

/-- **The state after a step of two levels**, from the state after all its rounds. -/
theorem children_run {g : ProductsArgs} {j r : Nat} {x : RoundState} {sp : Sponge} {bytes : List UInt8} (h : transcriptRun (productsAt g j r) g.ps.sponge = some (x, sp, bytes))
    (hj : leftAt g.D j ≠ 0) (h2 : leftAt g.D j % 2 = 0) (hr : x.s.point.length ≤ r) (h4 : ∀ t, (tbl x.fold t).size = 4) {low high : E} {sp1 sp2 : Sponge}
    (hl : sampled (observedAll sp (kids (tbl x.fold))) = (low, sp1)) (hh : sampled sp1 = (high, sp2)) :
    transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D (j + 1)) g.ps.sponge =
      some (⟨kidVals (tbl x.fold) low high, low :: high :: x.rs⟩, sp2, bytes ++ (kids (tbl x.fold)).flatMap E.toBytes) := by
  have hs : stepHeight (leftAt g.D j) = 2 := by unfold stepHeight; rw [ite_eq_right (by omega)]
  have e : gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D (j + 1) = (productsAt g j r).bind (stepRest 2 r) := by
    rw [gkrAt, productsAt, gkrRoundsAt, script_bind_assoc]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [gkrNext, ite_eq_right hj, step_split _ _ _ _ r, hs]
  have t : ∀ u, (tbl x.fold u).toList = row (tbl x.fold u) := fun u ↦ toList_four (h4 u)
  have t0 : x.fold.t₀.toList = row (tbl x.fold 0) := t 0
  have t1 : x.fold.t₁.toList = row (tbl x.fold 1) := t 1
  have t2 : x.fold.t₂.toList = row (tbl x.fold 2) := t 2
  have er : stepRest 2 r x = (Script.sendList (kids (tbl x.fold))).bind fun _ ↦ Script.sample fun low ↦ Script.sample fun high ↦ .ret ⟨kidVals (tbl x.fold) low high, low :: high :: x.rs⟩ := by
    unfold stepRest
    rw [List.drop_eq_nil_of_le hr, List.map_nil]
    simp only [sumcheckBy, script_ret_bind, t0, t1, t2, script_sampleN_two_bind, row, multilinearEval_four, List.append_nil]
    unfold kids
    rw [script_sendList_append, script_sendList_append]
    rfl
  rw [e, transcriptRun_bind, h, Option.bind_some, er, transcriptRun_bind, sendList_run, Option.bind_some, transcriptRun, transcriptRun, hl]
  simp only
  rw [hh, transcriptRun]
  simp

end

end ProverAsm.Bus.X64.Products.Children
