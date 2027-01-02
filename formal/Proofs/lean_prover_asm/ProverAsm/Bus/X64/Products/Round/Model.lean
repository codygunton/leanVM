module

public import ProverAsm.Bus.X64.Balance.Stages
public import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Model.Gkr.Products.Algebra
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# One round of a step of two levels, in the specification

`round_state`: from the specification's state after `r` rounds of the step `j` to the one after `r + 1`: the prover sends the four coefficients of the batched message (`roundCoeffs`), draws the challenge, and folds
the three layers at it. `rest_of_run`: the coordinates that are left after `r` rounds, and the number of the challenges.
-/

namespace ProverAsm.Bus.X64.Products.Round

open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Model.Gkr (batch msg4 treeRound tbl wire_gkrRound)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-- The messages of the three layers `f`. -/
def roundMessages (f : GkrFold) : Fin 3 → ProverAsm.Model.Gkr.Msg := fun t ↦ msg4 (treeRound (tbl f t) f.rest)

/-- **What the code sends in a round** whose layers are `f`, with the combiner `c`: the batched message, with the sum of its four coefficients in the place of the first. -/
def roundCoeffs (c : E) (f : GkrFold) : List E :=
  let m := batch (roundMessages f) c
  [m 0 + m 1 + m 2 + m 3, m 1, m 2, m 3]

end

public section

/-- The run of a list that is sent. -/
theorem run_sendList : ∀ (xs : List E) (sp : Sponge), transcriptRun (Script.sendList xs) sp = some ((), xs.foldl Transcript.observed sp, xs.flatMap E.toBytes)
  | [], _ => rfl
  | x :: xs, sp => by
    show (transcriptRun (Script.sendList xs) (Transcript.observed sp x)).map _ = _
    rw [run_sendList xs]
    rfl

theorem run_sample (sp : Sponge) : transcriptRun Script.sampleE sp = some ((Transcript.sampled sp).1, (Transcript.sampled sp).2, []) := rfl

/-- After a sumcheck's rounds: as many challenges, and so many coordinates fewer. -/
theorem sumcheck_rest (h : Nat) (c : E) : ∀ (ms : List (Option E)) (f : GkrFold) (sp : Sponge) {rs : List E} {f' : GkrFold} {sp' : Sponge} {bytes : List UInt8},
    transcriptRun (sumcheckBy (gkrRound h c) (gkrFold h) ms f) sp = some ((rs, f'), sp', bytes) → rs.length = ms.length ∧ f'.rest = f.rest.drop ms.length
  | [], f, sp, rs, f', sp', bytes, e => by
    obtain ⟨⟨rfl, rfl⟩, -⟩ := Prod.mk.inj (Option.some.inj e) |>.imp Prod.mk.inj id
    exact ⟨rfl, rfl⟩
  | m :: ms, f, sp, rs, f', sp', bytes, e => by
    rw [sumcheckBy, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind] at e
    cases h1 : transcriptRun (sumcheckBy (gkrRound h c) (gkrFold h) ms (gkrFold h f (Transcript.sampled ((wire m (gkrRound h c f)).foldl Transcript.observed sp)).1))
        (Transcript.sampled ((wire m (gkrRound h c f)).foldl Transcript.observed sp)).2 with
    | none => simp only [h1, Option.bind_none, Option.map_none] at e; cases e
    | some q =>
      obtain ⟨⟨rs1, f1⟩, sp1, b1⟩ := q
      simp only [h1, Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, -⟩ := e
      obtain ⟨h2, h3⟩ := sumcheck_rest h c ms _ _ h1
      refine ⟨by rw [List.length_cons, h2, List.length_cons], ?_⟩
      rw [h3, List.length_cons, show (gkrFold h f _).rest = f.rest.tail from rfl, ← List.drop_one, List.drop_drop, Nat.add_comm]

variable {g : ProductsArgs} {j r : Nat} {sp0 sp : Sponge} {x : RoundState} {bytes : List UInt8}

/-- The parts of a run to a round's state: the step's start, its combiner, the rounds. -/
theorem run_parts {n : Nat} (h : transcriptRun (productsAt g j n) sp0 = some (x, sp, bytes)) :
    ∃ sp1 b1 b2, transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) sp0 = some (x.s, sp1, b1) ∧ x.c = (Transcript.sampled sp1).1 ∧
      transcriptRun (sumcheckBy (gkrRound (stepHeight (leftAt g.D j)) x.c) (gkrFold (stepHeight (leftAt g.D j))) ((x.s.point.take n).map some)
        ⟨(layersOf g 0).getD (leftAt g.D (j + 1)) #[], (layersOf g 1).getD (leftAt g.D (j + 1)) #[], (layersOf g 2).getD (leftAt g.D (j + 1)) #[], x.s.point⟩) (Transcript.sampled sp1).2 =
          some ((x.rs, x.fold), sp, b2) ∧ bytes = b1 ++ b2 := by
  rw [productsAt, gkrRoundsAt, transcriptRun_bind] at h
  cases h1 : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) sp0 with
  | none => rw [h1] at h; cases h
  | some q =>
    obtain ⟨s, sp1, b1⟩ := q
    rw [h1, Option.bind_some, stepRounds, transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind] at h
    dsimp only at h
    generalize h2 : transcriptRun (sumcheckBy (gkrRound (stepHeight (leftAt g.D j)) (Transcript.sampled sp1).1) (gkrFold (stepHeight (leftAt g.D j))) ((s.point.take n).map some)
        ⟨(layersOf g 0).getD (leftAt g.D (j + 1)) #[], (layersOf g 1).getD (leftAt g.D (j + 1)) #[], (layersOf g 2).getD (leftAt g.D (j + 1)) #[], s.point⟩) (Transcript.sampled sp1).2 = u at h
    cases u with
    | none => cases h
    | some q =>
      obtain ⟨⟨rs, f⟩, sp2, b2⟩ := q
      simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil, List.nil_append] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨sp1, b1, b2, rfl, rfl, h2, rfl⟩

/-- **After `r` rounds**: `r` challenges, and the point's coordinates from `r` on are left. -/
theorem rest_of_run (h : transcriptRun (productsAt g j r) sp0 = some (x, sp, bytes)) (hr : r ≤ x.s.point.length) : x.rs.length = r ∧ x.fold.rest = x.s.point.drop r := by
  obtain ⟨sp1, b1, b2, -, -, h3, -⟩ := run_parts h
  have := sumcheck_rest _ _ _ _ _ h3
  rwa [List.length_map, List.length_take, Nat.min_eq_left hr] at this

/-- **One round.** -/
theorem round_state (h2 : stepHeight (leftAt g.D j) = 2) (h : transcriptRun (productsAt g j r) sp0 = some (x, sp, bytes)) (hr : r < x.s.point.length) :
    let sp' := (roundCoeffs x.c x.fold).foldl Transcript.observed sp
    let c := (Transcript.sampled sp').1
    transcriptRun (productsAt g j (r + 1)) sp0 =
      some (⟨x.s, x.c, x.rs ++ [c], gkrFold 2 x.fold c⟩, (Transcript.sampled sp').2, bytes ++ (roundCoeffs x.c x.fold).flatMap E.toBytes) := by
  intro sp' c
  obtain ⟨sp1, b1, b2, e1, e2, e3, rfl⟩ := run_parts h
  have hw : ∀ m : E, wire (some m) (gkrRound 2 x.c x.fold) = roundCoeffs x.c x.fold := fun m ↦ by
    have hm : roundMessages x.fold = ![msg4 (treeRound x.fold.t₀ x.fold.rest), msg4 (treeRound x.fold.t₁ x.fold.rest), msg4 (treeRound x.fold.t₂ x.fold.rest)] := by
      funext t
      fin_cases t <;> rfl
    rw [roundCoeffs, hm]
    exact (wire_gkrRound x.c m x.fold).symm
  rw [h2] at e3
  have e4 : transcriptRun (sumcheckBy (gkrRound 2 x.c) (gkrFold 2) ((x.s.point.take (r + 1)).map some)
      ⟨(layersOf g 0).getD (leftAt g.D (j + 1)) #[], (layersOf g 1).getD (leftAt g.D (j + 1)) #[], (layersOf g 2).getD (leftAt g.D (j + 1)) #[], x.s.point⟩) (Transcript.sampled sp1).2 =
        some ((x.rs ++ [c], gkrFold 2 x.fold c), (Transcript.sampled sp').2, b2 ++ (roundCoeffs x.c x.fold).flatMap E.toBytes) := by
    rw [List.take_succ_eq_append_getElem hr, List.map_append, sumcheck_split, transcriptRun_bind, e3, Option.bind_some, transcriptRun_bind]
    have e5 : transcriptRun (sumcheckBy (gkrRound 2 x.c) (gkrFold 2) ([x.s.point[r]].map some) x.fold) sp = some (([c], gkrFold 2 x.fold c), (Transcript.sampled sp').2, (roundCoeffs x.c x.fold).flatMap E.toBytes) := by
      rw [List.map_singleton, sumcheckBy, transcriptRun_bind, hw, run_sendList, Option.bind_some, transcriptRun_bind, run_sample, Option.bind_some]
      simp only [sumcheckBy, transcriptRun_bind, transcriptRun, Option.bind_some, Option.map_some, List.append_nil, List.nil_append]
      rfl
    rw [e5]
    simp only [Option.bind_some, transcriptRun, Option.map_some, List.append_nil]
  rw [productsAt, gkrRoundsAt, transcriptRun_bind, e1, Option.bind_some, stepRounds, transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind]
  dsimp only
  rw [h2, ← e2, e4]
  simp only [Option.bind_some, transcriptRun, Option.map_some, List.append_nil, List.nil_append, List.append_assoc]

end

#guard_axioms round_state
#guard_axioms rest_of_run

end ProverAsm.Bus.X64.Products.Round
