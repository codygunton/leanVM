module

public import ProverAsm.Bus.X64.Products.Round.Model
import ProverAsm.Model.Gkr.Products.Algebra
import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Bus.X64.Balance.Decompose.Need
import ProverAsm.Script.Basic
import ProverAsm.Heavy

/-!
# How much the prover of the product trees has sent

`bytes_bound`: for trees of `2 ^ D` leaves, `D` at most `60`, the prover has sent less than `2 ^ 30` bytes at each round of a step of two levels: four coefficients a round, and at most four children of each tree a step. So
the proof's growth does not overflow.
-/

namespace ProverAsm.Bus.X64.Products.Round

open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Model.Gkr (wire_gkrRound getD_treeLayers size_treeLevel)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

theorem size_fold (h : Nat) (c : E) (t : Array E) : (foldStride h c t).size = t.size / 2 := by rw [foldStride, Array.size_ofFn]

/-- What a sumcheck of `gkrRound` sends, and the sizes of the layers that it leaves. -/
theorem sumcheck_sent {h : Nat} {c : E} : ∀ (ms : List E) (f : GkrFold) (sp : Sponge) {rs : List E} {f' : GkrFold} {sp' : Sponge} {bytes : List UInt8}, ms = [] ∨ h = 2 →
    transcriptRun (sumcheckBy (gkrRound h c) (gkrFold h) (ms.map some) f) sp = some ((rs, f'), sp', bytes) →
      bytes.length = 96 * ms.length ∧ f'.t₀.size = f.t₀.size / 2 ^ ms.length ∧ f'.t₁.size = f.t₁.size / 2 ^ ms.length ∧ f'.t₂.size = f.t₂.size / 2 ^ ms.length
  | [], f, sp, rs, f', sp', bytes, _, e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨-, rfl⟩ := Prod.mk.inj e1
    obtain ⟨-, rfl⟩ := Prod.mk.inj e2
    simp
  | m :: ms, f, sp, rs, f', sp', bytes, hh, e => by
    obtain rfl : h = 2 := hh.resolve_left (List.cons_ne_nil _ _)
    rw [List.map_cons, sumcheckBy, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind] at e
    have hl : ((wire (some m) (gkrRound 2 c f)).flatMap E.toBytes).length = 96 := by rw [← wire_gkrRound, ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes]; rfl
    generalize wire (some m) (gkrRound 2 c f) = w at e hl
    cases h1 : transcriptRun (sumcheckBy (gkrRound 2 c) (gkrFold 2) (ms.map some) (gkrFold 2 f (Transcript.sampled (w.foldl Transcript.observed sp)).1)) (Transcript.sampled (w.foldl Transcript.observed sp)).2 with
    | none => simp only [h1, Option.bind_none, Option.map_none] at e; cases e
    | some q =>
      obtain ⟨⟨rs1, f1⟩, sp1, b1⟩ := q
      simp only [h1, Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨-, rfl⟩, -, rfl⟩ := e
      obtain ⟨h2, h3, h4, h5⟩ := sumcheck_sent ms _ _ (.inr rfl) h1
      refine ⟨by simp only [List.length_append, hl, h2, List.length_nil, List.length_cons]; omega, ?_, ?_, ?_⟩
      · rw [h3, show (gkrFold 2 f _).t₀ = foldStride 2 _ f.t₀ from rfl, size_fold, Nat.div_div_eq_div_mul, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      · rw [h4, show (gkrFold 2 f _).t₁ = foldStride 2 _ f.t₁ from rfl, size_fold, Nat.div_div_eq_div_mul, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      · rw [h5, show (gkrFold 2 f _).t₂ = foldStride 2 _ f.t₂ from rfl, size_fold, Nat.div_div_eq_div_mul, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem run_sampleN : ∀ (n : Nat) (sp : Sponge), ∃ xs sp', xs.length = n ∧ transcriptRun (Script.sampleN n) sp = some (xs, sp', [])
  | 0, sp => ⟨[], sp, rfl, rfl⟩
  | n + 1, sp => by
    obtain ⟨xs, sp', h1, h2⟩ := run_sampleN n (Transcript.sampled sp).2
    refine ⟨(Transcript.sampled sp).1 :: xs, sp', by rw [List.length_cons, h1], ?_⟩
    show transcriptRun (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) sp = _
    rw [transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind, h2]
    rfl

section
variable {g : ProductsArgs} {j r : Nat} {sp0 sp : Sponge} {bytes : List UInt8}

theorem layer_size (hP : ∀ t, (g.P t).size = 2 ^ g.D) (t : Fin 3) {i r h : Nat} (hi : i ≤ g.D) (hh : g.D ≤ i + r + h) : ((layersOf g t).getD i #[]).size / 2 ^ r ≤ 2 ^ h := by
  rw [layersOf, getD_treeLayers _ _ _ hi, size_treeLevel, hP, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  refine Nat.div_le_of_le_mul ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) hh

/-- **After `j` whole steps**: the point's length, and what was sent. -/
theorem steps_sent (hP : ∀ t, (g.P t).size = 2 ^ g.D) (hD : g.D ≤ 60) : ∀ (j : Nat) {s : GkrState} {sp : Sponge} {bytes : List UInt8},
    transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) sp0 = some (s, sp, bytes) → s.point.length = g.D - leftAt g.D j ∧ bytes.length ≤ 48 + j * 6048
  | 0, s, sp, bytes, e => by
    simp only [gkrAt, Script.sendE, Script.bind, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    refine ⟨by simp [leftAt], ?_⟩
    have hl : ∀ x : E, x.toBytes.length = 24 := fun x ↦ by have := ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes [x]; simpa using this
    simp only [List.length_append, hl, List.length_nil]
    omega
  | j + 1, s, sp, bytes, e => by
    rw [gkrAt, transcriptRun_bind] at e
    cases h1 : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) sp0 with
    | none => rw [h1] at e; cases e
    | some q =>
      obtain ⟨s1, sp1, b1⟩ := q
      obtain ⟨i1, i2⟩ := steps_sent hP hD j h1
      rw [h1, Option.bind_some] at e
      dsimp only at e
      have hsucc : leftAt g.D (j + 1) = leftAt g.D j - stepHeight (leftAt g.D j) := rfl
      have hle : leftAt g.D j ≤ g.D := by
        cases j with
        | zero => exact Nat.le_refl _
        | succ j => rw [leftAt_succ]; omega
      unfold gkrNext at e
      by_cases h0 : leftAt g.D j = 0
      · rw [ite_eq_left h0] at e
        simp only [transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at e
        obtain ⟨rfl, -, rfl⟩ := e
        exact ⟨by rw [i1, hsucc, h0, Nat.zero_sub], Nat.le_trans i2 (Nat.add_le_add_left (Nat.mul_le_mul_right 6048 (Nat.le_succ j)) 48)⟩
      rw [ite_eq_right h0, gkrStepA, transcriptRun_bind, run_sample, Option.bind_some, transcriptRun_bind] at e
      dsimp only at e
      have hh : stepHeight (leftAt g.D j) ≤ 2 ∧ stepHeight (leftAt g.D j) ≤ leftAt g.D j := by unfold stepHeight; split <;> omega
      have hm : s1.point = [] ∨ stepHeight (leftAt g.D j) = 2 := by
        cases j with
        | zero => exact .inl (List.length_eq_zero_iff.mp (i1.trans (Nat.sub_self _)))
        | succ j => right; rw [leftAt_succ, stepHeight, ite_eq_right (by omega)]
      generalize h2 : transcriptRun (sumcheckBy _ _ (s1.point.map some) _) (Transcript.sampled sp1).2 = u at e
      cases u with
      | none => cases e
      | some q =>
        obtain ⟨⟨rs, f⟩, sp2, b2⟩ := q
        obtain ⟨k1, k2, k3, k4⟩ := sumcheck_sent _ _ _ hm h2
        dsimp only at k2 k3 k4
        obtain ⟨k5, -⟩ := sumcheck_rest _ _ _ _ _ h2
        rw [List.length_map] at k5
        have hp : 2 ^ stepHeight (leftAt g.D j) ≤ 4 := Nat.pow_le_pow_right (by decide) hh.1
        have sz : ∀ t, ((layersOf g t).getD (leftAt g.D (j + 1)) #[]).size / 2 ^ s1.point.length ≤ 4 := fun t ↦ (layer_size hP t (by omega) (by rw [i1, hsucc]; omega)).trans hp
        have z0 := sz 0
        have z1 := sz 1
        have z2 := sz 2
        obtain ⟨ys, sp3, y1, y2⟩ := run_sampleN (stepHeight (leftAt g.D j)) (f.t₂.toList.foldl Transcript.observed (f.t₁.toList.foldl Transcript.observed (f.t₀.toList.foldl Transcript.observed sp2)))
        rw [Option.bind_some, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind, y2] at e
        simp only [Option.bind_some, transcriptRun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, -, rfl⟩ := e
        refine ⟨by rw [List.length_append, y1, k5, i1, hsucc]; omega, ?_⟩
        simp only [List.length_append, ProverAsm.Bus.X64.Balance.Decompose.length_flatMap_toBytes, Array.length_toList, k1, k2, k3, k4, List.length_nil]
        omega

/-- **What was sent at the round `r` of a step of two levels.** -/
public theorem bytes_bound (hP : ∀ t, (g.P t).size = 2 ^ g.D) (hD : g.D ≤ 60) (h2 : stepHeight (leftAt g.D j) = 2) (hl : leftAt g.D j ≠ 0) {x : RoundState} (h : transcriptRun (productsAt g j r) sp0 = some (x, sp, bytes)) :
    bytes.length < 2 ^ 30 := by
  obtain ⟨sp1, b1, b2, e1, -, e3, rfl⟩ := run_parts h
  obtain ⟨i1, i2⟩ := steps_sent hP hD j e1
  obtain ⟨k1, -⟩ := sumcheck_sent _ _ _ (.inr h2) e3
  have hj : ¬ (g.D + 1) / 2 ≤ j := fun hx ↦ hl ((leftAt_eq_zero g.D).mpr hx)
  rw [List.length_append, k1, List.length_take]
  omega

end

#guard_axioms bytes_bound

end ProverAsm.Bus.X64.Products.Round
