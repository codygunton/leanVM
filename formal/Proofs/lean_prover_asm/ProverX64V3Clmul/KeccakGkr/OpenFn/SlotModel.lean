module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.CutState
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
import ProverAsm.Model.KeccakGkr.Open.Sumcheck
import ProverAsm.Script.Basic
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# The rounds over the slot, as the code holds them

- `SlotTabs`: the specification's `64` pairs of tables are the code's two flat tables;
- `slotTabs`: they are after each round;
- `slot_next`: one round more: its two values, and the tables folded;
- `slots_ground`, `slots_sent`: no challenge waits after a round, and the proof is short.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Model.KeccakGkr (slotPairs foldSlots slotRoundSums foldSlots_size openFold_slotPairs slotRoundSums_spec)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr

set_option Elab.async false

@[expose] public section

/-- **The pairs of tables are the two flat tables** `a` and `b`, of `2^m` slots. -/
structure SlotTabs (st : OpenState) (m : Nat) (a b : Array E) : Prop where
  st : st = ⟨1, slotPairs a b⟩
  sa : a.size = 64 * 2 ^ m
  sb : b.size = 64 * 2 ^ m

end

public section

theorem ofFn_getD {n : Nat} {f : Fin n → E} {i : Nat} (h : i < n) : (Array.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- The flat table of a function of the slot and the slice. -/
theorem flat_eq {n : Nat} {a : Array E} (ha : a.size = 64 * n) {φ : Nat → Nat → E} (h : ∀ o < n, ∀ z < 64, φ o z = a.getD (64 * o + z) 0) :
    (List.range n).flatMap (fun o ↦ (List.range 64).map (φ o)) = a.toList := by
  have hl : ∀ m, ((List.range m).flatMap (fun o ↦ (List.range 64).map (φ o))).length = 64 * m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ (n := m), List.flatMap_append, List.length_append, ih]; simp; omega
  have key : ∀ m, m ≤ n → ∀ i < 64 * m, ((List.range m).flatMap (fun o ↦ (List.range 64).map (φ o)))[i]? = some (a.getD i 0) := fun m ↦ by
    induction m with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro hm i hi
      rw [List.range_succ (n := m), List.flatMap_append]
      rcases Nat.lt_or_ge i (64 * m) with h1 | h1
      · rw [List.getElem?_append_left (by rw [hl]; exact h1)]
        exact ih (by omega) i h1
      · rw [List.getElem?_append_right (by rw [hl]; exact h1), hl]
        have h2 : i - 64 * m < 64 := by omega
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getElem?_map, List.getElem?_range h2, Option.map_some]
        rw [h m (by omega) _ h2, show 64 * m + (i - 64 * m) = i by omega]
  refine List.ext_getElem? fun i ↦ ?_
  rcases Nat.lt_or_ge i (64 * n) with h1 | h1
  · rw [key n (Nat.le_refl _) i h1, Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    simp [Array.getD_eq_getD_getElem?, show i < a.size by omega]
  · rw [List.getElem?_eq_none (by rw [hl]; exact h1), List.getElem?_eq_none (by rw [Array.length_toList]; omega)]

namespace SlotTabs

variable {x : SlotState} {m : Nat} {a b : Array E}

theorem slices_eq (h : SlotTabs x.st m a b) : x.slotSlices (2 ^ m) = a.toList := by
  unfold SlotState.slotSlices
  rw [h.st]
  refine Eq.trans (congrArg (fun f ↦ (List.range (2 ^ m)).flatMap f) (funext fun o ↦ ?_)) (flat_eq (φ := fun o z ↦ (Array.ofFn (n := a.size / 64) fun o ↦ a.getD (64 * o.val + z) 0).getD o 0) h.sa fun o ho z _ ↦ ofFn_getD (by rw [h.sa]; omega))
  simp only [slotPairs, List.map_map, Function.comp_def]

theorem weights_eq (h : SlotTabs x.st m a b) : x.slotWeights (2 ^ m) = b.toList := by
  unfold SlotState.slotWeights
  rw [h.st]
  refine Eq.trans (congrArg (fun f ↦ (List.range (2 ^ m)).flatMap f) (funext fun o ↦ ?_)) (flat_eq (φ := fun o z ↦ (Array.ofFn (n := a.size / 64) fun o ↦ b.getD (64 * o.val + z) 0).getD o 0) h.sb fun o ho z _ ↦ ofFn_getD (by rw [h.sa]; omega))
  simp only [slotPairs, List.map_map, Function.comp_def]

/-- **The `64` slices at the end.** -/
theorem last (h : SlotTabs x.st 0 a b) : x.slices = a.toList := by
  have := h.slices_eq
  unfold SlotState.slotSlices at this
  rw [← this]
  simp [SlotState.slices]

/-- **The next round's tables.** -/
theorem fold {st : OpenState} (h : SlotTabs st (m + 1) a b) (c : E) : SlotTabs (openFold st c) m (foldSlots a c) (foldSlots b c) := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  refine ⟨?_, by rw [foldSlots_size, h.sa, hp]; omega, by rw [foldSlots_size, h.sb, hp]; omega⟩
  rw [h.st, openFold_slotPairs a b m h.sa (h.sb.trans h.sa.symm)]

end SlotTabs

/-- Tables by the slot are two flat tables. -/
theorem slotPairs_of {N : Nat} (hN : N = 4096) (φ ψ : Nat → Nat → E) : (List.range 64).map (fun z ↦ (Array.ofFn (n := 64) fun o ↦ ψ o.val z, Array.ofFn (n := 64) fun o ↦ φ o.val z)) =
    slotPairs (Array.ofFn (n := N) fun t ↦ φ (t.val / 64) (t.val % 64)) (Array.ofFn (n := N) fun t ↦ ψ (t.val / 64) (t.val % 64)) := by
  have hsz : ∀ {n : Nat} (f : Fin n → E), (Array.ofFn f).size = n := fun f ↦ Array.size_ofFn
  have key : ∀ (χ : Nat → Nat → E) (z M : Nat), z < 64 → M = 4096 → (Array.ofFn (n := 64) fun o ↦ χ o.val z) = Array.ofFn (n := M / 64) fun o ↦ (Array.ofFn (n := N) fun t ↦ χ (t.val / 64) (t.val % 64)).getD (64 * o.val + z) 0 := fun χ z M hz hM ↦ by
    refine Array.ext (by rw [hsz, hsz]; omega) fun o h1 h2 ↦ ?_
    rw [hsz] at h1
    rw [Array.getElem_ofFn, Array.getElem_ofFn, ofFn_getD (by omega)]
    dsimp only
    rw [show (64 * o + z) / 64 = o by omega, show (64 * o + z) % 64 = z by omega]
  refine List.map_congr_left fun z hz ↦ ?_
  have hz := List.mem_range.mp hz
  exact Prod.ext (key ψ z _ hz ((hsz _).trans hN)) (key φ z _ hz ((hsz _).trans hN))

/-- The tables where the rounds over the slot start. -/
theorem slotTabs_start (i : OpenInput) (x : StepState) : ∃ a b, SlotTabs (i.slotStart x) 6 a b := by
  obtain ⟨N, hN⟩ : ∃ N, N = 4096 := ⟨_, rfl⟩
  refine ⟨_, _, congrArg (OpenState.mk 1) (slotPairs_of hN (fun o z ↦ ((sliceTable i.col (i.P + 4) x.rs).getD o #[]).getD z 0)
    fun o z ↦ ((x.st.pairs.getD 0 (#[], #[])).1).getD 0 0 * i.inputW o z + ((x.st.pairs.getD 1 (#[], #[])).1).getD 0 0 * x.gamma * (i.committedW o z + x.gamma * i.blockW o z)), ?_, ?_⟩
  · rw [Array.size_ofFn, hN]; rfl
  · rw [Array.size_ofFn, hN]; rfl

/-- **One round more over the slot**: its two values are sent, and the challenge folds the state. -/
theorem slot_next {i : OpenInput} {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : SlotState} (h : drive (i.openSlots r) sp pf = some (x, sp', pf')) :
    let z := (openRound x.st).headD 0
    let w := (openRound x.st).getD 2 0
    let s := sampled (observed (observed sp' z) w)
    drive (i.openSlots (r + 1)) sp pf = some (⟨x.steps, x.rs ++ [s.1], openFold x.st s.1⟩, s.2, pf' ++ z.toBytes ++ w.toBytes) := by
  have h3 : ∀ st : OpenState, (openRound st).drop 2 = [(openRound st).getD 2 0] := fun st ↦ by
    obtain ⟨u, v, t, e⟩ : ∃ u v t, openRound st = [u, v, t] := by
      have key : ∀ (L : List (Array E × Array E)) (u v t : E), ∃ u' v' t', L.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) [u, v, t] = [u', v', t'] := fun L ↦ by
        induction L with
        | nil => exact fun u v t ↦ ⟨u, v, t, rfl⟩
        | cons p L ih =>
          intro u v t
          obtain ⟨A, B⟩ := p
          rw [List.foldl_cons, ProverAsm.Model.KeccakGkr.prodRound_eq, ProverAsm.Model.KeccakGkr.addCoeffs_three]
          exact ih _ _ _
      obtain ⟨u, v, t, e⟩ := key st.pairs 0 0 0
      exact ⟨_, _, _, by unfold openRound; rw [show List.replicate 3 (0 : E) = [0, 0, 0] from rfl, e]; rfl⟩
    rw [e]; rfl
  intro z w s
  rw [openSlots_split, drive_bind, h]
  show drive ((sumcheckBy openRound openFold [none] x.st).bind _) sp' pf' = _
  simp only [sumcheckBy, wire, h3, ProverAsm.Script.bind_assoc, ProverAsm.Script.ret_bind]
  rfl

/-- **The tables after each round.** -/
theorem slotTabs {i : OpenInput} {sp sp' : Sponge} {pf pf' : List UInt8} : ∀ {r : Nat} {x : SlotState}, r ≤ 6 → drive (i.openSlots r) sp pf = some (x, sp', pf') → ∃ a b, SlotTabs x.st (6 - r) a b := by
  have hrep : List.replicate 0 (none : Option E) = [] := rfl
  intro r
  induction r generalizing sp' pf' with
  | zero =>
    intro x _ h
    simp only [OpenInput.openSlots, hrep, sumcheckBy, ProverAsm.Script.ret_bind, drive_bind] at h
    obtain ⟨⟨s, sp1, pf1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact slotTabs_start i s
  | succ r ih =>
    intro x hr h
    have h0 := h
    rw [openSlots_split, drive_bind] at h
    obtain ⟨⟨y, sp1, pf1⟩, hy, -⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, b, T⟩ := ih (by omega) hy
    have e := (slot_next hy).symm.trans h0
    cases e
    rw [show 6 - r = (6 - (r + 1)) + 1 by omega] at T
    exact ⟨_, _, T.fold _⟩

/-- **No challenge waits after a round.** -/
theorem slots_ground {i : OpenInput} {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : SlotState} (h : drive (i.openSlots r) sp pf = some (x, sp', pf')) : sp'.ground = none := by
  simp only [OpenInput.openSlots, OpenInput.openSteps, ProverAsm.Script.bind_assoc] at h
  exact ProveLayer.Round.drive_ground _ (show drive _ (sampled sp).2 pf = _ from h) (ProverAsm.Transcript.X64Tier.sampled_ground sp)

theorem drive_rounds {σ : Type} (round : σ → List E) (fold : σ → E → σ) : ∀ (r : Nat) (st : σ) {sp sp' : Sponge} {pf pf' : List UInt8} {x : List E × σ}, (∀ st, (round st).length ≤ 3) →
    drive (sumcheckBy round fold (List.replicate r none) st) sp pf = some (x, sp', pf') → pf'.length ≤ pf.length + 48 * r
  | 0, _, _, _, _, _, _, _, h => by cases h; simp
  | r + 1, st, sp, sp', pf, pf', x, hr, h => by
    simp only [List.replicate_succ, sumcheckBy, drive_bind] at h
    obtain ⟨⟨_, sp1, pf1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨c, sp2, pf2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨y, sp3, pf3⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    have a1 := ProveLayer.Round.drive_sendList _ h1
    have a3 := drive_rounds round fold r _ hr hy
    have a4 := hr st
    simp only [wire, List.length_cons, List.length_drop] at a1
    have e2 : pf1 = pf2 := by cases h2; rfl
    have e3 : pf3 = pf' := by cases h; rfl
    dsimp only at a1 a3
    subst e2 e3
    omega

theorem openRound_len (st : OpenState) : (openRound st).length ≤ 3 := by
  have key : ∀ (L : List (Array E × Array E)) (l : List E), l.length = 3 → (L.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) l).length = 3 := fun L ↦ by
    induction L with
    | nil => exact fun _ h ↦ h
    | cons p L ih =>
      intro l hl
      obtain ⟨A, B⟩ := p
      match l, hl with
      | [u, v, t], _ => exact ih _ (by show (addCoeffs [u, v, t] (prodRound (A, B))).length = 3; rw [ProverAsm.Model.KeccakGkr.prodRound_eq, ProverAsm.Model.KeccakGkr.addCoeffs_three]; rfl)
  unfold openRound scaleCoeffs
  rw [List.length_map, key _ _ (by simp)]

/-- **The proof is short**: two elements for each round. -/
theorem slots_sent {i : OpenInput} {r : Nat} {sp sp' : Sponge} {pf pf' : List UInt8} {x : SlotState} (h : drive (i.openSlots r) sp pf = some (x, sp', pf')) : pf'.length ≤ pf.length + 48 * (i.P + 4 + r) := by
  simp only [OpenInput.openSlots, OpenInput.openSteps, drive_bind] at h
  obtain ⟨⟨s, sp1, pf1⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨g, sp2, pf2⟩, hg, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨⟨y, sp3, pf3⟩, hy, hs⟩ := Option.bind_eq_some_iff.1 hs
  obtain ⟨⟨u, sp4, pf4⟩, hu, h⟩ := Option.bind_eq_some_iff.1 h
  have a1 := drive_rounds _ _ _ _ openRound_len hy
  have a2 := drive_rounds _ _ _ _ openRound_len hu
  have e1 : pf = pf2 := by cases hg; rfl
  have e2 : pf3 = pf1 := by cases hs; rfl
  have e3 : pf4 = pf' := by cases h; rfl
  dsimp only at a1 a2
  subst e1 e2 e3
  omega

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slotTabs
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_next
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slots_sent
