module

public import ProverAsm.Model.KeccakGkr.Stage.Follows
public import Spec.Prover.Gkr

/-!
# The batched GKR follows the verifier's walk

`followsUpTo_gkrA`: on three trees of depth `D` whose leaves have `2^D` entries (their layers by
`treeLayers`), the specification's batched GKR prover (`gkrA`) makes the moves
`verifyGkrGrandProducts D` reads until it fails, and where it returns it returns the verifier's
value. No check of the verifier need pass: only the number of each message's entries matters, a
round's `2^h + 1` coefficients (`length_gkrRound`) and a step's `2^h` children per tree (the child
layers folded down to `2^h` entries, `followsUpTo_sumcheckI`'s invariant).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Protocol.Compile
open LeanVM.Prover.Script (FollowsUpTo)
open ProverAsm.Model.KeccakGkr.Stage

@[expose] public section

/-! ## A sumcheck with an invariant counted by the rounds left -/

/-- **The verifier's sumcheck beside a stateful prover**, an invariant `I n` of the state with `n`
rounds left: rounds have `count` coefficients, and every fold steps the invariant down. -/
theorem followsUpTo_sumcheckI {σ : Type} (round : σ → List E) (fold : σ → E → σ) (count : Nat)
    (hc : 2 ≤ count) (I : Nat → σ → Prop) (hlen : ∀ n st, I (n + 1) st → (round st).length = count)
    (hI : ∀ n st c, I (n + 1) st → I n (fold st c)) :
    ∀ (modes : List (Option E)) (claim : E) (st : σ), I modes.length st →
      FollowsUpTo (fun a b ↦ b.1 = a.1 ∧ a.1.length = modes.length ∧ I 0 b.2)
        (sumcheck claim count modes) (sumcheckBy round fold modes st)
  | [], _, _, h => .ret ⟨rfl, rfl, h⟩
  | mode :: modes, claim, st, h => by
    show FollowsUpTo _ ((sumcheckRoundPoly count claim mode).bind fun msg ↦
      (VerifierProgram.sample VerifierProgram.ret).bind fun ch ↦
        (sumcheck (polyEval msg ch) count modes).bind fun r ↦ .ret (ch :: r.1, r.2))
      ((Script.sendList (wire mode (round st))).bind fun _ ↦ Script.sampleE.bind fun c ↦
        (sumcheckBy round fold modes (fold st c)).bind fun r ↦ .ret (c :: r.1, r.2))
    refine followsUpTo_roundPoly count hc claim mode _ (hlen _ st h) fun msg ↦ ?_
    refine .sample fun ch ↦ ?_
    exact (followsUpTo_sumcheckI round fold count hc I hlen hI modes _ _ (hI _ st ch h)).bind
      fun a b hab ↦ .ret ⟨by rw [hab.1], by simp [hab.2.1], hab.2.2⟩

/-- **Samples beside samples**, the same `n` challenges. -/
theorem followsUpTo_sampleN' : ∀ n : Nat,
    FollowsUpTo (fun a b ↦ b = a ∧ a.length = n) (VerifierProgram.sampleChallenges n) (Script.sampleN n)
  | 0 => .ret ⟨rfl, rfl⟩
  | n + 1 => by
    show FollowsUpTo _ (.sample fun x ↦ (VerifierProgram.sampleChallenges n).bind
      fun xs ↦ .ret (x :: xs)) (.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs))
    exact .sample fun x ↦ (followsUpTo_sampleN' n).bind fun a b h ↦ .ret ⟨by rw [h.1], by simp [h.2]⟩

/-! ## Sizes -/

theorem length_addCoeffs_le {k : Nat} : ∀ a b : List E, a.length ≤ k → b.length ≤ k →
    (addCoeffs a b).length ≤ k := by
  intro a b ha hb
  rw [length_addCoeffs]; omega

theorem length_mulLine (a₀ a₁ : E) (P : List E) : (mulLine a₀ a₁ P).length = P.length + 1 := by
  simp only [mulLine, length_addCoeffs, scaleCoeffs, List.length_map, List.length_cons]
  omega

theorem length_lineProd (h : Nat) (t : Array E) (b : Nat) : (lineProd h t b).length = 2 ^ h + 1 := by
  unfold lineProd
  have : ∀ (n : Nat) (P : List E), (Nat.fold n (fun j (_ : j < n) P ↦
      mulLine (t.getD (j + 2 ^ (h + 1) * b) 0)
        (t.getD (j + 2 ^ (h + 1) * b) 0 + t.getD (j + 2 ^ (h + 1) * b + 2 ^ h) 0) P) P).length =
      P.length + n := by
    intro n
    induction n with
    | zero => intro P; simp
    | succ n ih => intro P; rw [Nat.fold_succ, length_mulLine, ih]; omega
  rw [this]; simp; omega

/-- A GKR round has `2^h + 1` coefficients. -/
theorem length_gkrRound (h : Nat) (c : E) (st : GkrFold) : (gkrRound h c st).length = 2 ^ h + 1 := by
  unfold gkrRound
  refine length_sumCoeffs _ _ _ fun b ↦ ?_
  simp only [scaleCoeffs, List.length_map]
  refine length_addCoeffs_le _ _ (by rw [length_lineProd]) ?_
  simp only [List.length_map]
  refine length_addCoeffs_le _ _ (by rw [length_lineProd]) ?_
  simp only [List.length_map, length_lineProd, le_refl]

theorem size_foldStride (h : Nat) (r : E) (t : Array E) : (foldStride h r t).size = t.size / 2 := by
  simp [foldStride]

theorem size_mulPairsA (t : Array E) : (mulPairsA t).size = t.size / 2 := by
  simp [mulPairsA]

/-- Layer `k` of a tree of `2^D` leaves has `2^(D - k)` entries. -/
theorem size_treeLayers : ∀ (n : Nat) (t : Array E) (k : Nat), k ≤ n →
    ((treeLayers n t).getD k #[]).size = t.size / 2 ^ k
  | 0, t, k, hk => by obtain rfl : k = 0 := by omega
                      simp [treeLayers]
  | n + 1, t, 0, _ => by simp [treeLayers]
  | n + 1, t, k + 1, hk => by
    rw [treeLayers, List.getD_cons_succ, size_treeLayers n _ k (by omega), size_mulPairsA,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem size_treeLayers_pow {D : Nat} {t : Array E} (ht : t.size = 2 ^ D) {k : Nat} (hk : k ≤ D) :
    ((treeLayers D t).getD k #[]).size = 2 ^ (D - k) := by
  rw [size_treeLayers D t k hk, ht, Nat.pow_div hk (by omega)]

/-! ## A step -/

/-- The child layers of a step: `2^(h + n)` entries each, `n` the rounds left. -/
def StepSizes (h n : Nat) (st : GkrFold) : Prop :=
  st.t₀.size = 2 ^ (h + n) ∧ st.t₁.size = 2 ^ (h + n) ∧ st.t₂.size = 2 ^ (h + n)

theorem stepSizes_fold (h n : Nat) (st : GkrFold) (c : E) (hs : StepSizes h (n + 1) st) :
    StepSizes h n (gkrFold h st c) := by
  obtain ⟨h0, h1, h2⟩ := hs
  have e : 2 ^ (h + (n + 1)) / 2 = 2 ^ (h + n) := by
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
  exact ⟨by rw [gkrFold, size_foldStride, h0, e], by rw [gkrFold, size_foldStride, h1, e],
    by rw [gkrFold, size_foldStride, h2, e]⟩

/-- **A step of the GKR follows the verifier's step** until it fails, ending in the verifier's
state, whose point grows by `h`. -/
theorem followsUpTo_gkrStep (t₀ t₁ t₂ : Array E) (h : Nat) (s : GkrState)
    (hs : StepSizes h s.point.length ⟨t₀, t₁, t₂, s.point⟩) :
    FollowsUpTo (fun a b ↦ b = a ∧ a.point.length = h + s.point.length) (gkrStep h s)
      (gkrStepA t₀ t₁ t₂ h s) := by
  unfold gkrStep gkrStepA
  refine .sample fun c ↦ ?_
  have hc : 2 ≤ 2 ^ h + 1 := by have := Nat.one_le_two_pow (n := h); omega
  refine (followsUpTo_sumcheckI (gkrRound h c) (gkrFold h) (2 ^ h + 1) hc (StepSizes h)
    (fun _ st _ ↦ length_gkrRound h c st) (fun n st c' hst ↦ stepSizes_fold h n st c' hst)
    (s.point.map some) _ _ (by rw [List.length_map]; exact hs)).bind fun a r hr ↦ ?_
  obtain ⟨x, claim⟩ := a
  obtain ⟨hx, hxl, h0, h1, h2⟩ := hr
  simp only [Nat.add_zero] at hx h0 h1 h2
  dsimp only
  have l0 : r.2.t₀.toList.length = 2 ^ h := by rw [Array.length_toList, h0]
  have l1 : r.2.t₁.toList.length = 2 ^ h := by rw [Array.length_toList, h1]
  have l2 : r.2.t₂.toList.length = 2 ^ h := by rw [Array.length_toList, h2]
  rw [← l0]
  refine followsUpTo_readScalars _ ?_
  rw [l0, ← l1]
  refine followsUpTo_readScalars _ ?_
  rw [l1, ← l2]
  refine followsUpTo_readScalars _ ?_
  refine followsUpTo_require fun _ ↦ ?_
  refine (followsUpTo_sampleN' h).bind fun y y' hy ↦ ?_
  obtain ⟨rfl, hyl⟩ := hy
  refine .ret ⟨?_, ?_⟩
  · rw [hx]; rfl
  · simp only [List.length_append, hyl, hxl, List.length_map]

/-! ## The walk -/

/-- Three trees' layers of depth `D`: layer `k` of each has `2^(D - k)` entries. -/
def LayerSizes (A₀ A₁ A₂ : List (Array E)) (D : Nat) : Prop :=
  ∀ k ≤ D, (A₀.getD k #[]).size = 2 ^ (D - k) ∧ (A₁.getD k #[]).size = 2 ^ (D - k) ∧
    (A₂.getD k #[]).size = 2 ^ (D - k)

theorem stepSizes_layer {A₀ A₁ A₂ : List (Array E)} {D : Nat} (hA : LayerSizes A₀ A₁ A₂ D)
    {k h : Nat} {s : GkrState} (hk : k ≤ D) (hp : h + s.point.length = D - k) :
    StepSizes h s.point.length ⟨A₀.getD k #[], A₁.getD k #[], A₂.getD k #[], s.point⟩ := by
  obtain ⟨h0, h1, h2⟩ := hA k hk
  exact ⟨by rw [h0, hp], by rw [h1, hp], by rw [h2, hp]⟩

/-- **The GKR walk follows the verifier's walk** from `n` levels above the leaves, the point of
`D - n` coordinates, ending in the verifier's state, its point of `D` coordinates. -/
theorem followsUpTo_gkrLayers {A₀ A₁ A₂ : List (Array E)} {D : Nat} (hA : LayerSizes A₀ A₁ A₂ D) :
    ∀ (n : Nat) (s : GkrState), n ≤ D → s.point.length = D - n →
      FollowsUpTo (fun a b ↦ b = a ∧ a.point.length = D) (gkrLayers n s) (gkrLayersA A₀ A₁ A₂ n s)
  | 0, s, _, hp => .ret ⟨rfl, by omega⟩
  | 1, s, hn, hp => by
    show FollowsUpTo _ ((gkrStep 1 s).bind fun s ↦ gkrLayers 0 s) _
    exact (followsUpTo_gkrStep _ _ _ 1 s (stepSizes_layer hA (k := 0) (by omega) (by omega))).bind
      fun a b h ↦ by obtain ⟨rfl, h2⟩ := h; exact .ret ⟨rfl, by omega⟩
  | n + 2, s, hn, hp => by
    show FollowsUpTo _ (if n % 2 = 1 then (gkrStep 1 s).bind fun s ↦ gkrLayers (n + 1) s
      else (gkrStep 2 s).bind fun s ↦ gkrLayers n s) _
    unfold gkrLayersA
    split
    · exact (followsUpTo_gkrStep _ _ _ 1 s (stepSizes_layer hA (k := n + 1) (by omega)
        (by omega))).bind fun a b h ↦ h.1 ▸ followsUpTo_gkrLayers hA (n + 1) a (by omega) (by omega)
    · exact (followsUpTo_gkrStep _ _ _ 2 s (stepSizes_layer hA (k := n) (by omega)
        (by omega))).bind fun a b h ↦ h.1 ▸ followsUpTo_gkrLayers hA n a (by omega) (by omega)

/-- **The batched GKR follows `verifyGkrGrandProducts`** until it fails, ending in its value, on
trees of `2^D` leaves; the point has `D` coordinates. -/
theorem followsUpTo_gkrA {D : Nat} {L₀ L₁ L₂ : Array E} (h₀ : L₀.size = 2 ^ D) (h₁ : L₁.size = 2 ^ D)
    (h₂ : L₂.size = 2 ^ D) :
    FollowsUpTo (fun a b ↦ b = a ∧ a.2.1.length = D) (verifyGkrGrandProducts D)
      (gkrA D (treeLayers D L₀) (treeLayers D L₁) (treeLayers D L₂)) := by
  have hA : LayerSizes (treeLayers D L₀) (treeLayers D L₁) (treeLayers D L₂) D := fun k hk ↦
    ⟨size_treeLayers_pow h₀ hk, size_treeLayers_pow h₁ hk, size_treeLayers_pow h₂ hk⟩
  unfold verifyGkrGrandProducts gkrA
  refine .read _ (.read _ ?_)
  exact (followsUpTo_gkrLayers hA D _ le_rfl (by simp)).bind fun a b h ↦ by obtain ⟨rfl, h2⟩ := h; exact .ret ⟨rfl, h2⟩

end

end ProverAsm.Model.OrchA.BusFollows
